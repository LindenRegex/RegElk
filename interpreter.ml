(** * Bytecode Interpreter  *)
(* A VM-based interpreter of the bytecode that handles thread priority *)

open Bytecode
open Regex
open Map
open Array
open Format
open Oracle
open Compiler
open Cdn
open Anchors
open Regs
open Charclasses
open Flags


module type INTERP = sig
  val regs_name : unit -> string
  val get_op : int array -> int -> int option
  val print_cap_regs : ?show_substring:bool -> int array -> int -> string -> string 
  val print_cap_option : (int Array.t) list -> int -> string -> string 
  val build_oracle : compiled_regex -> string -> oracles
  val build_capture : compiled_regex -> string -> oracles -> (int Array.t) list
  val matcher : compiled_regex -> string -> (int Array.t) list
  val full_match : raw_regex -> string -> (int Array.t) list
  val get_linear_result : raw_regex -> string -> string
end
(* I might move the last two functions out of this signature *)

module Interpreter (Regs:REGS) : INTERP = struct

  let regs_name () = Regs.name

(** * Direction  *)
(* In our algorithm, the interpreter can traverse the string in a forward way or in a backward way *)
(* Backward is used when building the oracle for lookaheads *)
(* Or when building capture groups for lookbehinds *)

let print_direction (d:direction) : string =
  match d with
  | Forward -> "Forward"
  | Backward -> "Backward"

let oracle_direction (l:lookaround) : direction =
  match l with
  | Lookahead | NegLookahead -> Backward
  | Lookbehind | NegLookbehind -> Forward

let capture_direction (l:lookaround) : direction =
  match l with
  | Lookahead -> Forward
  | Lookbehind -> Backward
  | _ -> failwith "No capture on negative lookarounds"

(* negative lookarounds don't capture anything *)
let capture_type (l:lookaround) : bool =
  match l with
  | Lookahead | Lookbehind -> true
  | NegLookahead | NegLookbehind -> false

(* increments the current position in the string depending on the direction *)
let incr_cp (cp:int) (dir:direction) : int =
  match dir with
  | Forward -> cp + 1
  | Backward -> cp - 1

let init_cp (dir:direction) (str_size:int) : int =
  match dir with
  | Forward -> 0
  | Backward -> str_size
(* there are (str_size+1) distinct positions: before and after the string count *)

(* when writing to the oracle, if we've been going backward we need an offset *)
let cp_offset (dir:direction) : int =
  match dir with
  | Forward -> 0
  | Backward -> 1


(** * Capture Registers  *)

(* just printing the contents of an Array for debugging purposes *)
let debug_regs (regs:(int Array.t) list) : string =
      let s = ref "" in
      for c = 0 to (Array.length (List.hd regs))-1 do
        s := !s ^ string_of_int c ^ ": " ^ string_of_int ((List.hd regs).(c)) ^ " | "
      done;
      !s

(* each thread stores capture registers for the capture groups it has matched so far *)
(* module Regs = (List_Regs : REGS) *)


(** * String Manipulation *)

let get_char (str:string) (cp:int) : char option =
  try Some (String.get str cp) with
  | Invalid_argument _ -> None    (* when reaching the end of the string *)


(** * Threads  *)

(* each thread has a program counter in the bytecode and a map of capture registers *)
type thread =
  {
    mutable pc: int;
    mutable capture_regs: Regs.regs; (* cp and clock for each capture group *)
    mutable look_regs: Regs.regs;    (* cp and clock for each lookaround *)
    mutable quant_regs: Regs.regs;   (* cp (if nulled) and clock for each quantifier *)
    mutable exit_allowed : bool;    (* are we allowed to exit the current loop *)
  }

let init_thread (initcap:Regs.regs) (initlook:Regs.regs) (initquant:Regs.regs): thread =
  { pc = 0; capture_regs = initcap; look_regs = initlook; quant_regs = initquant; exit_allowed = false }

(** * PC Sets  *)

(* for each PC of the bytecode, we want to track if, in a step of the interpreter, this PC has already been processed *)
(* this prevents us from handling the same pc twice: only the top priority thread with that pc should be handled *)
(* We use a mutable array of booleans, since we know the size of the bytecode *)
type pcset = bool Array.t

let init_pcset (bytecode_size: int) : pcset =
  assert (bytecode_size > 0);
  Array.make bytecode_size false

(* add a pc to the set after it has been processed *)
let pc_add (pcs:pcset) (pc:label) : unit =
  pcs.(pc) <- true

(* check if a pc has been processed already *)
let pc_mem (pcs:pcset) (pc:label) : bool =
  pcs.(pc)

(* adds a thread and char at the head of a blocked list only if it's not already in *)
(* modifies the pcset in place *)
let add_thread (t:thread) (x:char_expectation) (current:(thread*char_expectation) list) (inset:pcset) : (thread*char_expectation) list =
  if (pc_mem inset t.pc) then current
  else begin
      pc_add inset t.pc;
      (t,x)::current
    end

(** * Boolean PC Sets  *)

(* For each PC of the bytecode, remembers if it has been handled for each possible state of the exit_allowed boolean *)
type bpcset =
  {
   true_set: pcset;
   false_set: pcset;
  }

let init_bpcset (bytecode_size: int) : bpcset =
  { true_set = init_pcset(bytecode_size); false_set = init_pcset(bytecode_size) }

let bpc_add (bpcs:bpcset) (pc:label) (exit_bool:bool) : unit =
  match exit_bool with
  | true -> pc_add bpcs.true_set pc
  | false -> pc_add bpcs.false_set pc

let bpc_mem (bpcs:bpcset) (pc:label) (exit_bool:bool) : bool =
  match exit_bool with
  | true -> pc_mem bpcs.true_set pc
  | false -> pc_mem bpcs.false_set pc



(** * Interpreter States  *)

(* The interpreter alternates between two different steps to keep threads synchronized:
   - first it advances all of its states through epsilon transitions, until they reach a Consume instruction
   - then it reads the next input character of the string at the current position and advances or kill each thread
 *)

type interpreter_state =
  {
    mutable cp: int;             (* current position in the input string *)
    mutable active: thread list;    (* ordered list of threads. high to low priority *)
    mutable processed: bpcset;       (* already processed pcs. Similar to isPcProcessed in Experimental  *)
    (* mutable because we reset it each step, but its modifications during a step are done in-place *)
    mutable blocked: (thread*char_expectation) list;   (* threads stuck at a Consume instruction. low to high priority. *)
    mutable isblocked: pcset;       (* already blocked pcs, to avoid duplicates *)
    mutable bestmatch: thread option;   (* best match found so far, but there might be a higher priotity one still *)
    mutable context: char_context;             (* prev and next character at the current position *)
    mutable clock: int;                 (* global clock *)
    mutable cdn: cdn_table;             (* nullability table for cdn + *)
  }

(* initializing the context *)
(* when starting the interpreter at any position, possibly in the middle of the string *)
let cp_context (cp:int) (str:string) (dir:direction) : char_context =
  let nextop = get_char str cp in
  let prevop = get_char str (cp-1) in
  match dir with
  | Forward -> { prevchar = prevop ; nextchar = nextop }
  | Backward -> { prevchar = nextop ; nextchar = prevop }

let init_state (c:code) (initcp:int) (initcap:Regs.regs) (initlook:Regs.regs) (initquant:Regs.regs) (initclk:int) (initctx:char_context) : interpreter_state =
  { cp = initcp;
    active = [init_thread initcap initlook initquant];
    processed = init_bpcset (size c);
    blocked = [];
    isblocked = init_pcset (size c);
    bestmatch = None;
    context = initctx;
    clock = initclk;
    cdn = init_cdn();
  }

(** * Debugging Utilities  *)

let print_exit_allowed (b:bool) : string =
  if b then "\027[32m✔\027[0m" else "\027[31m✘\027[0m"

let print_thread (t:thread) : string = string_of_int t.pc ^ print_exit_allowed t.exit_allowed

let print_active (l:thread list) : string =
  "  ACTIVE: " ^ List.fold_left (fun s t -> if (s = "") then (print_thread t) else (print_thread t) ^ ", " ^ s) "" l

let print_blk (b:thread * char_expectation) : string =
  "(" ^ print_thread (fst b) ^ ":" ^ expectation_to_string (snd b) ^ ")"

let print_blocked (l:(thread*char_expectation) list) : string =
  "  BLOCKED: " ^ List.fold_left (fun s b -> if (s = "") then (print_blk b) else (print_blk b) ^ ", " ^ s) "" l ^ "\n"

let print_cp (cp:int) : string =
  "  CP: " ^ string_of_int cp ^ "\n"

let print_match (b:thread option) =
  match b with
  | None -> "None\n"
  | Some t -> print_thread t ^ "\n" ^ Regs.to_string t.capture_regs

let print_bestmatch (b:thread option) =
  "  BEST: " ^ print_match b ^ "\n"


(** * Printing Results  *)
(* once the registers have been transformed to an array *)

let get_op (c:int Array.t) (reg:int) : int option =
  let value = c.(reg) in
  if (value < 0) then None else Some value


(* extracting a capture group slice given its registers *)
let print_slice (str:string) (startreg:int option) (endreg:int option) : string =
  match startreg with
  | None -> "Undefined"
  | Some startv ->
     begin match endreg with
     | None -> failwith "startreg is set but not endreg"
     | Some endv ->
        if (endv >= startv) then
          String.sub str startv (endv - startv)
        else
          String.sub str endv (startv - endv)
                     (* capture groups defined in lookbehind have their capture regs reversed *)
     end

(* printing all capture groups *)
let print_cap_regs ?(show_substring=true) (c:int array) (max_groups:int) (str:string) : string =
  let b = Buffer.create 128 in
  for i = 0 to max_groups do
    let startr = get_op c (start_reg i) in
    let endr = get_op c (end_reg i) in
    let range_str = 
      match startr, endr with
      | Some s, Some e -> Printf.sprintf "[%d,%d]  " (min s e) (max s e)
      | Some _, None -> failwith "startreg is set but not endreg"
      | _ -> "Undefined  "
    in
    Buffer.add_string b ("#" ^ string_of_int i ^ ":" ^ range_str);
    if show_substring then begin
      Buffer.add_string b (" " ^ print_slice str startr endr);
      Buffer.add_char b '\n'
    end
  done;
  Buffer.contents b

let print_cap_option (c:(int Array.t) list) (max_groups:int) (str:string) : string =
  match c with
  | [] -> "NoMatch\n"
  | ca :: _ -> print_cap_regs ca max_groups str

let print_result (r:regex) (str:string) (c:(int Array.t) list) : string =
  let s = ref "" in
  if !verbose then
    s := !s ^ ("Result of matching " ^ print_regex r ^ " on string " ^ str ^ " : \n");
  let max = max_group r in
  !s ^ print_cap_option c max str ^ "\n"



(** * Filtering For Capture Reset  *)
(* At the end of the algorithm, we get many capture groups that should be reset *)
(* We use the quantifier registers to filter out those that are too old *)

(* modifies regs in-place *)
let rec filter_capture (r:regex) (cap_regs:int Array.t) (cap_clocks: int Array.t) (look_clocks:int Array.t) (quant_clocks:int Array.t) (maxclock:int) : unit =
  (* Printf.printf "%s\n" (print_regex r) ;
  flush stdout; *)
  match r with
  | Re_empty | Re_character _ | Re_anchor _ -> ()
  | Re_alt (r1,r2) -> filter_capture r1 cap_regs cap_clocks look_clocks quant_clocks maxclock;
                      filter_capture r2 cap_regs cap_clocks look_clocks quant_clocks maxclock
  | Re_con (r1,r2) -> filter_capture r1 cap_regs cap_clocks look_clocks quant_clocks maxclock;
                      filter_capture r2 cap_regs cap_clocks look_clocks quant_clocks maxclock
  | Re_quant (nul, qid, quant, r1) ->
     let quant_val = quant_clocks.(qid) in (* the last time we went in *)
     if (quant_val < maxclock) then
       (* the last repetition of the inner quantifier happened before the last repetition of the outer one *)
       filter_all r1 cap_regs
     else
       filter_capture r1 cap_regs cap_clocks look_clocks quant_clocks quant_val
  | Re_capture (cid, r1) ->
     let start = cap_clocks.(start_reg cid) in
     if (start < 0) then
       filter_all r1 cap_regs (* there is already no value for this capture group, we can clear everything inside *)
     else begin
         if (start < maxclock) (* cleaning the value of group cid (and everything inside) if its value is too old *)
         then begin cap_regs.(start_reg cid) <- -1; filter_all r1 cap_regs end
         else filter_capture r1 cap_regs cap_clocks look_clocks quant_clocks maxclock
       end
  | Re_lookaround (lid, l, r1) ->
     let look_val = look_clocks.(lid) in (* the last time we needed the lookaround to hold *)
     if (look_val < 0) then
       filter_all r1 cap_regs (* we didn't need the lookaround: clear everything inside *)
     else begin
         if (look_val < maxclock) (* cleaning everything inside the lookaround since it's too old *)
         then filter_all r1 cap_regs
         else filter_capture r1 cap_regs cap_clocks look_clocks quant_clocks (-1)
                             (* resetting the maxclock to -1: lookaround clocks are reset *)
       end

and filter_all (r:regex) (regs:int Array.t) : unit = (* clearing all capture group inside a regex *)
  match r with
  | Re_empty | Re_character _ | Re_anchor _ -> ()
  | Re_alt (r1,r2) -> filter_all r1 regs; filter_all r2 regs
  | Re_con (r1,r2) -> filter_all r1 regs; filter_all r2 regs
  | Re_quant (nul, qid, quant, r1) ->
     filter_all r1 regs
  | Re_capture (cid, r1) ->
     regs.(start_reg cid) <- -1; filter_all r1 regs
  | Re_lookaround (lid, l, r1) -> filter_all r1 regs

(* we transform the registers to an Array with constant-time access and insertion when filtering *)
let filter_reset (r:regex) (capture:Regs.regs) (look:Regs.regs) (quant:Regs.regs) (maxclock:int) : int Array.t list =
  (* let capture = Regs.sort_by_clk capture in
  let look = Regs.sort_by_clk look in
  let quant = Regs.sort_by_clk quant in *)
  let rec loop acc  =
    (* Printf.printf "capture before to_arrays: %s\n%!" (Regs.to_string capture);
    Printf.printf "look_cl before to_arrays: %s\n%!" (Regs.to_string look);
    Printf.printf "quantss before to_arrays: %s\n%!" (Regs.to_string quant); *)
    let (cap_regs, cap_clocks) = Regs.to_arrays capture in
    let (_, look_clocks) = Regs.to_arrays look in
    let (_, quant_clocks) = Regs.to_arrays quant in
    (* Printf.printf "capture after to_arrays: %s\n%!" (debug_regs [cap_regs]);
    Printf.printf "cap_clk after to_arrays: %s\n%!" (debug_regs [cap_clocks]);
    Printf.printf "look_cl after to_arrays: %s\n%!" (debug_regs [look_clocks]);
    Printf.printf "quantss after to_arrays: %s\n%!\n----------------\n" (debug_regs [quant_clocks]); *)
    if Regs.name <> "ListRegs" then begin
      filter_capture r cap_regs cap_clocks look_clocks quant_clocks maxclock;
      (Array.copy cap_regs)::acc
    end
    (* should also handle the case of the last null r match here:*)
    else if cap_regs.(0) <> -1 then begin
      filter_capture r cap_regs cap_clocks look_clocks quant_clocks maxclock;
      loop ((Array.copy cap_regs)::acc)
    end
    else
      acc
  in
  loop []


(** * Interpreter  *)

(* modifies the state by advancing all threads along epsilon transitions *)
(* calls itself recursively until there are no more active threads *)
(* the direction is only used to evaluate anchors *)
let rec advance_epsilon (c:code) (s:interpreter_state) (o:oracles) (dir:direction) : unit =
  if !debug then Printf.printf "%s\n%!" ("Clock "^string_of_int s.clock^"|Epsilon active: " ^ print_active s.active);

  match s.active with
  | [] -> () (* done advancing epsilon transitions *)
  | t::ac -> (* t: highest priority active thread *)
     let i = get_instr c t.pc in
     if (bpc_mem s.processed t.pc t.exit_allowed) then (* killing the lower priority thread if it has already been processed *)
       begin s.active <- ac; advance_epsilon c s o dir end
     else begin
       s.clock <- s.clock + 1;  (* augmenting the global clock *)
       bpc_add s.processed t.pc t.exit_allowed; (* adding the current pc being handled to the set of proccessed pcs *)
       match i with
       | Consume ce -> (* adding the thread to the list of blocked thread if it isn't already there *)
          s.blocked <- add_thread t ce s.blocked s.isblocked; (* also updates isblocked *)
          s.active <- ac;
          advance_epsilon c s o dir
       | Accept ->             (* updates the best match and don't consider the remain active threads *)
          s.active <- [];
          s.bestmatch <- Some t;
          () (* no recursive call *)
       | Jmp x ->
          t.pc <- x;
          advance_epsilon c s o dir
       | Fork (x,y) ->           (* x has higher priority *)
          t.pc <- y;
          s.active <- {pc = x;
                       capture_regs = Regs.copy t.capture_regs;
                       look_regs = Regs.copy t.look_regs;
                       quant_regs = Regs.copy t.quant_regs;
                       exit_allowed = t.exit_allowed}::s.active;
          advance_epsilon c s o dir
       | SetRegisterToCP r ->
          (* modifying the capture regs of the current thread *)
          if r = 0 then begin
            (* zero is the special assertion to find the beggining of the lookaround and quantifier histories too *)
            t.capture_regs <- Regs.set_reg t.capture_regs (-1) (Some s.cp) s.clock;
            t.look_regs <- Regs.set_reg t.look_regs (-1) (Some s.cp) s.clock;
            t.quant_regs <- Regs.set_reg t.quant_regs (-1) None s.clock;
          end;
          t.capture_regs <- Regs.set_reg t.capture_regs r (Some s.cp) s.clock;
          if r = 1 then begin
            (* zero is the special assertion to find the beggining of the lookaround and quantifier histories too *)
            t.capture_regs <- Regs.set_reg t.capture_regs (-2) (Some s.cp) s.clock;
            t.look_regs <- Regs.set_reg t.look_regs (-2) (Some s.cp) s.clock;
            t.quant_regs <- Regs.set_reg t.quant_regs (-2) None s.clock;
          end;
          t.pc <- t.pc + 1;
          advance_epsilon c s o dir
       | SetQuantToClock (q,b) ->
          (* saving the current cp if we are nulling a + *)
          let ocp = if b then (Some s.cp) else None in
          (* adding the last iteration clock *)
          t.quant_regs <- Regs.set_reg t.quant_regs q ocp s.clock;
          t.pc <- t.pc + 1;
          advance_epsilon c s o dir
       | CheckOracle l ->
          if (get_oracle o s.cp l)
          then begin
              t.pc <- t.pc + 1; (* keeping the thread alive *)
              (* remembering the cp where we last needed the oracle *)
              t.look_regs <- Regs.set_reg t.look_regs l (Some s.cp) s.clock;
            end
          else s.active <- ac;  (* killing the thread *)
          advance_epsilon c s o dir
       | NegCheckOracle l ->
          if (get_oracle o s.cp l)
          then s.active <- ac   (* killing the thread *)
          else t.pc <- t.pc + 1;(* keeping the thread alive *)
          advance_epsilon c s o dir
       (* | WriteOracle l ->
          (* we reached a match but we want to write that into the oracle. we don't discard lower priority threads *)
          s.active <- ac;       (* no need to consider that thread anymore *)
          set_oracle o s.cp l;    (* writing to the oracle *)
          advance_epsilon c s o dir we keep searching for more matches *)
       | BeginLoop ->
       (* we need to set exit_allowed to false: now exiting a loop is forbidden according to JS semantics *)
          t.exit_allowed <- false;
          t.pc <- t.pc + 1;
          advance_epsilon c s o dir
       | EndLoop ->
          (* this transition is only possible if we didn't begin this loop during this epsilon transition phase *)
          begin match t.exit_allowed with
          | true -> t.pc <- t.pc+1; advance_epsilon c s o dir
          | false -> s.active <- ac; advance_epsilon c s o dir (* killing the current thread *)
          end
       | CheckNullable qid ->
          if (cdn_get s.cdn qid)
          then t.pc <- t.pc+1   (* keeping the thread alive *)
          else s.active <- ac;  (* killing the thread *)
          advance_epsilon c s o dir
       | AnchorAssertion a ->
          if (is_satisfied a s.context dir)
          then t.pc <- t.pc+1   (* keeping the thread alive *)
          else s.active <- ac;  (* killing the thread *)
          advance_epsilon c s o dir
       | Fail ->
          s.active <- ac;       (* killing the current thread *)
          advance_epsilon c s o dir
     end


(* modifies the state by consuming the next character  *)
(* calls itself recursively until there are no more blocked threads *)
let rec consume (s:interpreter_state): unit =
  match s.blocked with
  | [] -> ()
  | (t,ce)::blocked' ->
     s.blocked <- blocked';
     if (is_accepted s.context.nextchar ce) then
       begin t.exit_allowed <- true; t.pc <- t.pc + 1; s.active <- t::s.active end;
     (* adding t to the list of active threads *)
     (* since t just consumed something, we set its exit_allowed flag to true *)
     consume s


(** * Null interpreter  *)
(* an interpreter that does not read the string, but instead simply follows epsilon transitions *)
(* this is used to reconstruct the capture groups of last nulled plus iteration at the end of a match *)
(* the direction is only used to evaluate anchors *)
(* This function expects that s contains an up-to-date cp, context and cdn table *)
let null_interp (c:code) (s:interpreter_state) (o:oracles) (dir:direction): thread option =
  if !verbose then Printf.printf "%s CP%d\n" ("\n\027[36mNull Interpreter:\027[0m ") (s.cp);
  if !verbose then Printf.printf "%s\n" (print_code c);
  if !debug then
    begin
      Printf.printf "%s" (print_cp s.cp);
      Printf.printf "%s" (print_active s.active);
      Printf.printf "%s%!" (print_bestmatch s.bestmatch);
    end;
  if !debug then
    begin
      Printf.printf "At CP%d, CDN table:%s\n" (s.cp) (print_cdn_table s.cdn);
    end;
  (* follow epsilon transitions *)
  advance_epsilon c s o dir;
  if !debug then
    begin
      Printf.printf "%s\n%!" (print_blocked s.blocked);
    end;
  s.bestmatch
let next_state cur_state next_state=
    next_state * 2 + cur_state mod 2

  (* Todo: should also return clock so the clocks in the execution are consistent *)
let rec dfs (c:code) (str:string) (s:int) (pos:int) (o:oracle) (os:oracles) (dir:direction) (cdns:cdns) (cdnt:cdn_table): int*int =
  if o.(pos).(s).visited then
    (pos, s)
  else begin
    (* maybe not calculate the context every time:) *)
    let context = cp_context pos str dir in
    o.(pos).(s).visited <- true;
    let result = match c.(s/2) with
      | Consume ce ->
        (match context.nextchar with
        | Some _ when is_accepted context.nextchar ce -> begin
          (* Todo:  fix the position for directin and also update context *)
          (* Todo: should update cdn table here after each character but not sure what to do in backtracking*)
          let new_context = cp_context (pos+1) str dir in
          let cdnt = build_cdn cdns (pos+1) os new_context dir in
          match s mod 2 with
          | 1   -> dfs c str (s+1) (pos+1) o os dir cdns cdnt
          | 0|_ -> dfs c str (s+2) (pos+1) o os dir cdns cdnt
          end;
        | _ -> (pos, s)
        )
      | Accept ->
        o.(pos).(s).holds <- true;
        (pos, s)
      | Jmp x ->
        let x = next_state s x in
        dfs c str x pos o os dir cdns cdnt
      | Fork (x,y) ->
        let x = next_state s x in
        let y = next_state s y in
        let res1 = dfs c str x pos o os dir cdns cdnt in
        if o.(res1|>fst).(res1|>snd).holds then res1
        else dfs c str y pos o os dir cdns cdnt   
      | SetRegisterToCP r ->
        (* Add clock here ! *)
        let res = dfs c str (s+2) pos o os dir cdns cdnt in
        update_cell o pos s (pos, s+2) o.(res|>fst).(res|>snd).holds pos r Capture;
        (pos, s)
      | SetQuantToClock (q,b) ->
        (* saving the current cp if we are nulling a + *)
        let ocp = if b then ( pos) else -1 in
        let res = dfs c str (s+2) pos o os dir cdns cdnt in
        update_cell o pos s (pos, s+2) o.(res|>fst).(res|>snd).holds ocp q Quantifier;
        (pos,s)
      | CheckOracle l ->
        if (get_oracle os pos l)
        then begin
            let res = dfs c str (s+2) pos o os dir cdns cdnt in
            update_cell o pos s (pos, s+2) o.(res|>fst).(res|>snd).holds pos l Lookaround;
            (pos, s)
          end
        else (pos, s)

      | NegCheckOracle l ->
        if (get_oracle os pos l)
        then (pos, s)   (* killing the thread *)
        else begin
            let res = dfs c str (s+2) pos o os dir cdns cdnt in
            update_cell o pos s (pos, s+2) o.(res|>fst).(res|>snd).holds pos l Lookaround;
            (pos, s)
          end
      | CheckNullable qid ->
        if (cdn_get cdnt qid)
        then dfs c str (s+2) pos o os dir cdns cdnt
        else (pos, s)  (* killing the thread *)
      | AnchorAssertion a ->
        if (is_satisfied a context dir)
        then dfs c str (s+2) pos o os dir cdns cdnt   (* keeping the thread alive *)
        else (pos, s)  (* killing the thread *)
      | BeginLoop -> begin
        match s mod 2 with
        |1 -> dfs c str (s+2) pos o os dir cdns cdnt
        |0|_ -> dfs c str (s+3) pos o os dir cdns cdnt
        end
      | EndLoop -> begin
        match s mod 2 with
        |1-> (pos, s)
        |0|_ -> dfs c str (s+2) pos o os dir cdns cdnt
        end
      | _ -> dfs c str (s+2) pos o os dir cdns cdnt
    (* dfs c str s pos o dir cdn *)
      in
      let res_cell = o.(result|>fst).(result|>snd) in
      update_cell o pos s result res_cell.holds res_cell.cp res_cell.reg res_cell.regtype;
      result
  end

(** * Finding the top priority match in a bytecode automaton  *)
(* This functions assumes that s.context already contains the correct characters *)
(* this does not yet reconstruct any plus, simply alternates advance epsilon and consume *)
let rec find_match (c:code) (str:string) (s:interpreter_state) (o:oracles) (dir:direction) (cdn:cdns): thread option =
  if !debug then
    begin
      Printf.printf "%s" (print_cp s.cp);
      Printf.printf "%s" (print_active s.active);
      Printf.printf "%s%!" (print_bestmatch s.bestmatch);
    end;

  (* building the CDN table *)
  s.cdn <- build_cdn cdn s.cp o s.context dir;
  if !debug then
    begin
      Printf.printf "At CP%d, CDN table:%s\n" (s.cp) (print_cdn_table s.cdn);
    end;

  (* follow epsilon transitions *)
  advance_epsilon c s o dir;
  if !debug then
    begin
      Printf.printf "%s\n%!" (print_blocked s.blocked);
    end;
  (* checking if there are still surviving threads *)
  match s.blocked, s.context.nextchar with
  | [], _ -> s.bestmatch        (* no more surviving threads *)
  | _, None -> s.bestmatch      (* we reached the end of the string *)
  | _, _ ->
     (* advancing blocked threads *)
     consume s;
     (* resetting the processed, blocked sets and the CDN table *)
     s.processed <- init_bpcset (size c);
     s.isblocked <- init_pcset (size c);
     s.cdn <- init_cdn();
     (* advancing the current position *)
     s.cp <- incr_cp s.cp dir;
     (* updating the context *)
     let newchar = get_char str (s.cp - cp_offset dir) in
     update_context s.context newchar;
     (* recursive call *)
     find_match c str s o dir cdn


(** * Reconstructing Nullable + Values  *)
(* when the winning thread of a match decided to go through the nullable path of a +, we might need to reconstruct any groups set during that nullable path *)
(* for this, we need the bytecode of every nullable plus, and the AST of the regex we previously matched *)
(* so that we can reconstruct exactly the plusses that are defined inside that AST *)


let reconstruct_plus_groups_loop (capture_l : Regs.regs list)
    (look_l : Regs.regs list) (quant_l : Regs.regs list) (ast : regex)
    (plus_bc : code Array.t) (s : string) (o : oracles) (dir : direction) :
    Regs.regs list * Regs.regs list * Regs.regs list =
  let rec nulled_plus (reg:regex) (capture:Regs.regs ref) (look:Regs.regs ref) (quant:Regs.regs ref): unit =
    match reg with
    | Re_empty | Re_character _ -> ()
    | Re_alt (r1, r2) | Re_con (r1, r2) ->
        nulled_plus r1 capture look quant;
        nulled_plus r2 capture look quant
    | Re_capture (_, r1) -> nulled_plus r1 capture look quant
    | Re_lookaround (_, _, _) -> ()
    | Re_anchor _ -> ()
    (* from shallowest to deepest plus: *)
    | Re_quant (_, qid, _, body) ->
        begin match Regs.get_cp !quant qid with
        | None -> nulled_plus body capture look quant (* recursive call: an inner + may have been nulled *)
        | Some start_cp ->         (* the last iteration of the plus was nulling *)
            let start_clock = int_of_opt (Regs.get_clock !quant qid) in
            if !debug then Printf.printf "QID: %d | start_clock: %d\n" qid start_clock;
            let bytecode = plus_bc.(qid) in
            let ctx = cp_context start_cp s dir in
            let inits = init_state bytecode start_cp !capture !look !quant start_clock ctx in
            let subcdn = compile_cdns body in
            let subtable = build_cdn subcdn start_cp o ctx dir in
            inits.cdn <- subtable;
            let result = null_interp bytecode inits o dir in
            begin match result with
            | None -> failwith "expected a nullable plus"
            | Some w ->             (* there's a winning thread when nulling *)
                (* updating all registers *)
                capture := w.capture_regs;
                look := w.look_regs;
                quant := w.quant_regs
            end;
            nulled_children body subtable start_cp capture look quant
        end
  (* goes through the subregex when a plus above was nulled *)
  (* for all its children that got nulled while nulling the parent plus, *)
  (* the CDN table can be shared *)
  and nulled_children (reg:regex) (cdnt:cdn_table) (cp:int) (capture:Regs.regs ref) (look:Regs.regs ref) (quant:Regs.regs ref) : unit =
    match reg with
    | Re_empty | Re_character _ -> ()
    | Re_alt (r1, r2) | Re_con (r1, r2) ->
       nulled_children r1 cdnt cp capture look quant; nulled_children r2 cdnt cp capture look quant
    | Re_capture (_,r1) -> nulled_children r1 cdnt cp capture look quant
    | Re_lookaround (_,_,_) -> ()
    | Re_anchor _ -> ()
    | Re_quant (_,qid,_,body) ->
       begin match (Regs.get_cp !quant qid) with
        | None -> nulled_children body cdnt cp capture look quant
        | Some start_cp ->
          if (start_cp = cp) then begin
              (* otherwise we don't have to reconstruct, it was nulled in a previous iteration *)
              let start_clock = int_of_opt (Regs.get_clock !quant qid) in
              let bytecode = plus_bc.(qid) in
              let ctx = cp_context cp s dir in
              let inits = (init_state bytecode cp !capture !look !quant start_clock ctx) in
              inits.cdn <- cdnt;
              let result = null_interp bytecode inits o dir in
              begin match result with
              | None -> failwith "expected a nullable children plus"
              | Some w ->             (* there's a winning thread when nulling *)
                  (* updating all registers *)
                  capture := w.capture_regs;
                  look := w.look_regs;
                  quant := w.quant_regs
              end;
              nulled_children body cdnt cp capture look quant
            end
            else ()
        end
  in

  (* the refs must be named so that the values written by nulled_plus can be *)
  (* read back out and rebuilt into the lists, instead of being discarded *)
  let rec loop (capture_l: Regs.regs list) (look_l: Regs.regs list) (quant_l: Regs.regs list)
          : Regs.regs list * Regs.regs list * Regs.regs list =
    match capture_l, look_l, quant_l with
    | [], [], [] -> ([], [], [])
    | capture :: capture_rest, look :: look_rest, quant :: quant_rest ->
        let rc = ref capture and rl = ref look and rq = ref quant in
        nulled_plus ast rc rl rq;
       let (capture_acc, look_acc, quant_acc) = loop capture_rest look_rest quant_rest in
        (!rc :: capture_acc, !rl :: look_acc, !rq :: quant_acc)
    | _ -> failwith "Lists must have the same length" in

  loop capture_l look_l quant_l

let reconstruct_plus_groups (thread : thread) (ast : regex)
    (plus_bc : code Array.t) (s : string) (o : oracles) (dir : direction) :
    thread =
  let capture_list = Regs.divide thread.capture_regs in
  let look_list = Regs.divide thread.look_regs in
  let quant_list = Regs.divide thread.quant_regs in

  let capture_list, look_list, quant_list =
    reconstruct_plus_groups_loop capture_list look_list quant_list ast plus_bc s o dir
  in
  {
    pc = thread.pc;
    capture_regs = Regs.combine capture_list;
    look_regs = Regs.combine look_list;
    quant_regs = Regs.combine quant_list;
    exit_allowed = thread.exit_allowed;
  }
(** * Finds a match in an a bytecode automaton AND reconstructs the corresponding plus groups  *)

(* running the interpreter on some code, with a particular initial interpreter state *)
(* also reconstructs the + groups *)
let find_match_plus (c:code) (ast:regex) (plus_bc:code Array.t) (s:string) (o:oracles) (dir:direction) (start_cp:int) (capture:Regs.regs) (look:Regs.regs) (quant:Regs.regs) (start_clock:int) (cdn:cdns): thread option =
  if !verbose then Printf.printf "%s - %s\n" ("\n\027[36mInterpreter:\027[0m "^s) (print_direction dir);
  if !verbose then Printf.printf "%s\n" (print_code c);
  if !verbose then Printf.printf "%s\n" (print_cdns cdn);
  if !verbose then Printf.printf "%s\n" (print_context (cp_context start_cp s dir));
  let initstate = init_state c start_cp capture look quant start_clock (cp_context start_cp s dir) in
  let result = find_match c s initstate o dir cdn in
  (* reconstruct + groups *)
  let full_result =
    match result with
    | None -> None
    | Some thread -> Some (reconstruct_plus_groups thread ast plus_bc s o dir)
  in
  if !verbose then Printf.printf "%s\n" ("\027[36mResult:\027[0m "^(print_match full_result));
  full_result


(* (\* running the interpreter using the default initial state *\)
 * let interp_default_init (cr:compiled_regex) (s:string) (o:oracle) (dir:direction) (cdn:cdns): thread option =
 *   let maxcap = max_group cr.ast in
 *   let maxlook = max_lookaround cr.ast in
 *   let maxquant = max_quant cr.ast in
 *   let capture = Regs.init_regs (2*maxcap+2) in
 *   let look = Regs.init_regs (maxlook+1) in
 *   let quant = Regs.init_regs (maxquant+1) in
 *   interp cr s o dir (init_cp dir (String.length s)) capture look quant 0 cdn
 *
 * (\* for tests, sometimes we only want to know if there is a match *\)
 * let boolean_interp (cr:compiled_regex) (s:string) (o:oracle) (dir:direction) (cdn:cdns): bool =
 *   match (interp_default_init cr s o dir cdn) with
 *   | None -> false
 *   | _ -> true *)


(* the following functions work on the main regex, in its compiled_regex form *)


(** * Bulding the Oracle  *)
(* we consider lookarounds by reverse order of their identifiers *)
(* we do not need to do this for the main regex *)

let build_oracle (cr:compiled_regex) (str:string): oracles =
  let maxlook = max_lookaround cr.main_ast in
  let look_cnts = cr.look_bc |> Array.map size in
  let os = create_oracles (String.length str) (look_cnts) in
  for lid = maxlook downto 1 do
    let bytecode = cr.look_bc.(lid) in
    (* let looktype = cr.look_types.(lid) in *)
    (* Todo: handle backward lookaround too*)
    let direction = Forward(*oracle_direction looktype*) in
    let lookcdn = cr.look_cdns.(lid) in
    (* TODO: we could reuse capture, lookmem and quants instead of reallocating for each lookaround *)
    if !verbose then Printf.printf "%s\n" (print_code bytecode);
    if !verbose then Printf.printf "%s\n" (print_cdns lookcdn);
    (* no need to call find_match_plus, we don't care about any capture groups *)
    (* inside lookarounds in the oracle building phase *)
    (* Todo: precompute cdn so we dont need to calculate every time *)
    for  i=0 to (String.length str) do 
      let initctx = cp_context i str direction in
      let cdnt = build_cdn lookcdn i os initctx direction in
      ignore(dfs bytecode str 0 i os.(lid) os direction lookcdn cdnt);
    done;
  done;
  Printf.printf "%s\n" (print_oracles os);
  flush stdout;
  os                             (* returning the modified oracle *)
let set_shared_res (cell: cell) (shared_res: match_result) (clock:int) : bool = 
  if cell.reg <> -1 then begin
    let res_reg = match cell.regtype with
    | Capture -> shared_res.capture
    | Lookaround -> shared_res.lookaround
    | Quantifier -> shared_res.quantifier
    in
    if Option.is_none (Array_Regs.get_clock res_reg cell.reg) then begin
      ignore(Array_Regs.set_reg res_reg cell.reg (Some cell.cp) clock);
      true
    end
    else false
  end
  else false
(** * Finding the main match and reconstructing lookaround capture groups  *)
let rec dfs2 (o:oracle)(pos:int) (state:int) (shared_res:match_result) (oracle_res: oracle_res) (clock:int):unit = 
  (* this is a tree so no need for visited check *)
  let cell = o.(pos).(state) in
  let modified = set_shared_res cell shared_res clock in
  if state = 0 then begin
    if oracle_res.(pos).accept then
      oracle_res.(pos) <- copy_match_result shared_res ;
      (*Todo: let before_thread = init_thread oracle_res.(pos).capture initlook initquant 
      let new_thread = reconstruct_plus_groups thread cr.look_ast.(lid) cr.plus_bc str os Forward in
      oracle_res.(pos).capture <- new_thread.capture_regs; *)
  end;

  List.iter (fun (prev_pos, prev_state) ->
    dfs2 o prev_pos prev_state shared_res oracle_res (clock-1)
  ) cell.prev_states;

  if modified then begin
    let res_reg = match cell.regtype with
    | Capture -> shared_res.capture
    | Lookaround -> shared_res.lookaround
    | Quantifier -> shared_res.quantifier
    in
    res_reg.a_cp.(cell.reg) <- -1;
    res_reg.a_clk.(cell.reg) <- -1;
    ignore(Array_Regs.set_reg res_reg cell.reg None (-1));
  end

let add_arr (regs:Regs.regs) (arr_regs: Array_Regs.regs): unit = 
  let n = Array.length arr_regs.a_clk in
  for i =0 to (n-1) do
    if int_of_opt (Array_Regs.get_clock arr_regs i) <> -1 then
      ignore(Regs.set_reg regs i (Array_Regs.get_cp arr_regs i) (int_of_opt (Array_Regs.get_clock arr_regs i)));
  done

(* what is get_cp time complexity? *)
let rec update_regs (oracle_res:oracle_res) (lid:int) (capture_l: Regs.regs list) (look_l: Regs.regs list) (quant_l: Regs.regs list)
        : Regs.regs list * Regs.regs list * Regs.regs list =
  match capture_l, look_l, quant_l with
  | [], [], [] -> ([], [], [])
  | capture :: capture_rest, look :: look_rest, quant :: quant_rest when Regs.get_cp look lid <> None->
    let cp = Option.get (Regs.get_cp look lid) in
    let rc = ref capture and rl = ref look and rq = ref quant in
    add_arr !rc oracle_res.(cp).capture;
    add_arr !rl oracle_res.(cp).lookaround;
    add_arr !rq oracle_res.(cp).quantifier;
    let (capture_acc, look_acc, quant_acc) =
      update_regs oracle_res lid capture_rest look_rest quant_rest in
    (!rc :: capture_acc, !rl :: look_acc, !rq :: quant_acc)

  | capture :: capture_rest, look :: look_rest, quant :: quant_rest ->
    let (capture_acc, look_acc, quant_acc) =
      update_regs oracle_res lid capture_rest look_rest quant_rest in
    (capture :: capture_acc, look :: look_acc, quant :: quant_acc)
  | _ -> failwith "Lists must have the same length"
(* returns the register array if there is a match *)
(* also filters the return value for capture reset *)
let build_capture (cr:compiled_regex) (str:string) (os:oracles): (int Array.t) list =
  let max_look = max_lookaround cr.main_ast in
  let max_cap = max_group cr.main_ast in
  let max_quant = max_quant cr.main_ast in
  let capture = Regs.init_regs(2*max_cap+2) in
  let look = Regs.init_regs (max_look+1) in
  let quant = Regs.init_regs (max_quant+1) in
  let main_bytecode = cr.main_bc in
  let main_cdn = cr.main_cdns in
  (* performing the match of the main expression, with plus group reconstruction *)
  let main_result =
    find_match_plus main_bytecode cr.main_ast cr.plus_bc str os Forward 0 capture look quant 0 main_cdn in
  match main_result with
  | None -> []
  | Some thread ->
     (* we have a match and want to rebuild capture groups in lookarounds*)
    let capture_list =ref (Regs.divide thread.capture_regs) in
    let look_list = ref (Regs.divide thread.look_regs) in
    let quant_list = ref (Regs.divide thread.quant_regs) in
    for lid=1 to max_look do
      match cr.look_types.(lid) with
      | Lookahead | Lookbehind ->
      let oracle_res = create_oracle_res (String.length str) in
      let cp_list = !look_list |> List.map (fun x -> Regs.get_cp x lid) in
      init_oracle_res oracle_res cp_list (2*max_cap+2) (max_look+1) (max_quant+1);

      let n = String.length str in
      let m = Array.length cr.look_bc.(lid) in
      for i=0 to n do (* start dfs from accepting state *)
        let shared_res = create_match_result (2*max_cap+2) (max_look+1) (max_quant+1) in
        (* only check the accept which exit allowed is true *)
        dfs2 os.(lid) i (2*m - 2) shared_res oracle_res ((n+1)*(m*2));
      done;
      let (new_capture_list, new_look_list, new_quant_list) =
        update_regs oracle_res lid !capture_list !look_list !quant_list in

      let c, l, q =
        reconstruct_plus_groups_loop
          new_capture_list new_look_list new_quant_list
          cr.look_ast.(lid) cr.plus_bc str os Forward
      in
      capture_list := c;
      look_list := l;
      quant_list := q;
      
      |_ -> ();
    done;
    (* if !debug then
      begin
        Printf.printf "regs: %s\n%!" (Regs.to_string !capture);
        let (prefilter,preclocks) = Regs.to_arrays(!capture) in
        let (_,quantclocks) = Regs.to_arrays(!quant) in
        Printf.printf "pre-filtering regs: %s\n%!" (debug_regs [prefilter]);
        Printf.printf "pre-filtering clocks: %s\n%!" (debug_regs [preclocks]);
        Printf.printf "pre-filtering quant clocks: %s\n%!" (debug_regs [quantclocks]);
    end; *)
    
    thread.capture_regs <- Regs.combine !capture_list;
    thread.look_regs <- Regs.combine !look_list;
    thread.quant_regs <- Regs.combine !quant_list;

    let match_capture = filter_reset cr.main_ast (thread.capture_regs) (thread.look_regs) (thread.quant_regs) (-1) in (* filtering old values *)
    if !debug then Printf.printf "filtered regs: %s\n%!" (debug_regs match_capture);
    match_capture



(** * The Full matcher  *)
(* builds the oracle, then matches the main expression and rebuilds missing capture groups, and filters *)

let matcher (cr:compiled_regex) (str:string) : (int Array.t) list =
  let o = build_oracle cr str in
  if !debug then
    Printf.printf "%s\n" (print_oracles o);
  let ca = build_capture cr str o in
  if !verbose then
    Printf.printf "%s\n" (print_result cr.main_ast str ca);
  ca

let full_match (raw:raw_regex) (str:string) : (int Array.t) list =
  let re = annotate raw in
  let cr = full_compilation re false in
  matcher cr str

let get_linear_result (raw:raw_regex) (str:string) : string =
  let capop = full_match raw str in
  print_result (annotate raw) str capop

end
