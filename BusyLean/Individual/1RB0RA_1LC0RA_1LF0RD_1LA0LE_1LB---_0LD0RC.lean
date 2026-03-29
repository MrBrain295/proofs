import BusyLean.BB62
import Std.Data.HashMap

/-!
# 1RB0RA_1LC0RA_1LF0RD_1LA0LE_1LB---_0LD0RC

This file defines the Turing machine
`1RB0RA_1LC0RA_1LF0RD_1LA0LE_1LB---_0LD0RC` and uses a small
simulation helper (written with the `BusyLean` alphabet and states) to
automatically recover the first few *high level* rules: consecutive
return points to state `A` together with a tape window around the head.

The goal is not to give a full proof about the machine, but to
mechanically compute the high level rules inside Lean so they can be
inspected or reused by other proofs.
-/

namespace «1RB0RA_1LC0RA_1LF0RD_1LA0LE_1LB---_0LD0RC»

open State Symbol

/-- The machine `1RB0RA_1LC0RA_1LF0RD_1LA0LE_1LB---_0LD0RC`. -/
def tm : TM62 := fun ⟨q, s⟩ =>
  match q, s with
  | A, 0 => some (1, R, B)  | A, 1 => some (0, R, A)
  | B, 0 => some (1, L, C)  | B, 1 => some (0, R, A)
  | C, 0 => some (1, L, F)  | C, 1 => some (0, R, D)
  | D, 0 => some (1, L, A)  | D, 1 => some (0, L, E)
  | E, 0 => some (1, L, B)  | E, 1 => none
  | F, 0 => some (0, L, D)  | F, 1 => some (0, R, C)

/-!
To extract the *high level* rules we perform a lightweight simulation
that only records the tape near the head whenever the control returns
to state `A`.  This is intentionally small and deterministic to keep
the implementation simple while still living inside Lean.
-/

open Std (HashMap)

/-- A simple simulator state that keeps track of the control state,
current head position, and a sparse tape (defaulting to `0`). -/
structure SimState where
  state : State := .A
  pos   : Int := 0
  tape  : HashMap Int Symbol := {}
  deriving Repr, Inhabited

/-- Read the current symbol under the head (defaults to `0`). -/
def SimState.read (σ : SimState) : Symbol :=
  σ.tape.findD σ.pos 0

/-- Write a symbol at the head position. -/
def SimState.write (σ : SimState) (s : Symbol) : SimState :=
  { σ with tape := σ.tape.insert σ.pos s }

/-- Advance one small step of the machine. Returns `none` on halt. -/
def stepSim (σ : SimState) : Option SimState := do
  let some (s', dir, q') := tm ⟨σ.state, σ.read⟩ | none
  let σ := σ.write s'
  let pos :=
    match dir with
    | R => σ.pos + 1
    | L => σ.pos - 1
  some { σ with state := q', pos }

/-- Extract a window of `2 * w + 1` cells centred on the head.

For index `i` in the returned list (with `0 ≤ i ≤ 2*w`), the entry
corresponds to the tape position `p + i - w`. In particular, the
element at index `w` is the symbol under the head (position `p`) and
index `0` is the symbol at `p - w`. -/
def window (w : Nat) (σ : SimState) : List Symbol :=
  let p := σ.pos
  List.range (2 * w + 1) |>.map (fun i =>
    σ.tape.findD (p + (Int.ofNat i) - Int.ofNat w) 0)

/-- Run the simulator starting from the blank configuration
(`state = A`, head at position `0`, blank tape), returning a list of
snapshots (step count, head position, and a small window) each time we
come back to state `A`. The `numReturns` parameter bounds how many
return points are collected. -/
partial def collectRules (numReturns : Nat) (w : Nat) : List (Nat × Int × List Symbol) :=
  let rec loop (n : Nat) (steps : Nat) (σ : SimState) (acc : List (Nat × Int × List Symbol)) :=
    if n = 0 then acc.reverse
    else
      match stepSim σ with
      | none => acc.reverse
      | some σ' =>
          let steps := steps + 1
          if σ'.state = A then
            loop (n - 1) steps σ' ((steps, σ'.pos, window w σ') :: acc)
          else loop n steps σ' acc
  loop numReturns 0 default []

/--
The first five high level rules: return points to state `A` starting
from the blank configuration. Each triple is `(steps, head position,
window around the head with radius 6)`.
-/
def firstFiveRules : List (Nat × Int × List Symbol) :=
  collectRules 5 6

-- These rules are computed, not guessed; the `#eval` is inexpensive.
#eval firstFiveRules

/-- Sanity check: the first five high level rules computed by the
simulator. The window has radius `6`, so each list has length `13`. -/
def expectedFirstFiveRules : List (Nat × Int × List Symbol) :=
  [
    (9,  -5, [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0]),
    (11, -3, [0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0]),
    (13, -1, [0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0]),
    (14,  0, [0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
    (15,  1, [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  ]

example : firstFiveRules = expectedFirstFiveRules := by decide

end «1RB0RA_1LC0RA_1LF0RD_1LA0LE_1LB---_0LD0RC»
