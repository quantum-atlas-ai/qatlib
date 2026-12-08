/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockCodeEncoding
public import Mathlib.Computability.TuringMachine.Computable

@[expose] public section

/-!
# Uniform generation of input and adjacent clock penalty addresses

The input and clock penalties of [AharonovEtAl2007Adiabatic], §3.1.1,
use one addressed term per computational wire and one per adjacent
clock pair. A fixed finite stack Turing machine generates each list
from a unary count. It constructs the addresses itself by a descending
counter and prepends their self-delimiting records in increasing order
on the output stack.
-/

set_option autoImplicit false

open Turing StateTransition
open Turing.TM2.Stmt

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- One transition label for each of the counter, writer, and restore loops. -/
def penaltyCompilerProgram (clock : Bool) :
    Fin 3 → Turing.TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 3) (Option Bool) :=
  fun label =>
    if label = 0 then
      pop 0 (fun _ b => b) (branch Option.isNone halt
        (push 2 (fun _ => false) (goto (fun _ => 1))))
    else if label = 1 then
      pop 0 (fun _ b => b) <|
        branch Option.isNone
          (push 2 (fun _ => false) <|
            push 2 (fun _ => true) <|
            if clock then push 2 (fun _ => true) (goto (fun _ => 2))
            else goto (fun _ => 2)) <|
          push 1 (fun _ => true) <|
          push 2 (fun _ => true) (goto (fun _ => 1))
    else
      pop 1 (fun _ b => b) (branch Option.isNone (goto (fun _ => 0))
        (push 0 (fun _ => true) (goto (fun _ => 2))))

/-- The finite machine for either the input-wire or adjacent-clock
address list. Only the initial tag differs. -/
abbrev penaltyCompiler (clock : Bool) : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool
  initialState := none
  m := penaltyCompilerProgram clock

/-- The raw input is a count of wires or adjacent clock pairs, encoded
as that many true bits. -/
def rawPenaltyCount (n : ℕ) : List Bool := List.replicate n true

/-- The two supported record tags encode the input and clock penalties. -/
def penaltyAddressTag (clock : Bool) : List Bool :=
  ClockTermCode.unaryWord (if clock then 2 else 1)

/-- Tagged unary records for the successive addresses below the given count. -/
def penaltyAddressBits (clock : Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => penaltyAddressBits clock n ++ (penaltyAddressTag clock ++ ClockTermCode.unaryWord n)

namespace PenaltyMachineProof

/-- The three stack lists in counter, scratch, and output order. -/
def stackLists (input scratch output : List Bool) : Fin 3 → List Bool :=
  fun i => if i = 0 then input else if i = 1 then scratch else output

/-- A configuration with its three stack lists displayed explicitly. -/
def cfg (clock : Bool) (label : Option (Fin 3)) (v : Option Bool)
    (input scratch output : List Bool) : (penaltyCompiler clock).Cfg :=
  ⟨label, v, stackLists input scratch output⟩

/-- Updating the counter stack preserves the scratch and output stacks. -/
private theorem update_counter (i s o u : List Bool) :
    Function.update (stackLists i s o) 0 u = stackLists u s o := by
  funext k
  fin_cases k <;> rfl

/-- Updating the scratch stack preserves the counter and output stacks. -/
private theorem update_scratch (i s o u : List Bool) :
    Function.update (stackLists i s o) 1 u = stackLists i u o := by
  funext k
  fin_cases k <;> rfl

/-- Updating the output stack preserves the counter and scratch stacks. -/
private theorem update_output (i s o u : List Bool) :
    Function.update (stackLists i s o) 2 u = stackLists i s u := by
  funext k
  fin_cases k <;> rfl

/-- Exact-step execution of the penalty address machine. -/
def At (clock : Bool) (steps : ℕ) (a b : (penaltyCompiler clock).Cfg) : Prop :=
  (flip bind (penaltyCompiler clock).step)^[steps] (some a) = some b

/-- One finite transition accounts for one native step. -/
theorem At.one {clock : Bool} {a b : (penaltyCompiler clock).Cfg}
    (h : (penaltyCompiler clock).step a = some b) : At clock 1 a b := h

/-- Consecutive native executions add their step counts. -/
theorem At.append {clock : Bool} {m n : ℕ} {a b c : (penaltyCompiler clock).Cfg}
    (h : At clock m a b) (g : At clock n b c) : At clock (m + n) a c := by
  unfold At at *
  rw [Nat.add_comm m n, Function.iterate_add_apply, h, g]

attribute [local simp] cfg FinTM2.step penaltyCompilerProgram Turing.TM2.step Turing.TM2.stepAux stackLists
  update_counter update_scratch update_output ClockTermCode.unaryWord List.replicate_succ

local macro "penalty_step" : tactic => `(tactic| (apply At.one; simp; rfl))

/-- A unary bit can be moved from just after to just before an
existing all-true prefix. -/
private theorem replicate_push (n : ℕ) (out : List Bool) :
    List.replicate n true ++ true :: out = true :: (List.replicate n true ++ out) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

/-- Write a whole unary index and the selected tag, using a scratch stack
to retain the original counter. -/
theorem write_index (clock : Bool) (n : ℕ) (v : Option Bool) (scratch out : List Bool) :
    At clock (n + 1)
      (cfg clock (some 1) v (List.replicate n true) scratch out)
      (cfg clock (some 2) none [] (List.replicate n true ++ scratch)
        (penaltyAddressTag clock ++ (List.replicate n true ++ out))) := by
  induction n generalizing v scratch out with
  | zero =>
    cases clock <;> simp only [penaltyAddressTag, Bool.false_eq_true, ↓reduceIte] <;> penalty_step
  | succ n ih =>
    have h : At clock 1
        (cfg clock (some 1) v (List.replicate (n + 1) true) scratch out)
        (cfg clock (some 1) (some true) (List.replicate n true) (true :: scratch) (true :: out)) := by
      penalty_step
    simpa only [Nat.add_comm 1 (n + 1), replicate_push, List.replicate_succ, List.cons_append]
      using h.append (ih (some true) (true :: scratch) (true :: out))

/-- Restore the index for the next lower record. -/
theorem restore_index (clock : Bool) (n : ℕ) (v : Option Bool) (idx out : List Bool) :
    At clock (n + 1)
      (cfg clock (some 2) v idx (List.replicate n true) out)
      (cfg clock (some 0) none (List.replicate n true ++ idx) [] out) := by
  induction n generalizing v idx with
  | zero => penalty_step
  | succ n ih =>
    have h : At clock 1
        (cfg clock (some 2) v idx (List.replicate (n + 1) true) out)
        (cfg clock (some 2) (some true) (true :: idx) (List.replicate n true) out) := by
      penalty_step
    simpa only [Nat.add_comm 1 (n + 1), replicate_push, List.replicate_succ, List.cons_append]
      using h.append (ih (some true) (true :: idx))

/-- With one counter bit removed, writing and restoring one record
for address `n` takes exactly `2 n + 3` transitions. -/
theorem emit_one (clock : Bool) (n : ℕ) (v : Option Bool) (out : List Bool) :
    At clock (2 * n + 3)
      (cfg clock (some 0) v (List.replicate (n + 1) true) [] out)
      (cfg clock (some 0) none (List.replicate n true) []
        ((penaltyAddressTag clock ++ ClockTermCode.unaryWord n) ++ out)) := by
  have hSelect : At clock 1
      (cfg clock (some 0) v (List.replicate (n + 1) true) [] out)
      (cfg clock (some 1) (some true) (List.replicate n true) [] (false :: out)) := by
    penalty_step
  have h := hSelect.append (write_index clock n (some true) [] (false :: out))
  simp only [List.append_nil] at h
  have hr := restore_index clock n none [] (penaltyAddressTag clock ++
    (List.replicate n true ++ false :: out))
  simp only [List.append_nil] at hr
  have hPath := h.append hr
  rw [show 2 * n + 3 = 1 + (n + 1) + (n + 1) by omega]
  simpa only [ClockTermCode.unaryWord, List.append_assoc, List.singleton_append] using hPath

/-- Starting at the given count, the entire list is emitted and the
machine halts after precisely the square of the count plus one. -/
theorem enumerate (clock : Bool) (n : ℕ) (v : Option Bool) (out : List Bool) :
    At clock ((n + 1) ^ 2)
      (cfg clock (some 0) v (List.replicate n true) [] out)
      (cfg clock none none [] [] (penaltyAddressBits clock n ++ out)) := by
  induction n generalizing v out with
  | zero => penalty_step
  | succ n ih =>
    have h := (emit_one clock n v out).append
      (ih none ((penaltyAddressTag clock ++ ClockTermCode.unaryWord n) ++ out))
    rw [show (n + 1 + 1) ^ 2 = (2 * n + 3) + (n + 1) ^ 2 by ring]
    simpa only [penaltyAddressBits, List.append_assoc] using h

/-- The raw count is the only populated stack at initialization. -/
theorem init_cfg (clock : Bool) (bits : List Bool) :
    initList (penaltyCompiler clock) bits = cfg clock (some 0) none bits [] [] := by
  unfold initList cfg
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The address list is the only populated stack upon halting. -/
theorem halt_cfg (clock : Bool) (bits : List Bool) :
    haltList (penaltyCompiler clock) bits = cfg clock none none [] [] bits := by
  unfold haltList cfg
  congr 1
  funext i
  fin_cases i <;> rfl

end PenaltyMachineProof

/-- The single finite machine decodes a raw count and uniformly produces
the addressed penalty records in at most a quadratic number of steps. -/
noncomputable def penaltyCompilerPolytime (clock : Bool) :
    TM2ComputableInPolyTime rawPenaltyCount (id : List Bool → List Bool) (penaltyAddressBits clock) where
  tm := penaltyCompiler clock
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := (Polynomial.X + 1) ^ 2
  outputsFun n := {
    steps := (n + 1) ^ 2
    evals_in_steps := by
      change (flip bind (penaltyCompiler clock).step)^[(n + 1) ^ 2]
        (some (initList (penaltyCompiler clock) (List.map id (rawPenaltyCount n)))) =
        some (haltList (penaltyCompiler clock) (List.map id (penaltyAddressBits clock n)))
      rw [List.map_id, List.map_id, PenaltyMachineProof.init_cfg, PenaltyMachineProof.halt_cfg]
      simpa [rawPenaltyCount, PenaltyMachineProof.At] using PenaltyMachineProof.enumerate clock n none []
    steps_le_m := by simp [rawPenaltyCount]
  }

/-- The emitted address sequence uses exactly the increasing indices
of the finite address range. -/
private theorem penalty_address_indices (clock : Bool) (n : ℕ) :
    penaltyAddressBits clock n =
      (List.finRange n).flatMap (fun i => penaltyAddressTag clock ++ ClockTermCode.unaryWord i.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [penaltyAddressBits, ih, List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
    simp

/-- The input penalty compiler produces exactly the addressed input
terms in the physical endpoint code. -/
theorem penalty_inputs_match_clock_code (n L : ℕ) :
    penaltyAddressBits false n =
      ClockTermCode.encode ((List.finRange n).map (ClockTermCode.input (L := L))) := by
  rw [penalty_address_indices]
  simp [ClockTermCode.encode, List.flatMap_map, ClockTermCode.bits,
    ClockTermCode.words, penaltyAddressTag]

/-- The adjacent clock penalty compiler produces exactly the addressed
clock terms in the physical endpoint code. -/
theorem penalty_edges_match_clock_code (n L : ℕ) :
    penaltyAddressBits true (L - 1) =
      ClockTermCode.encode ((List.finRange (L - 1)).map
        (ClockTermCode.clockPenalty (n := n) (L := L))) := by
  rw [penalty_address_indices]
  simp [ClockTermCode.encode, List.flatMap_map, ClockTermCode.bits,
    ClockTermCode.words, penaltyAddressTag]

end Qatlib.Papers.AdiabEquiv04.MainResults
