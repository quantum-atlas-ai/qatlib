/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockStackStages
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPropagationPolytime
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPenaltyMachine

@[expose] public section

/-!
# A uniform compiler for both local endpoint descriptions

A circuit description supplies the computation wire count, the clock
edge count determined by the gate list, and the raw gate wire pairs.
The machine generates all three term lists and writes a shared
endpoint description. Its initial term is followed by the complete
final list. The initial endpoint reuses the penalty suffix of the
final list, so the input coefficient table is referenced only once.
-/

set_option autoImplicit false

open Turing StateTransition
open Turing.TM2.Stmt

namespace Qatlib.Papers.AdiabEquiv04.MainResults

namespace EndpointMachine

/-- The propagation, input-penalty, clock-penalty, and output work stacks. -/
abbrev Stack := PropagationStack ⊕ ((Fin 3 ⊕ Fin 3) ⊕ Fin 2)

/-- Control phases for header reading, the three native generators,
and the three output transfers. -/
abbrev Label := Bool ⊕ (PropagationLabel ⊕ ((Fin 3 ⊕ Fin 3) ⊕ (Fin 3 × Bool)))

/-- Place a propagation label in the combined machine. -/
def propLabel (l : PropagationLabel) : Label := .inr (.inl l)

/-- Place a penalty label in its chosen stage of the combined machine. -/
def penaltyLabel (clock : Bool) (l : Fin 3) : Label :=
  .inr (.inr (.inl (if clock then .inr l else .inl l)))

/-- Select the stack containing the raw unary count for the indicated penalty. -/
def counterStack (clock : Bool) : Stack :=
  .inr (.inl (if clock then .inr 0 else .inl 0))

/-- Select the next segment to transfer to the final output, in
reverse segment order. -/
def transferStack (phase : Fin 3) : Stack :=
  if phase = 0 then .inr (.inl (.inr 2))
  else if phase = 1 then .inr (.inl (.inl 2))
  else .inl .output

/-- The temporary stack used to reverse a generated address segment. -/
def reverseStack : Stack := .inr (.inr 0)

/-- The final output stack, in reading order. -/
def outputStack : Stack := .inr (.inr 1)

/-- Select the segment-transfer phase and the direction of the transfer. -/
def transferLabel (phase : Fin 3) (restore : Bool) : Label :=
  .inr (.inr (.inr (phase, restore)))

/-- Place the first penalty stage on the left of the stack order. -/
def inputOrder : Stack ≃ Fin 3 ⊕ (PropagationStack ⊕ (Fin 3 ⊕ Fin 2)) where
  toFun
    | .inl p => .inr (.inl p)
    | .inr (.inl (.inl i)) => .inl i
    | .inr (.inl (.inr c)) => .inr (.inr (.inl c))
    | .inr (.inr o) => .inr (.inr (.inr o))
  invFun
    | .inl i => .inr (.inl (.inl i))
    | .inr (.inl p) => .inl p
    | .inr (.inr (.inl c)) => .inr (.inl (.inr c))
    | .inr (.inr (.inr o)) => .inr (.inr o)
  left_inv s := by
    rcases s with p | ((i | c) | o) <;> rfl
  right_inv s := by
    rcases s with i | (p | (c | o)) <;> rfl

/-- Place the adjacent-clock stage on the left of the stack order. -/
def clockOrder : Stack ≃ Fin 3 ⊕ (PropagationStack ⊕ (Fin 3 ⊕ Fin 2)) where
  toFun
    | .inl p => .inr (.inl p)
    | .inr (.inl (.inl i)) => .inr (.inr (.inl i))
    | .inr (.inl (.inr c)) => .inl c
    | .inr (.inr o) => .inr (.inr (.inr o))
  invFun
    | .inl c => .inr (.inl (.inr c))
    | .inr (.inl p) => .inl p
    | .inr (.inr (.inl i)) => .inr (.inl (.inl i))
    | .inr (.inr (.inr o)) => .inr (.inr o)
  left_inv s := by
    rcases s with p | ((i | c) | o) <;> rfl
  right_inv s := by
    rcases s with c | (p | (i | o)) <;> rfl

/-- The finite program reads the two counts, executes all three native
generators, then combines the emitted segments and the initial tag. -/
def program : Label → TM2.Stmt (fun _ : Stack => Bool) Label (Option Bool)
  | .inl clock =>
    pop (.inl .input) (fun _ b => b) <|
      branch Option.isNone halt <|
        branch (fun b => b.getD false)
          (push (counterStack clock) (fun _ => true) (goto (fun _ => .inl clock)))
          (load (fun _ => none)
            (goto (fun _ => if clock then propLabel .select else .inl true)))
  | .inr (.inl l) =>
    extendBoolStatement Sum.inl propLabel (penaltyLabel false 0) (propagationCompilerProgram l)
  | .inr (.inr (.inl (.inl l))) =>
    extendBoolStatement (fun j => inputOrder.symm (.inl j)) (penaltyLabel false)
      (penaltyLabel true 0) (penaltyCompilerProgram false l)
  | .inr (.inr (.inl (.inr l))) =>
    extendBoolStatement (fun j => clockOrder.symm (.inl j)) (penaltyLabel true)
      (transferLabel 0 false) (penaltyCompilerProgram true l)
  | .inr (.inr (.inr (phase, false))) =>
    pop (transferStack phase) (fun _ b => b) <|
      branch Option.isNone (goto (fun _ => transferLabel phase true)) <|
        push reverseStack (fun b => b.getD false) (goto (fun _ => transferLabel phase false))
  | .inr (.inr (.inr (phase, true))) =>
    pop reverseStack (fun _ b => b) <|
      branch Option.isNone
        (if phase = 2 then push outputStack (fun _ => false) halt
         else goto (fun _ => transferLabel (phase + 1) false)) <|
        push outputStack (fun b => b.getD false) (goto (fun _ => transferLabel phase true))

/-- The single finite machine for generating both local endpoint descriptions. -/
abbrev machine : FinTM2 where
  K := Stack
  k₀ := .inl .input
  k₁ := outputStack
  Γ _ := Bool
  Λ := Label
  main := .inl false
  σ := Option Bool
  initialState := none
  m := program

/-- All stacks of the combined configuration, grouped by stage. -/
def stackLists (prop : PropagationStack → List Bool) (computational clock : Fin 3 → List Bool)
    (output : Fin 2 → List Bool) : Stack → List Bool :=
  Sum.elim prop (Sum.elim (Sum.elim computational clock) output)

/-- A configuration displaying the stacks for each stage separately. -/
def cfg (l : Option Label) (v : Option Bool) (prop : PropagationStack → List Bool)
    (computational clock : Fin 3 → List Bool) (output : Fin 2 → List Bool) : machine.Cfg :=
  ⟨l, v, stackLists prop computational clock output⟩

/-- A stack group whose only potentially populated stack is its output. -/
def finalStacks (rev out : List Bool) : Fin 2 → List Bool :=
  fun i => if i = 0 then rev else out

/-- The full input encodes the two sizes and the untagged gate wire pairs. -/
def inputBits (desc : ℕ × List (ℕ × ℕ)) : List Bool :=
  ClockTermCode.unaryWord desc.1 ++ ClockTermCode.unaryWord (desc.2.length - 1) ++
    rawGateWireBits desc.2

/-- The shared endpoint output begins with the initial-clock tag and
then has the propagation, input, and adjacent-clock lists. -/
def outputBits (desc : ℕ × List (ℕ × ℕ)) : List Bool :=
  false :: (propagationAddressBits desc.2 ++ penaltyAddressBits false desc.1 ++
    penaltyAddressBits true (desc.2.length - 1))

/-- Exact native transitions of the assembled machine. -/
def At (t : ℕ) (a b : machine.Cfg) : Prop :=
  (flip bind machine.step)^[t] (some a) = some b

/-- Embed one native transition in the execution relation. -/
theorem At.one {a b : machine.Cfg} (h : machine.step a = some b) : At 1 a b := h

/-- Consecutive exact executions add their counts. -/
theorem At.append {m n : ℕ} {a b c : machine.Cfg} (h : At m a b) (g : At n b c) :
    At (m + n) a c := by
  unfold At at *
  rw [Nat.add_comm m n, Function.iterate_add_apply, h, g]

/-- The propagated stage runs on its original five stacks and
continues at the start of the input-penalty generator. -/
theorem run_propagation (gates : List (ℕ × ℕ))
    (wi wc : Fin 3 → List Bool) (out : Fin 2 → List Bool) :
    At (PropagationMachineProof.totalSteps gates)
      (cfg (some (propLabel .select)) none
        (PropagationMachineProof.stackLists (rawGateWireBits gates) [] [] [] []) wi wc out)
      (cfg (some (penaltyLabel false 0)) none
        (PropagationMachineProof.stackLists [] [] [] [] (propagationAddressBits gates)) wi wc out) := by
  have h := extend_bool_execution (Equiv.refl Stack) propLabel (penaltyLabel false 0)
    (Sum.elim (Sum.elim wi wc) out) propagationCompilerProgram program
    (fun l => rfl) _ _ _ (propagation_compiler_runs gates)
  rw [PropagationMachineProof.init_cfg, PropagationMachineProof.halt_cfg] at h
  exact h

/-- The input generator runs from its own counter and continues at
the start of the adjacent-clock generator. -/
theorem run_input_penalty (n : ℕ)
    (prop : PropagationStack → List Bool) (wc : Fin 3 → List Bool) (out : Fin 2 → List Bool) :
    At ((n + 1) ^ 2)
      (cfg (some (penaltyLabel false 0)) none prop
        (PenaltyMachineProof.stackLists (rawPenaltyCount n) [] []) wc out)
      (cfg (some (penaltyLabel true 0)) none prop
        (PenaltyMachineProof.stackLists [] [] (penaltyAddressBits false n)) wc out) := by
  let stageStart := PenaltyMachineProof.cfg false (some 0) none (rawPenaltyCount n) [] []
  let stageEnd := PenaltyMachineProof.cfg false none none [] [] (penaltyAddressBits false n)
  let extra := Sum.elim prop (Sum.elim wc out)
  have h := extend_bool_execution inputOrder (penaltyLabel false) (penaltyLabel true 0)
    extra (penaltyCompilerProgram false) program (fun l => rfl) ((n + 1) ^ 2) stageStart stageEnd
    (by
      change PenaltyMachineProof.At false ((n + 1) ^ 2) stageStart stageEnd
      have hrun := PenaltyMachineProof.enumerate false n none []
      simp only [List.append_nil] at hrun
      exact hrun)
  have hFrom : extendBoolConfiguration inputOrder (penaltyLabel false) (penaltyLabel true 0) extra stageStart =
      cfg (some (penaltyLabel false 0)) none prop
        (PenaltyMachineProof.stackLists (rawPenaltyCount n) [] []) wc out := by
    unfold extendBoolConfiguration cfg
    congr 1
    funext s
    rcases s with p | ((i | c) | o) <;> rfl
  have hTo : extendBoolConfiguration inputOrder (penaltyLabel false) (penaltyLabel true 0) extra stageEnd =
      cfg (some (penaltyLabel true 0)) none prop
        (PenaltyMachineProof.stackLists [] [] (penaltyAddressBits false n)) wc out := by
    unfold extendBoolConfiguration cfg
    congr 1
    funext s
    rcases s with p | ((i | c) | o) <;> rfl
  rw [hFrom, hTo] at h
  exact h

/-- The adjacent-clock generator runs from its own counter and
continues at the start of the output transfer. -/
theorem run_clock_penalty (n : ℕ)
    (prop : PropagationStack → List Bool) (wi : Fin 3 → List Bool) (out : Fin 2 → List Bool) :
    At ((n + 1) ^ 2)
      (cfg (some (penaltyLabel true 0)) none prop wi
        (PenaltyMachineProof.stackLists (rawPenaltyCount n) [] []) out)
      (cfg (some (transferLabel 0 false)) none prop wi
        (PenaltyMachineProof.stackLists [] [] (penaltyAddressBits true n)) out) := by
  let stageStart := PenaltyMachineProof.cfg true (some 0) none (rawPenaltyCount n) [] []
  let stageEnd := PenaltyMachineProof.cfg true none none [] [] (penaltyAddressBits true n)
  let extra := Sum.elim prop (Sum.elim wi out)
  have h := extend_bool_execution clockOrder (penaltyLabel true) (transferLabel 0 false)
    extra (penaltyCompilerProgram true) program (fun l => rfl) ((n + 1) ^ 2) stageStart stageEnd
    (by
      change PenaltyMachineProof.At true ((n + 1) ^ 2) stageStart stageEnd
      have hrun := PenaltyMachineProof.enumerate true n none []
      simp only [List.append_nil] at hrun
      exact hrun)
  have hFrom : extendBoolConfiguration clockOrder (penaltyLabel true) (transferLabel 0 false) extra stageStart =
      cfg (some (penaltyLabel true 0)) none prop wi
        (PenaltyMachineProof.stackLists (rawPenaltyCount n) [] []) out := by
    unfold extendBoolConfiguration cfg
    congr 1
    funext s
    rcases s with p | ((i | c) | o) <;> rfl
  have hTo : extendBoolConfiguration clockOrder (penaltyLabel true) (transferLabel 0 false) extra stageEnd =
      cfg (some (transferLabel 0 false)) none prop wi
        (PenaltyMachineProof.stackLists [] [] (penaltyAddressBits true n)) out := by
    unfold extendBoolConfiguration cfg
    congr 1
    funext s
    rcases s with p | ((i | c) | o) <;> rfl
  rw [hFrom, hTo] at h
  exact h

end EndpointMachine

end Qatlib.Papers.AdiabEquiv04.MainResults
