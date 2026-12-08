/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockEndpointMachine

@[expose] public section

/-!
# Execution of the endpoint compiler's header and output transfer

These proofs count the native transitions of the single finite
machine on the normalized input and the shared endpoint output.
-/

set_option autoImplicit false

open Turing StateTransition

namespace Qatlib.Papers.AdiabEquiv04.MainResults.EndpointMachine

/-- The designated input stack. -/
private abbrev sourceStack : Stack := .inl .input

/-- The assembled configuration with an ungrouped stack map. -/
private def flat (l : Option Label) (v : Option Bool) (f : Stack → List Bool) : machine.Cfg :=
  ⟨l, v, f⟩

/-- Replace two stacks while preserving all the others. -/
private def replace (f : Stack → List Bool) (a b : Stack) (x y : List Bool) :
    Stack → List Bool :=
  Function.update (Function.update f a x) b y

/-- The replaced first stack is visible when the addresses are distinct. -/
private theorem replace_first (f : Stack → List Bool) {a b : Stack} (h : a ≠ b)
    (x y : List Bool) : replace f a b x y a = x := by
  simp [replace, h]

/-- The second stack is always selected by its own address. -/
private theorem replace_second (f : Stack → List Bool) (a b : Stack) (x y : List Bool) :
    replace f a b x y b = y := by
  simp [replace]

/-- A single replacement of the first stack leaves the second intact. -/
private theorem replace_update_first (f : Stack → List Bool) {a b : Stack} (h : a ≠ b)
    (x y z : List Bool) :
    Function.update (replace f a b x y) a z = replace f a b z y := by
  unfold replace
  rw [Function.update_comm h.symm, Function.update_idem]

/-- A replacement of the second stack retains the first replacement. -/
private theorem replace_update_second (f : Stack → List Bool) (a b : Stack)
    (x y z : List Bool) :
    Function.update (replace f a b x y) b z = replace f a b x z := by
  simp [replace]

/-- The parser never uses its input stack as a counter. -/
private theorem source_ne_counter (clock : Bool) : sourceStack ≠ counterStack clock := by
  cases clock <;> decide

/-- An emitted segment never occupies the temporary reverse stack. -/
private theorem transfer_ne_reverse (phase : Fin 3) : transferStack phase ≠ reverseStack := by
  fin_cases phase <;> decide

/-- The temporary reverse and final output stacks are distinct. -/
private theorem reverse_ne_output : reverseStack ≠ outputStack := by decide

attribute [local simp] flat FinTM2.step program Turing.TM2.step Turing.TM2.stepAux
  replace_first replace_second replace_update_first replace_update_second
  source_ne_counter transfer_ne_reverse reverse_ne_output

/-- An extra true bit can be added on either side of a true prefix. -/
private theorem replicate_push (n : ℕ) (out : List Bool) :
    List.replicate n true ++ true :: out = true :: (List.replicate n true ++ out) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

/-- Read a unary header field in exactly one transition per bit, collecting
its true prefix in the selected counter stack. -/
private theorem read_count (clock : Bool) (n : ℕ) (tail acc : List Bool)
    (v : Option Bool) (f : Stack → List Bool) :
    At (n + 1)
      (flat (some (.inl clock)) v (replace f sourceStack (counterStack clock)
        (ClockTermCode.unaryWord n ++ tail) acc))
      (flat (some (if clock then propLabel .select else .inl true)) none
        (replace f sourceStack (counterStack clock) tail (List.replicate n true ++ acc))) := by
  induction n generalizing acc v with
  | zero =>
    apply At.one
    simp [ClockTermCode.unaryWord]
    rfl
  | succ n ih =>
    have h : At 1
        (flat (some (.inl clock)) v (replace f sourceStack (counterStack clock)
          (ClockTermCode.unaryWord (n + 1) ++ tail) acc))
        (flat (some (.inl clock)) (some true) (replace f sourceStack (counterStack clock)
          (ClockTermCode.unaryWord n ++ tail) (true :: acc))) := by
      apply At.one
      simp [ClockTermCode.unaryWord, List.replicate_succ]
      rfl
    simpa only [Nat.add_comm 1 (n + 1), replicate_push, List.replicate_succ, List.cons_append]
      using h.append (ih (true :: acc) (some true))

/-- Move one segment from its dedicated stack onto the reverse stack,
stopping on the first empty-pop transition. -/
private theorem collect (phase : Fin 3) (bits rev : List Bool)
    (v : Option Bool) (f : Stack → List Bool) :
    At (bits.length + 1)
      (flat (some (transferLabel phase false)) v
        (replace f (transferStack phase) reverseStack bits rev))
      (flat (some (transferLabel phase true)) none
        (replace f (transferStack phase) reverseStack [] (bits.reverse ++ rev))) := by
  induction bits generalizing rev v with
  | nil =>
    apply At.one
    simp [transferLabel]
    rfl
  | cons b bits ih =>
    have h : At 1
        (flat (some (transferLabel phase false)) v
          (replace f (transferStack phase) reverseStack (b :: bits) rev))
        (flat (some (transferLabel phase false)) (some b)
          (replace f (transferStack phase) reverseStack bits (b :: rev))) := by
      apply At.one
      simp [transferLabel]
      rfl
    simpa only [List.length_cons, Nat.add_comm 1 (bits.length + 1), List.reverse_cons,
      List.append_assoc, List.singleton_append] using h.append (ih (b :: rev) (some b))

/-- The end of a transfer either switches to the next segment or emits
the initial-clock tag and halts. -/
private def afterTransfer (phase : Fin 3) (out : List Bool) (f : Stack → List Bool) : machine.Cfg :=
  if phase = 2 then flat none none (replace f reverseStack outputStack [] (false :: out))
  else flat (some (transferLabel (phase + 1) false)) none
    (replace f reverseStack outputStack [] out)

/-- Drain the reverse stack into the output, with one transition for
each bit and one final branch transition. -/
private theorem drain (phase : Fin 3) (rev out : List Bool)
    (v : Option Bool) (f : Stack → List Bool) :
    At (rev.length + 1)
      (flat (some (transferLabel phase true)) v (replace f reverseStack outputStack rev out))
      (afterTransfer phase (rev.reverse ++ out) f) := by
  induction rev generalizing out v with
  | nil =>
    apply At.one
    by_cases h : phase = 2
    · simp [transferLabel, afterTransfer, h]
      rfl
    · simp [transferLabel, afterTransfer, h]
      rfl
  | cons b rev ih =>
    have h : At 1
        (flat (some (transferLabel phase true)) v (replace f reverseStack outputStack (b :: rev) out))
        (flat (some (transferLabel phase true)) (some b)
          (replace f reverseStack outputStack rev (b :: out))) := by
      apply At.one
      simp [transferLabel]
      rfl
    simpa only [List.length_cons, Nat.add_comm 1 (rev.length + 1), List.reverse_cons,
      List.append_assoc, List.singleton_append] using h.append (ih (b :: out) (some b))

/-- All three working groups after consuming the supplied portion of the header. -/
private def headerStacks (bits : List Bool) (n e : ℕ) : Stack → List Bool :=
  stackLists (PropagationMachineProof.stackLists bits [] [] [] [])
    (PenaltyMachineProof.stackLists (rawPenaltyCount n) [] [])
    (PenaltyMachineProof.stackLists (rawPenaltyCount e) [] []) (finalStacks [] [])

/-- Selected header update on the grouped stack description. -/
private theorem replace_header (clock : Bool) (n e : ℕ) (bits rest value : List Bool) :
    replace (headerStacks bits n e) sourceStack (counterStack clock) rest value =
      stackLists (PropagationMachineProof.stackLists rest [] [] [] [])
        (PenaltyMachineProof.stackLists (if clock then rawPenaltyCount n else value) [] [])
        (PenaltyMachineProof.stackLists (if clock then value else rawPenaltyCount e) [] [])
        (finalStacks [] []) := by
  funext k
  rcases k with p | ((i | c) | o)
  · cases p <;> cases clock <;> rfl
  · fin_cases i <;> cases clock <;> rfl
  · fin_cases c <;> cases clock <;> rfl
  · fin_cases o <;> cases clock <;> rfl

/-- The two unary fields leave the raw gate pairs at the input and
the two exact counters on their designated stacks. -/
theorem run_header (desc : ℕ × List (ℕ × ℕ)) :
    At ((desc.1 + 1) + (desc.2.length - 1 + 1))
      (initList machine (inputBits desc))
      (cfg (some (propLabel .select)) none
        (PropagationMachineProof.stackLists (rawGateWireBits desc.2) [] [] [] [])
        (PenaltyMachineProof.stackLists (rawPenaltyCount desc.1) [] [])
        (PenaltyMachineProof.stackLists (rawPenaltyCount (desc.2.length - 1)) [] [])
        (finalStacks [] [])) := by
  let e := desc.2.length - 1
  let payload := rawGateWireBits desc.2
  let tail := ClockTermCode.unaryWord e ++ payload
  have h₁ := read_count false desc.1 tail [] none (headerStacks [] 0 0)
  have h₂ := read_count true e payload [] none (headerStacks [] desc.1 0)
  simp only [replace_header, List.append_nil, Bool.false_eq_true, ite_false] at h₁
  simp only [replace_header, List.append_nil] at h₂
  have start : initList machine (inputBits desc) =
      flat (some (.inl false)) none (headerStacks (ClockTermCode.unaryWord desc.1 ++ tail) 0 0) := by
    unfold initList flat headerStacks
    congr 1
    funext k
    rcases k with p | ((i | c) | o)
    · cases p <;> simp [inputBits, tail, payload, List.append_assoc] <;> rfl
    · fin_cases i <;> rfl
    · fin_cases c <;> rfl
    · fin_cases o <;> rfl
  rw [start]
  exact h₁.append h₂

/-- The final output address is distinct from every emitted segment address. -/
private theorem transfer_ne_output (phase : Fin 3) : transferStack phase ≠ outputStack := by
  fin_cases phase <;> decide

/-- Transfer the designated segment in the correct order, accounting
for both elementary reversals. -/
private theorem transfer (phase : Fin 3) (v : Option Bool) (f : Stack → List Bool)
    (hrev : f reverseStack = []) :
    At (2 * (f (transferStack phase)).length + 2)
      (flat (some (transferLabel phase false)) v f)
      (afterTransfer phase (f (transferStack phase) ++ f outputStack)
        (Function.update f (transferStack phase) [])) := by
  let src := transferStack phase
  let data := f src
  let out := f outputStack
  have hsr : src ≠ reverseStack := transfer_ne_reverse phase
  have hso : src ≠ outputStack := transfer_ne_output phase
  have h₁ := collect phase data [] v f
  have h₂ := drain phase data.reverse out none (Function.update f src [])
  have hstart : replace f src reverseStack data [] = f := by
    funext k
    by_cases hks : k = src
    · subst k
      simp [data, replace, hsr]
    by_cases hkr : k = reverseStack
    · subst k
      simpa [replace] using hrev.symm
    simp [replace, hks, hkr]
  have hmid : replace f src reverseStack [] data.reverse =
      replace (Function.update f src []) reverseStack outputStack data.reverse out := by
    funext k
    by_cases hko : k = outputStack
    · subst k
      simp [replace, hso.symm, reverse_ne_output.symm, out]
    simp [replace, hko]
  change At (data.length + 1)
    (flat (some (transferLabel phase false)) v (replace f src reverseStack data []))
    (flat (some (transferLabel phase true)) none (replace f src reverseStack [] (data.reverse ++ []))) at h₁
  rw [hstart, List.append_nil, hmid] at h₁
  rw [List.length_reverse, List.reverse_reverse] at h₂
  convert h₁.append h₂ using 1
  dsimp [data, src]
  omega

/-- The emitted segments occupy only the three native output stacks and
the final output stack. -/
private def segments (p i c o : List Bool) : Stack → List Bool :=
  stackLists (PropagationMachineProof.stackLists [] [] [] [] p)
    (PenaltyMachineProof.stackLists [] [] i) (PenaltyMachineProof.stackLists [] [] c)
    (finalStacks [] o)

/-- The clock segment moves first. -/
private theorem after_clock (p i c o : List Bool) :
    afterTransfer 0 (c ++ o) (Function.update (segments p i c o) (transferStack 0) []) =
      flat (some (transferLabel 1 false)) none (segments p i [] (c ++ o)) := by
  change flat (some (transferLabel 1 false)) none
    (replace (Function.update (segments p i c o) (transferStack 0) []) reverseStack outputStack [] (c ++ o)) = _
  unfold flat
  congr 1
  funext k
  rcases k with pr | ((inpt | edge) | fin)
  · cases pr <;> rfl
  · fin_cases inpt <;> rfl
  · fin_cases edge <;> rfl
  · fin_cases fin <;> rfl

/-- The input penalty segment is placed before the clock segment. -/
private theorem after_input (p i c o : List Bool) :
    afterTransfer 1 (i ++ o) (Function.update (segments p i c o) (transferStack 1) []) =
      flat (some (transferLabel 2 false)) none (segments p [] c (i ++ o)) := by
  change flat (some (transferLabel 2 false)) none
    (replace (Function.update (segments p i c o) (transferStack 1) []) reverseStack outputStack [] (i ++ o)) = _
  unfold flat
  congr 1
  funext k
  rcases k with pr | ((inpt | edge) | fin)
  · cases pr <;> rfl
  · fin_cases inpt <;> rfl
  · fin_cases edge <;> rfl
  · fin_cases fin <;> rfl

/-- The propagation segment is placed first and preceded by the initial tag. -/
private theorem after_prop (p o : List Bool) :
    afterTransfer 2 (p ++ o) (Function.update (segments p [] [] o) (transferStack 2) []) =
      haltList machine (false :: (p ++ o)) := by
  change flat none none
    (replace (Function.update (segments p [] [] o) (transferStack 2) []) reverseStack outputStack []
      (false :: (p ++ o))) = _
  unfold flat haltList
  congr 1
  funext k
  rcases k with pr | ((inpt | edge) | fin)
  · cases pr <;> rfl
  · fin_cases inpt <;> rfl
  · fin_cases edge <;> rfl
  · fin_cases fin <;> rfl

/-- The completed generator stages transfer all segments to the final
output with two native steps per bit and two per segment. -/
theorem run_transfers (p i c : List Bool) :
    At ((2 * c.length + 2) + (2 * i.length + 2) + (2 * p.length + 2))
      (cfg (some (transferLabel 0 false)) none
        (PropagationMachineProof.stackLists [] [] [] [] p)
        (PenaltyMachineProof.stackLists [] [] i) (PenaltyMachineProof.stackLists [] [] c)
        (finalStacks [] []))
      (haltList machine (false :: (p ++ i ++ c))) := by
  have h₁ := transfer (0 : Fin 3) none (segments p i c []) rfl
  have h₂ := transfer (1 : Fin 3) none (segments p i [] c) rfl
  have h₃ := transfer (2 : Fin 3) none (segments p [] [] (i ++ c)) rfl
  change At (2 * c.length + 2) _ (afterTransfer 0 (c ++ [])
    (Function.update (segments p i c []) (transferStack 0) [])) at h₁
  change At (2 * i.length + 2) _ (afterTransfer 1 (i ++ c)
    (Function.update (segments p i [] c) (transferStack 1) [])) at h₂
  change At (2 * p.length + 2) _ (afterTransfer 2 (p ++ (i ++ c))
    (Function.update (segments p [] [] (i ++ c)) (transferStack 2) [])) at h₃
  rw [after_clock, List.append_nil] at h₁
  rw [after_input] at h₂
  rw [after_prop, ← List.append_assoc] at h₃
  exact (h₁.append h₂).append h₃

/-- The exact number of transitions on a normalized input,
including the input and output stages. -/
def totalSteps (desc : ℕ × List (ℕ × ℕ)) : ℕ :=
  let e := desc.2.length - 1
  let p := propagationAddressBits desc.2
  let i := penaltyAddressBits false desc.1
  let c := penaltyAddressBits true e
  ((desc.1 + 1) + (e + 1) + PropagationMachineProof.totalSteps desc.2 +
    (desc.1 + 1) ^ 2 + (e + 1) ^ 2) +
      ((2 * c.length + 2) + (2 * i.length + 2) + (2 * p.length + 2))

/-- A single finite machine reads the complete normalized input and
halts with the shared endpoint description after the exact step count. -/
theorem runs (desc : ℕ × List (ℕ × ℕ)) :
    At (totalSteps desc) (initList machine (inputBits desc)) (haltList machine (outputBits desc)) := by
  let prop := PropagationMachineProof.stackLists [] [] [] [] (propagationAddressBits desc.2)
  let input := PenaltyMachineProof.stackLists [] [] (penaltyAddressBits false desc.1)
  let counter n := PenaltyMachineProof.stackLists (rawPenaltyCount n) [] []
  let out := finalStacks [] []
  let e := desc.2.length - 1
  have h₁ := run_header desc
  have h₂ := run_propagation desc.2 (counter desc.1) (counter e) out
  have h₃ := run_input_penalty desc.1 prop (counter e) out
  have h₄ := run_clock_penalty e prop input out
  have h₅ := run_transfers (propagationAddressBits desc.2)
    (penaltyAddressBits false desc.1) (penaltyAddressBits true e)
  exact ((((h₁.append h₂).append h₃).append h₄).append h₅)

end Qatlib.Papers.AdiabEquiv04.MainResults.EndpointMachine
