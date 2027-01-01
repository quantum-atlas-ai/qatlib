/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags

@[expose] public section

/-!
# Reverse-order erasure of the AND ladder

Each recorded bit corresponds to the work wire with that index. Erasure
proceeds from the last computed flag back towards the first. The matrix
at each step performs the specified measurement, reset and correction.
The count inspects the CNOTs in the actual conditional gate lists.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.MeasuredLadder

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Papers.RiemannQITE25.MainResults.Conjunction
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags

/-- The pair of controls used to write the selected flag. -/
def controls (n : ℕ) (i : Fin (n - 1)) :
    Fin (n + (n - 1)) × Fin (n + (n - 1)) :=
  if h : i.val = 0 then
    (reflectionDataWire n ⟨0, by omega⟩, reflectionDataWire n ⟨1, by omega⟩)
  else
    (reflectionDataWire n ⟨i.val + 1, by omega⟩, reflectionWorkWire n ⟨i.val - 1, by omega⟩)

/-- Each rung has two different controls, both distinct from the target. -/
theorem controls_distinct (n : ℕ) (i : Fin (n - 1)) :
    (controls n i).1 ≠ (controls n i).2 ∧
    (controls n i).1 ≠ reflectionWorkWire n i ∧
    (controls n i).2 ≠ reflectionWorkWire n i := by
  unfold controls
  split <;> refine ⟨?_, ?_, ?_⟩ <;> intro he <;>
    have hv := congrArg Fin.val he <;>
    simp only [reflectionDataWire, reflectionWorkWire, Fin.val_castAdd, Fin.val_natAdd] at hv <;>
    omega

/-- All conditional corrections in the ladder use two distinct controls. -/
theorem rung_feedback_legal (n : ℕ) (i : Fin (n - 1)) (b : Bool) :
    reflectionLegal (feedback (controls n i).1 (controls n i).2 b) :=
  feedback_legal _ _ (controls_distinct n i).1 b

/-- The listed controls and target recover exactly the gates of the original rung. -/
theorem andRung_eq (n : ℕ) (i : Fin (n - 1)) :
    andRung n i =
      Qatlib.Concepts.CircuitImpl.MultiControl.sourceRelativeToffoliSteps
        (controls n i).1 (controls n i).2 (reflectionWorkWire n i) := by
  unfold controls andRung
  split <;> rfl

/-- Undoing one AND computation erases exactly that flag. All the earlier
flags are left in place for the subsequent measurements. -/
theorem erase_flag (n : ℕ) (i : Fin (n - 1)) (b : Bool) (x : Reg n) :
    ApplyGate (recover (controls n i).1 (controls n i).2 (reflectionWorkWire n i) b)
      (Ket (localAndPrefixBasis n x (i.val + 1))) =
        (Real.sqrt 2 : ℂ)⁻¹ • Ket (localAndPrefixBasis n x i.val) := by
  have hi := ladder_action n (i.val + 1) i.isLt x
  rw [ladder, dite_eq_left i.isLt, reflectionCompile_append, run_append,
    ladder_action n i.val i.isLt.le] at hi
  rw [← hi, andRung_eq n i]
  exact recover_clean _ _ _ (controls_distinct n i).1 (controls_distinct n i).2.1
    (controls_distinct n i).2.2 b _
    (by simp [localAndPrefixBasis])

/-- Unnormalized branch operator for erasing the first `m` flags, in
decreasing index order. The rightmost matrix is applied first. -/
def decoder (n : ℕ) (bits : Reg (n - 1)) : ℕ →
    Matrix (Reg (n + (n - 1))) (Reg (n + (n - 1))) ℂ
  | 0 => 1
  | m + 1 => decoder n bits m * if h : m < n - 1 then
      let i : Fin (n - 1) := ⟨m,h⟩
      recover (controls n i).1 (controls n i).2 (reflectionWorkWire n i) (bits i)
    else 1

/-- The decoder reverses a computed prefix up to the common amplitude for
the observed string. This holds without a promise on any data bit. -/
theorem decoder_action (n : ℕ) (bits : Reg (n - 1)) (m : ℕ) (hm : m ≤ n - 1)
    (x : Reg n) :
    ApplyGate (decoder n bits m) (Ket (localAndPrefixBasis n x m)) =
      (Real.sqrt 2 : ℂ)⁻¹ ^ m • Ket ((reflectionSplit n).symm (x, fun _ => false)) := by
  induction m with
  | zero => simp [decoder, localAndPrefixBasis]
  | succ m ih =>
    have h : m < n - 1 := hm
    rw [decoder, dite_eq_left h, applyGate_mul]
    dsimp only
    rw [erase_flag n ⟨m,h⟩, reflectionApplyGate_smul, ih h.le, smul_smul, pow_succ']

/-- Sum the CNOTs in the selected feedback lists over the erased prefix. -/
def correctionCost (n : ℕ) (bits : Reg (n - 1)) : ℕ → ℕ
  | 0 => 0
  | m + 1 => correctionCost n bits m + if h : m < n - 1 then
      let i : Fin (n - 1) := ⟨m,h⟩
      cnots (feedback (controls n i).1 (controls n i).2 (bits i))
    else 0

/-- Complementary strings fire exactly one CNOT between them for each flag. -/
theorem complementary_cost (n : ℕ) (bits : Reg (n - 1)) (m : ℕ) (hm : m ≤ n - 1) :
    correctionCost n bits m + correctionCost n (fun i => !(bits i)) m = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : m < n - 1 := hm
    have := ih h.le
    simp only [correctionCost, h, ↓reduceDIte, feedback_cost]
    cases bits ⟨m,h⟩ <;> simp <;> omega

end Qatlib.Papers.RiemannQITE25.MainResults.MeasuredLadder
