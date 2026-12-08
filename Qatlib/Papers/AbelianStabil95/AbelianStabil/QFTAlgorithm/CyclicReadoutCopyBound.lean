/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicSourceLabel
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicShiftWord
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicTrialAmplitudes
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicLabelCopyError

@[expose] public section

/-!
# The coherent label-copy error from the actual cyclic trial words

[Kitaev1995], Sections 3.2 and 5. The recorded amplitudes and
the existing physical rational readout together give a label
on each branch. Coherent copying affects the label only, and
the copy error before reversal is bounded by the wrong-label
mass of these same trials.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- A failed rational readout writes the default label zero, which
makes the record-controlled reversible operation total. -/
def cyclicLabelWithDefault (q n s : ℕ) (ω : MultiscalePhaseRecord ((2*n-2)+1) s) : ZMod q :=
  (cyclicLabelFromRecord q n s ω).getD 0

/-- For the actual Fourier input and source trial schedule,
coherently copying the decoded label into the clean output
incurs squared error at most twice the source phase error. -/
theorem cyclic_source_record_copy_error {q : ℕ} [NeZero q]
    (n : ℕ) (hn : 0 < n) (hq : q ≤ 2^n) (a : ZMod q)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) :
    let l := (2*n-2)+1
    let s := multiscalePhaseSamples l ε
    let ψ := fun b => characterQFT (ZMod q) (AddChar.zmodAddEquiv (n := q)).toEquiv b a
    let U := permMatrix (Equiv.addRight (1 : ZMod q))
    let v := cyclicCoherentTrialRecord U l s ψ
    let f := fun iw : ZMod q × MultiscalePhaseRecord l s => cyclicLabelWithDefault q n s iw.2
    ∑ x, ‖(permMatrix (recordLabelPermutation f) *ᵥ TensorState v (Ket (0 : ZMod q))) x -
      (TensorState v (Ket a)) x‖^2 ≤ 2*ε := by
  let l := (2*n-2)+1
  let s := multiscalePhaseSamples l ε
  let r := 2^(2*n)
  let h := permutation_phase_source_power_range n hn
  let ψ := fun b => characterQFT (ZMod q) (AddChar.zmodAddEquiv (n := q)).toEquiv b a
  let U := permMatrix (Equiv.addRight (1 : ZMod q))
  let v := cyclicCoherentTrialRecord U l s ψ
  let R := MultiscalePhaseRecord l s
  let f : ZMod q × R → ZMod q := fun iw => cyclicLabelWithDefault q n s iw.2
  let mass := fullMultiscalePowerRecordMass U ψ l r s h
  change ∑ x, ‖(permMatrix (recordLabelPermutation f) *ᵥ TensorState v (Ket (0 : ZMod q))) x -
    (TensorState v (Ket a)) x‖^2 ≤ 2*ε
  rw [record_label_copy_error_sq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  have hmass (ω : R) : (∑ i : ZMod q, ‖v (i,ω)‖^2) = mass ω :=
    cyclic_coherent_trial_record_mass U l r s h ψ (cyclicCanonicalPhase a : ℝ)
      (cyclic_character_column_normalized a) (cyclic_canonical_phase_eigenstate a) ω
  calc
    _ = ∑ ω ∈ Finset.univ.filter (fun ω : R => cyclicLabelWithDefault q n s ω ≠ a), mass ω := by
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ω _
      change (∑ i : ZMod q, if cyclicLabelWithDefault q n s ω ≠ a then ‖v (i,ω)‖^2 else 0) = _
      split_ifs with hfail
      · exact hmass ω
      · simp
    _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : R => cyclicLabelFromRecord q n s ω ≠ some a), mass ω := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro ω hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        intro he
        exact hw (by simp [cyclicLabelWithDefault, he])
      · intro ω _ _
        rw [← hmass ω]
        exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    _ ≤ ε := cyclic_label_from_source_readout n hn (cyclicResidueRegister hq) a ε hε hε₁

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
