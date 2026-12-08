/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CoherentTrialReadout
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicReadoutCopyBound
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.Assembly.MeasurementConjugation

@[expose] public section

/-!
# Approximate coherent label writing from the cyclic shift trials

[Kitaev1995], Section 5, Equation (23). The forward and inverse
trial banks use the original shift-power trial matrices. The
central label permutation uses the decoded label of each
unmeasured record and is specified by its basis action.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- The actual cyclic shift is a unitary permutation matrix. -/
theorem cyclic_shift_matrix_unitary (q : ℕ) [NeZero q] :
    permMatrix (Equiv.addRight (1 : ZMod q)) ∈ Matrix.unitaryGroup (ZMod q) ℂ := by
  let p := Equiv.addRight (1 : ZMod q)
  have hp : (permMatrix p)ᴴ = permMatrix p.symm := by
    ext x y
    have he : y = p x ↔ x = p.symm y := by
      constructor
      · intro h
        exact (by simpa only [Equiv.symm_apply_apply] using congrArg p.symm h : p.symm y = x).symm
      · intro h
        exact (by simpa only [Equiv.apply_symm_apply] using congrArg p h : p x = y).symm
    simp [permMatrix, Matrix.conjTranspose_apply, he]
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (permMatrix p)ᴴ*permMatrix p = 1
  rw [hp]
  exact Qatlib.Papers.AbelianStabil95.AbelianStabil.Assembly.permMatrix_symm_mul p

/-- The two indexings of the same record, as a single finite
family of bits or as scale followed by trial. -/
def cyclicTrialRecordEquiv (l s : ℕ) : (TrialPosition l s → Bool) ≃ MultiscalePhaseRecord l s where
  toFun f := fun j k => f (j,k)
  invFun f := fun t => f t.1 t.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- A single unitary-matrix expression for the coherent trial
bank, controlled label permutation and inverse bank. -/
def cyclicCoherentReadoutMatrix (q n s : ℕ) [NeZero q] :
    Matrix (TrialBankIndex (ZMod q) ((2*n-2)+1) s × ZMod q)
      (TrialBankIndex (ZMod q) ((2*n-2)+1) s × ZMod q) ℂ :=
  coherentTrialReadoutMatrix (permMatrix (Equiv.addRight (1 : ZMod q))) Finset.univ.toList
    (fun x => cyclicLabelWithDefault q n s (cyclicTrialRecordEquiv ((2*n-2)+1) s x.2))

/-- The forward coherent Eq. (23) action has squared error at most
twice the source readout failure on each Fourier eigenvector
and clean label and trial ancillas. -/
theorem cyclic_coherent_readout_basis_error {q : ℕ} [NeZero q]
    (n : ℕ) (hn : 0 < n) (hq : q ≤ 2^n) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) (a : ZMod q) :
    let l := (2*n-2)+1
    let s := multiscalePhaseSamples l ε
    let ψ := fun b => characterQFT (ZMod q) (AddChar.zmodAddEquiv (n := q)).toEquiv b a
    let initial := trialBankProductState (l := l) (s := s) ψ (fun _ => Ket false)
    ∑ x, ‖ApplyGate (cyclicCoherentReadoutMatrix q n s) (TensorState initial (Ket (0 : ZMod q))) x -
      TensorState initial (Ket a) x‖^2 ≤ 2*ε := by
  let l := (2*n-2)+1
  let s := multiscalePhaseSamples l ε
  let ψ := fun b => characterQFT (ZMod q) (AddChar.zmodAddEquiv (n := q)).toEquiv b a
  let U := permMatrix (Equiv.addRight (1 : ZMod q))
  let ts := (Finset.univ : Finset (TrialPosition l s)).toList
  let initial := trialBankProductState (l := l) (s := s) ψ (fun _ => Ket false)
  let v := coherentTrialBankRun U ts initial
  let e := cyclicTrialRecordEquiv l s
  let f : TrialBankIndex (ZMod q) l s → ZMod q := fun x => cyclicLabelWithDefault q n s (e x.2)
  let b : ZMod q × MultiscalePhaseRecord l s → ZMod q := fun x => cyclicLabelWithDefault q n s x.2
  let vv := cyclicCoherentTrialRecord U l s ψ
  change ∑ x, ‖ApplyGate (coherentTrialReadoutMatrix U ts f) (TensorState initial (Ket (0 : ZMod q))) x -
    TensorState initial (Ket a) x‖^2 ≤ 2*ε
  rw [coherent_trial_readout_error_sq U (cyclic_shift_matrix_unitary q) ts f initial a]
  have heig : U *ᵥ ψ = eigenPhase (cyclicCanonicalPhase a : ℝ) • ψ :=
    cyclic_canonical_phase_eigenstate a
  have hzero (x : TrialBankIndex (ZMod q) l s) (hx : x.1.1 ≠ 0) : v x = 0 := by
    change coherentTrialBankRun U ts initial x = 0
    rw [coherent_trial_bank_run_spec U ψ _ heig ts (Finset.nodup_toList _) _ (fun _ _ => rfl)]
    simp [trialBankProductState, hx]
  have hbase (i : ZMod q) (ω : MultiscalePhaseRecord l s) : v ((0,i), e.symm ω) = vv (i,ω) :=
    coherent_trial_bank_at_zero U ψ _ heig i ω
  have hsum :
      ∑ z ∈ Finset.univ.filter (fun z => f z ≠ a), ‖v z‖^2 =
        ∑ z ∈ Finset.univ.filter (fun z => b z ≠ a), ‖vv z‖^2 := by
    simp only [Finset.sum_filter]
    rw [Fintype.sum_prod_type]
    rw [show (∑ p : Fin (bisectRange l+1) × ZMod q, ∑ ω : TrialPosition l s → Bool,
        if f (p,ω) ≠ a then ‖v (p,ω)‖^2 else 0) =
        ∑ i : Fin (bisectRange l+1), ∑ j : ZMod q, ∑ ω : TrialPosition l s → Bool,
          if f ((i,j),ω) ≠ a then ‖v ((i,j),ω)‖^2 else 0 from Fintype.sum_prod_type _]
    rw [Finset.sum_eq_single (0 : Fin (bisectRange l+1))]
    · rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Fintype.sum_equiv e
      intro ω
      have hpoint : v ((0,i),ω) = vv (i,e ω) := by simpa using hbase i (e ω)
      rw [hpoint]
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro ω _
      simp [hzero ((j,i),ω) hj]
    · simp
  rw [hsum]
  have hb := cyclic_source_record_copy_error n hn hq a ε hε hε₁
  change ∑ x, ‖(permMatrix (recordLabelPermutation b) *ᵥ TensorState vv (Ket (0 : ZMod q))) x -
    (TensorState vv (Ket a)) x‖^2 ≤ 2*ε at hb
  rwa [record_label_copy_error_sq] at hb

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
