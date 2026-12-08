/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicPreparation
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.Assembly.MeasurementConjugation

@[expose] public section

/-!
# Cyclic Fourier preparation followed by coherent label erasure

[Kitaev1995], Section 5, Equation (25). Reverse the abstract
coherent label operator on the initialized part of the actual
prepared state. The label operator here is the source model
matrix. Its physical approximation is a separate obligation.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- Coherently adding the first group register into the second is invertible. -/
private def cyclicAddPermutation (E : Type) [AddCommGroup E] : Equiv.Perm (E × E) where
  toFun x := (x.1, x.2+x.1)
  invFun x := (x.1, x.2-x.1)
  left_inv x := by simp
  right_inv x := by simp

/-- The source copying matrix is unitary for every finite abelian group. -/
theorem cyclic_copy_matrix_unitary {E : Type} [AddCommGroup E] [Fintype E] [DecidableEq E] :
    copyMat (E := E) ∈ Matrix.unitaryGroup (E × E) ℂ := by
  let p := cyclicAddPermutation E
  change permMatrix p ∈ Matrix.unitaryGroup (E × E) ℂ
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
  rw [Matrix.star_eq_conjTranspose, hp]
  exact Qatlib.Papers.AbelianStabil95.AbelianStabil.Assembly.permMatrix_symm_mul p

/-- The actual abstract source matrix for coherent label copying is unitary. -/
theorem cyclic_qread_matrix_unitary {E : Type} [AddCommGroup E] [Fintype E] [DecidableEq E]
    (labels : E ≃ AddChar E ℂ) :
    QqMat labels ∈ Matrix.unitaryGroup (E × E) ℂ := by
  have hF := characterQFT_unitary E labels
  have hF' : (characterQFT E labels)ᴴ ∈ Matrix.unitaryGroup E ℂ := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem hF
  unfold QqMat
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (tensorGate_unitary hF (Submonoid.one_mem _)) cyclic_copy_matrix_unitary)
    (tensorGate_unitary hF' (Submonoid.one_mem _))

/-- Restrict a binary state to the two valid cyclic registers. -/
def cyclicRestrictPair {q n : ℕ} [NeZero q] (h : q ≤ 2^n)
    (v : QState (PrefixIndex n × PrefixIndex n)) : QState (ZMod q × ZMod q) :=
  fun ab => v (cyclicAddress h ab.1, cyclicAddress h ab.2)

/-- The restriction of a zero-padded cyclic state recovers every exact amplitude. -/
theorem cyclic_restrict_extend {q n : ℕ} [NeZero q] (h : q ≤ 2^n)
    (v : QState (ZMod q × ZMod q)) :
    cyclicRestrictPair h (cyclicExtendPair q n v) = v := by
  funext ab
  change (if ab.1.val < q ∧ ab.2.val < q then v (ab.1.val,ab.2.val) else 0) = _
  simp [ab.1.val_lt, ab.2.val_lt]

/-- With the input label in the second register, the prepared state
followed by coherent inverse copying clears that label and retains
the complete Fourier state. This is the initialized-input action
of Equation (25) after its first two copying instructions. -/
theorem cyclic_fourier_after_pair_preparation {q n : ℕ} [NeZero q] (h : q ≤ 2^n) (a : ZMod q) :
    let labels := (AddChar.zmodAddEquiv (n := q)).toEquiv
    let prep := cyclicRestrictPair h
      (cyclicPrepareRun q n (TensorState (Ket (cyclicAddress h a)) (Ket (0 : PrefixIndex n))))
    (QqMat labels)ᴴ *ᵥ (fun p => prep (p.2,p.1)) =
      TensorState (characterQFT (ZMod q) labels *ᵥ Ket a) (Ket (0 : ZMod q)) := by
  let labels := (AddChar.zmodAddEquiv (n := q)).toEquiv
  have hQ : (QqMat labels)ᴴ * QqMat labels = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (cyclic_qread_matrix_unitary labels)
  dsimp only
  rw [cyclic_prepare_matches_tqMat h a, cyclic_restrict_extend h, tqMat_mulVec_ket,
    characterQFT_mulVec_ket]
  change (QqMat labels)ᴴ *ᵥ
    (fun p => Ket a p.2 *
      Qatlib.Concepts.HspRecovery.AbelianSampling.orbitFourierVec (ZMod q) (labels a) p.1) =
    TensorState (Qatlib.Concepts.HspRecovery.AbelianSampling.orbitFourierVec (ZMod q) (labels a))
      (Ket (0 : ZMod q))
  have hswap : (fun p : ZMod q × ZMod q => Ket a p.2 *
      Qatlib.Concepts.HspRecovery.AbelianSampling.orbitFourierVec (ZMod q) (labels a) p.1) =
      TensorState (Qatlib.Concepts.HspRecovery.AbelianSampling.orbitFourierVec (ZMod q) (labels a))
        (Ket a) := by
    funext p
    exact mul_comm _ _
  rw [hswap, ← QqMat_mulVec labels a, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
