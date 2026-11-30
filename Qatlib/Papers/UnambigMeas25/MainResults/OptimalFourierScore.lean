/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnambigMeas25.MainResults.FourierDiag
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Topology.Order.Compact

/-!
# Attainment of the optimal Fourier score

[UnambigMeas25], Proposition 7 and Theorem 1
([arXiv:2510.07298v2](https://arxiv.org/abs/2510.07298v2)).
The paper sums over full-row-rank parity matrices.
We use the public outcome type, setting the effects of rank-deficient outcomes
to zero. Compactness comes from positivity, completeness and the spectral norm
bound on each effect. The argument permits unnormalized symmetric families
and does not require full Fourier support.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.UnambigMeas25.MainResults

open Qatlib.Papers.UnambigMeas25.MainResults
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- A fine-grained unambiguous POVM supported on full-row-rank parity outcomes. -/
def FullRankFGUM {n : ℕ} (F : Idx n → Matrix (F2Vec n) (F2Vec n) ℂ)
    (ψ : F2Vec n → F2Vec n → ℂ) : Prop :=
  IsFGUM F ψ ∧ ∀ idx, ¬ idx.IsFullRank → F idx = 0

/-- The Fourier-diagonal objective of Theorem 1. For admissible measurements,
rank-deficient outcomes contribute zero. -/
noncomputable def fourierScore {n : ℕ} (C : Fin (n + 1) → ℝ)
    (F : Idx n → Matrix (F2Vec n) (F2Vec n) ℂ) (ψ : F2Vec n → F2Vec n → ℂ) : ℝ :=
  ∑ idx : Idx n, C idx.k * ∑ i : F2Vec n,
    Complex.normSq (fourierCoeff (ψ 0) i) * (hatM (F idx) i i).re

/-- The paper's quadratic-form definition agrees with the matrix positive cone. -/
private theorem isPSD_iff_posSemidef {n : ℕ} {A : Matrix (F2Vec n) (F2Vec n) ℂ} :
    IsPSD A ↔ A.PosSemidef := by
  rw [IsPSD, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hA, hq⟩
    have hHerm : A.IsHermitian := hA.symm
    refine ⟨hHerm, fun x => Complex.nonneg_iff.mpr ⟨hq x, ?_⟩⟩
    have heq := congrArg Complex.im (hHerm.star_dotProduct_mulVec_comm x x)
    change -(star x ⬝ᵥ (A *ᵥ x)).im = (star x ⬝ᵥ (A *ᵥ x)).im at heq
    linarith
  · rintro ⟨hA, hq⟩
    exact ⟨hA.eq.symm, fun x => (Complex.nonneg_iff.mp (hq x)).1⟩

/-- The only effect of the zero-parity measurement is the identity. -/
private noncomputable def noParityMeasurement (n : ℕ) :
    Idx n → Matrix (F2Vec n) (F2Vec n) ℂ := by
  classical
  exact fun idx => if idx = ⟨0, 0, 0⟩ then 1 else 0

/-- Reporting no parity is always a valid full-rank fine-grained measurement. -/
private theorem noParityMeasurement_valid {n : ℕ}
    (ψ : F2Vec n → F2Vec n → ℂ) : FullRankFGUM (noParityMeasurement n) ψ := by
  classical
  let base : Idx n := ⟨0, 0, 0⟩
  change FullRankFGUM (fun idx => if idx = base then 1 else 0) ψ
  refine ⟨⟨⟨fun idx => ?_, fun x y => ?_⟩, fun idx x hx => ?_⟩, fun idx hr => ?_⟩
  · change IsPSD (if idx = base then 1 else 0)
    split_ifs <;> rw [isPSD_iff_posSemidef]
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  · have hsum : (∑ idx : Idx n, if idx = base then (1 : Matrix (F2Vec n) (F2Vec n) ℂ)
        else 0) = 1 := by simp
    rw [← Matrix.sum_apply, hsum, Matrix.one_apply]
  · have h : idx ≠ base := fun he => hx (he ▸ fun r => Fin.elim0 r)
    simp [h, innerVec]
  · have h : idx ≠ base := fun he => hr (he ▸ fun _ => ⟨0, fun r => Fin.elim0 r⟩)
    simp [h]

/-- A fixed POVM effect has spectral operator norm at most one. -/
theorem effect_opNorm_le_one {n : ℕ} {F : Idx n → Matrix (F2Vec n) (F2Vec n) ℂ}
    (hF : IsPOVMOverIdx F) (idx : Idx n) : ‖F idx‖ ≤ 1 := by
  classical
  have hp (i : Idx n) : 0 ≤ F i := (isPSD_iff_posSemidef.mp (hF.1 i)).nonneg
  have hsum : ∑ i, F i = 1 := Matrix.ext fun x y => by
    rw [Matrix.sum_apply, hF.2, Matrix.one_apply]
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (hp idx)).2
    (hsum ▸ Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ idx))

/-- The full-rank admissible measurements are a closed subset of a finite
product of spectral unit balls. -/
theorem isCompact_fullRankFGUM {n : ℕ} (ψ : F2Vec n → F2Vec n → ℂ) :
    IsCompact {F | FullRankFGUM F ψ} := by
  classical
  have hclosed : IsClosed {F | FullRankFGUM F ψ} := by
    simp only [FullRankFGUM, IsFGUM, IsPOVMOverIdx, IsUnambiguous,
      isPSD_iff_posSemidef, Set.ofPred_and, Set.ofPred_forall]
    have hpsd (idx : Idx n) :
        IsClosed {F : Idx n → Matrix (F2Vec n) (F2Vec n) ℂ | (F idx).PosSemidef} := by
      change IsClosed ((fun F : Idx n → Matrix (F2Vec n) (F2Vec n) ℂ => F idx) ⁻¹'
        {A : Matrix (F2Vec n) (F2Vec n) ℂ | A.PosSemidef})
      exact Matrix.posSemidef_is_closed.preimage (_root_.continuous_apply idx)
    refine (((isClosed_iInter hpsd).inter ?_).inter ?_).inter ?_
    · exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq (by fun_prop)
        continuous_const
    · refine isClosed_iInter fun idx => isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_eq ?_ continuous_const
      unfold innerVec Matrix.mulVec dotProduct
      fun_prop
    · exact isClosed_iInter fun idx => isClosed_iInter fun _ =>
        isClosed_eq (_root_.continuous_apply idx) continuous_const
  refine (isCompact_univ_pi (fun _ : Idx n => isCompact_closedBall
    (0 : Matrix (F2Vec n) (F2Vec n) ℂ) 1)).of_isClosed_subset hclosed ?_
  intro F hF idx _
  simpa [Metric.mem_closedBall, dist_zero_right] using effect_opNorm_le_one hF.1.1 idx

/-- For symmetric input states, an optimal full-rank POVM is attained by a
symmetrized measurement and its score can be evaluated at the zero input
(Proposition 7). -/
theorem exists_symmetrized_maximizer {n : ℕ} (C : Fin (n + 1) → ℝ)
    {ψ : F2Vec n → F2Vec n → ℂ} (hsym : IsSymmetricSet ψ) :
    ∃ F, FullRankFGUM F ψ ∧ IsSymmetrized F ∧
      rhoOf C F ψ = rho2Of C F ψ ∧
      ∀ G, FullRankFGUM G ψ → rhoOf C G ψ ≤ rho2Of C F ψ := by
  have hcont : Continuous (fun F => rhoOf C F ψ) := by
    unfold rhoOf innerVec Matrix.mulVec dotProduct
    fun_prop
  obtain ⟨F, hF, hmax⟩ := (isCompact_fullRankFGUM ψ).exists_isMaxOn
    ⟨noParityMeasurement n, noParityMeasurement_valid ψ⟩ hcont.continuousOn
  obtain ⟨hGamma, hcov, _⟩ := prop7_symmetrized_witness (C := C) hF.1 hsym
  refine ⟨symmetrize F, ⟨hGamma, ?_⟩, hcov, lemma1_rho_eq_rho2 hsym hcov, ?_⟩
  · intro idx hr
    have hz (a : F2Vec n) : F (idx.translate a) = 0 :=
      hF.2 _ hr
    simp [symmetrize, hz]
  · intro G hG
    rw [rho2_symmetrize hsym]
    exact hmax hG

/-- The Fourier score equals the original score on every admissible
symmetrized measurement, including the zero effects used for padding. -/
private theorem rhoOf_eq_fourierScore {n : ℕ} (C : Fin (n + 1) → ℝ)
    {ψ : F2Vec n → F2Vec n → ℂ} (hsym : IsSymmetricSet ψ)
    {F : Idx n → Matrix (F2Vec n) (F2Vec n) ℂ} (hF : FullRankFGUM F ψ)
    (hcov : IsSymmetrized F) : rhoOf C F ψ = fourierScore C F ψ := by
  classical
  rw [thm1_witness hsym hcov, fourierScore]
  refine Finset.sum_congr rfl fun idx _ => ?_
  by_cases hr : idx.IsFullRank
  · simp_rw [prop8_diag hcov hr, ← Complex.ofReal_natCast, re_mul_real]
    rw [show (∑ i : F2Vec n, Complex.normSq (fourierCoeff (ψ 0) i) *
          (↑(2 ^ (idx.k : ℕ) : ℕ) * (hatM (F idx) i i).re)) =
        (↑(2 ^ (idx.k : ℕ) : ℕ) : ℝ) * ∑ i : F2Vec n,
          Complex.normSq (fourierCoeff (ψ 0) i) * (hatM (F idx) i i).re by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring]
    rw [← mul_assoc, mul_assoc (C idx.k),
      inv_mul_cancel₀ (by positivity : (↑(2 ^ (idx.k : ℕ) : ℕ) : ℝ) ≠ 0), mul_one]
  · have hzero (y : Fin idx.k → ZMod 2) : F ⟨idx.k, idx.H, y⟩ = 0 :=
      hF.2 _ hr
    simp [hF.2 idx hr, sumCoset, hzero, hatM]

/-- Theorem 1 as an attained optimum. A symmetrized full-rank measurement
attains its Fourier score in the original problem and bounds all admissible
original scores from above. -/
theorem exists_fourier_score_maximizer {n : ℕ} (C : Fin (n + 1) → ℝ)
    {ψ : F2Vec n → F2Vec n → ℂ} (hsym : IsSymmetricSet ψ) :
    ∃ F, FullRankFGUM F ψ ∧ IsSymmetrized F ∧
      rhoOf C F ψ = fourierScore C F ψ ∧
      (∀ G, FullRankFGUM G ψ → rhoOf C G ψ ≤ fourierScore C F ψ) ∧
      ∀ G, FullRankFGUM G ψ → IsSymmetrized G → fourierScore C G ψ ≤ fourierScore C F ψ := by
  obtain ⟨F, hF, hcov, heq, hmax⟩ := exists_symmetrized_maximizer C hsym
  have hFourier := rhoOf_eq_fourierScore C hsym hF hcov
  refine ⟨F, hF, hcov, hFourier, fun G hG => ?_, fun G hG hGcov => ?_⟩
  · rw [← hFourier, heq]
    exact hmax G hG
  · rw [← rhoOf_eq_fourierScore C hsym hG hGcov, ← hFourier, heq]
    exact hmax G hG

end Qatlib.Papers.UnambigMeas25.MainResults
