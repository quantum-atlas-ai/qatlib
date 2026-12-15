/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.CircleMaskNorm
public import Qatlib.Papers.AdversarySrch07.AdversarySdp.CircleRepresentation
public import Qatlib.Papers.AdversarySrch07.AdversarySdp.DualBounds
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.OptimizedAdv.RealRayleighWitness
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.OptimizedAdv.TranslationAverage
public import Qatlib.Foundations.Operator.Matrices.MatrixAlgebra.ComplexToReal.RealSpectralNorm

@[expose] public section

/-!
# Reduction of circular adversary witnesses to Toeplitz weights

[ChildsLee2008], §4, pp. 4–5, reduces the adversary optimizations to (P)
and (P±). Translations of the circle already act transitively. Weighting each
translate by the coordinates of a unit vector realizes its Rayleigh quotient
as the common row sum and preserves the constraints at every oracle address.
Conversely a feasible Toeplitz weight vector gives a genuine circular witness.
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
open Qatlib.Papers.AdversarySrch07.MainResults
open Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound
open Qatlib.Concepts.GramQueryCore.LowerBoundTools
open Qatlib.Foundations.MatrixAlgebra.ComplexToReal
open Qatlib.Concepts.AdversaryBounds.OptimizedAdv.RealRayleighWitness
open Qatlib.Concepts.AdversaryBounds.OptimizedAdv.TranslationAverage

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

private def realDelta (n : ℕ) (j : Fin (2*n)) : Matrix (Fin (2*n)) (Fin (2*n)) ℝ :=
  fun x y => if ospInput n x j = ospInput n y j then 0 else 1

private theorem realDelta_hermitian (n : ℕ) (j : Fin (2*n)) : (realDelta n j).IsHermitian := by
  apply IsHermitian.ext
  intro i k
  simp [realDelta, eq_comm]

private theorem map_hadamard_mask (n : ℕ) (M : Matrix (Fin (2*n)) (Fin (2*n)) ℝ)
    (j : Fin (2*n)) :
    (M ⊙ realDelta n j).map Complex.ofRealHom = M.map Complex.ofRealHom ⊙ ospDelta n j := by
  ext x y
  simp only [Matrix.map_apply, Matrix.hadamard_apply, realDelta, ospDelta, sourceAlphabetDelta]
  split <;> simp

private theorem real_mask_covariant {n : ℕ} [NeZero (2*n)] (hn : 0 < n)
    (j g x y : Fin (2*n)) :
    realDelta n j x y = realDelta n (j-g) (x+g) (y+g) := by
  have act (k t : Fin (2*n)) : ospInput n t k = ospInput n (t+k) (circleOrigin hn) :=
    osp_input_shift n hn k t
  have leftEq : x+g+(j-g) = x+j := by abel
  have rightEq : y+g+(j-g) = y+j := by abel
  simp only [realDelta, act j x, act j y, act (j-g) (x+g), act (j-g) (y+g), leftEq, rightEq]

private theorem real_presentation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : Matrix ι ι ℂ) (hh : Γ.IsHermitian) (hr : ∀ x y, (Γ x y).im = 0) :
    (Γ.map Complex.re).IsHermitian ∧ (Γ.map Complex.re).map Complex.ofRealHom = Γ ∧
      ‖Γ.map Complex.re‖ = ‖Γ‖ := by
  have sym : (Γ.map Complex.re).IsHermitian := hh.map Complex.re (by intro z; simp)
  have coe_eq : (Γ.map Complex.re).map Complex.ofRealHom = Γ := by
    ext i j
    apply Complex.ext
    · rfl
    · exact (hr i j).symm
  refine ⟨sym, coe_eq, ?_⟩
  rw [← norm_complexify_symmetric sym, coe_eq]

private theorem mask_bound_real {n : ℕ} {G : Matrix (Fin (2*n)) (Fin (2*n)) ℝ}
    (hG : G.IsHermitian) (h : ∀ j, ‖G.map Complex.ofRealHom ⊙ ospDelta n j‖ ≤ 1)
    (j : Fin (2*n)) : ‖G ⊙ realDelta n j‖ ≤ 1 := by
  rw [← norm_complexify_symmetric (hG.hadamard (realDelta_hermitian n j)), map_hadamard_mask]
  exact h j

/-- A real source matrix and a unit Rayleigh test vector yield weights with exactly
that quadratic objective and the original Toeplitz norm budget. Nonnegative data
give nonnegative weights as needed for (P). -/
theorem weights_of_real_source {n : ℕ} (hn : 0 < n)
    (G : Matrix (Fin (2*n)) (Fin (2*n)) ℝ) (hG : G.IsHermitian)
    (hd : ∀ x, G x x = 0) (hmask : ∀ j, ‖G.map Complex.ofRealHom ⊙ ospDelta n j‖ ≤ 1)
    (v : Fin (2*n) → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
    ∃ γ : ℕ → ℝ, ‖toeplitz n γ‖ ≤ 1 ∧ objective n γ = (∑ i, v i * (G *ᵥ v) i) ∧
      ((∀ i, 0 ≤ v i) → (∀ x y, 0 ≤ G x y) → ∀ k, 0 ≤ γ k) := by
  let : NeZero (2*n) := ⟨by omega⟩
  let K := translationAverage v G
  have hK : K.IsHermitian := translation_average_isHermitian v hG
  have diag (x : Fin (2*n)) : K x x = 0 :=
    translation_average_apply_eq_zero v G x x (fun g => hd _)
  have shifts (j x y : Fin (2*n)) : K (circleShift j x) (circleShift j y) = K x y :=
    translation_average_apply_add v G x y j
  obtain ⟨γ, hγ, _, _, hpos⟩ := exists_cyclic_weights n hn K hK.isSymm shifts diag
  have budget (j : Fin (2*n)) : ‖K.map Complex.ofRealHom ⊙ ospDelta n j‖ ≤ 1 := by
    rw [← map_hadamard_mask, norm_complexify_symmetric (hK.hadamard (realDelta_hermitian n j))]
    exact translation_average_hadamard_norm_le_one v G (realDelta n) hv (real_mask_covariant hn)
      (mask_bound_real hG hmask) j
  refine ⟨γ, ?_, ?_, fun hv' hG' => hpos (translation_average_nonneg v G hv' hG')⟩
  · rw [← cyclic_weights_mask_norm n hn γ (circleOrigin hn), ← hγ]
    exact budget _
  · rw [← cyclic_weights_row_sum n hn γ (circleOrigin hn), ← hγ]
    exact translation_average_row_sum_eq_quadratic v G (circleOrigin hn)

/-- Every real-entry nonnegative complex adversary witness with the source bit masks
gives a feasible nonnegative Toeplitz weight vector of at least its operator norm. -/
theorem nonnegative_source_to_primal {n : ℕ} (hn : 0 < n)
    (Γ : Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (hh : Γ.IsHermitian)
    (hr : ∀ x y, (Γ x y).im = 0) (hd : ∀ x, Γ x x = 0)
    (hp : ∀ x y, 0 ≤ (Γ x y).re) (hf : ∀ j, ‖Γ ⊙ ospDelta n j‖ ≤ 1) :
    ∃ γ : ℕ → ℝ, PrimalFeasible n γ ∧ ‖Γ‖ ≤ objective n γ := by
  let : NeZero (2*n) := ⟨by omega⟩
  obtain ⟨hG, liftG, normG⟩ := real_presentation Γ hh hr
  obtain ⟨v, hvpos, hv, hval⟩ := exists_nonneg_rayleigh_witness _ hG hp
  obtain ⟨γ, hnorm, heq, hpos⟩ := weights_of_real_source hn _ hG
    (fun x => by simp [hd x]) (by simpa only [liftG] using hf) v hv
  exact ⟨γ, ⟨fun i _ _ => hpos hvpos hp i, hnorm⟩, normG ▸ heq ▸ hval⟩

/-- Signed averaging may first negate the entire matrix. Its absolute query norm
constraints then stay fixed, and the resulting signed Toeplitz objective equals
the norm of the original source witness. -/
theorem signed_source_to_primal {n : ℕ} (hn : 0 < n)
    (Γ : Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (hh : Γ.IsHermitian)
    (hr : ∀ x y, (Γ x y).im = 0) (hd : ∀ x, Γ x x = 0)
    (hf : ∀ j, ‖Γ ⊙ ospDelta n j‖ ≤ 1) :
    ∃ γ : ℕ → ℝ, ‖toeplitz n γ‖ ≤ 1 ∧ objective n γ = ‖Γ‖ := by
  let : NeZero (2*n) := ⟨by omega⟩
  obtain ⟨hG, liftG, normG⟩ := real_presentation Γ hh hr
  obtain ⟨v, σ, hσ, hv, hval⟩ := exists_signed_rayleigh_witness _ hG
  have gmask (j : Fin (2*n)) : ‖(Γ.map Complex.re).map Complex.ofRealHom ⊙ ospDelta n j‖ ≤ 1 := by
    simpa only [liftG] using hf j
  have hsym : (σ • Γ.map Complex.re).IsHermitian := by
    rcases hσ with rfl | rfl <;> simpa using (show (Γ.map Complex.re).IsHermitian from hG)
  have signedDiag (x : Fin (2*n)) : (σ • Γ.map Complex.re) x x = 0 := by simp [hd x]
  have signedMask (j : Fin (2*n)) : ‖(σ • Γ.map Complex.re).map Complex.ofRealHom ⊙ ospDelta n j‖ ≤ 1 := by
    rcases hσ with rfl | rfl
    · simpa using gmask j
    · have negMap : (-(Γ.map Complex.re)).map Complex.ofRealHom = -Γ := by
        rw [Matrix.map_neg _ (map_neg _), liftG]
      have negMask : (-Γ) ⊙ ospDelta n j = -(Γ ⊙ ospDelta n j) := by
        ext x y
        simp [Matrix.hadamard_apply]
      simpa only [neg_one_smul, negMap, negMask, norm_neg] using hf j
  obtain ⟨γ,hb,he,_⟩ := weights_of_real_source hn _ hsym signedDiag signedMask v hv
  exact ⟨γ,hb,he.trans (hval.trans normG)⟩

end Qatlib.Papers.AdversarySrch07.AdversarySdp
