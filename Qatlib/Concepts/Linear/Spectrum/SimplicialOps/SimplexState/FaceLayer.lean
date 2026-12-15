/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Dicke states and finite face layers

Basis labels are subsets of a finite vertex register, identified with their occupancy bit
strings. The Dicke state is uniform on all labels of a specified cardinality. The membership
projector guards both cardinality and membership in the downward-closed face family.
The diagonal copy of the legal support is available for purification.

See Section 5 of the [persistent Betti number algorithm](https://arxiv.org/abs/2111.00433v2)
and Appendix C.4 of the [streamlined algorithm](https://arxiv.org/abs/2209.12887v3).
-/

@[expose] public section

namespace Qatlib.Concepts.SimplicialOps.SimplexState

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement

noncomputable section

/-- The basis of the occupancy register consists of all subsets of the vertex labels. -/
abbrev Label (n : ℕ) := Finset (Fin n)

/-- A finite downward-closed family of subsets of the ambient vertex register. -/
structure ComplexOn (n : ℕ) where
  /-- The explicitly supplied legal faces. -/
  faces : Finset (Label n)
  /-- Every subset of a legal face is also a legal face. -/
  down : ∀ ⦃s t : Label n⦄, s ⊆ t → t ∈ faces → s ∈ faces

/-- All bit strings of weight `w`, including the unique empty string of weight zero. -/
def weightLayer (n w : ℕ) : Finset (Label n) := (univ : Finset (Fin n)).powersetCard w

/-- The weight layer has the binomial number of basis labels. -/
theorem card_weightLayer (n w : ℕ) : (weightLayer n w).card = n.choose w := by
  simp [weightLayer, card_powersetCard]

/-- The faces of the complex of weight `w`; a `q`-simplex has weight `q + 1`. -/
def faceLayer {n : ℕ} (K : ComplexOn n) (w : ℕ) : Finset (Label n) :=
  (weightLayer n w).filter (· ∈ K.faces)

/-- The predicate used by the oracle checks the actual face family and Hamming weight. -/
theorem mem_faceLayer {n w : ℕ} (K : ComplexOn n) (s : Label n) :
    s ∈ faceLayer K w ↔ s.card = w ∧ s ∈ K.faces := by
  simp [faceLayer, weightLayer]

/-- The uniform amplitude on a finite support, extended by zero to other basis labels. -/
def uniformOn {I : Type} [DecidableEq I] (S : Finset I) : QState I :=
  fun i => if i ∈ S then ((Real.sqrt (S.card : ℝ))⁻¹ : ℝ) else 0

/-- A uniform amplitude vector has unit Euclidean norm when its support is nonempty. -/
theorem uniformOn_normalized {I : Type} [Fintype I] [DecidableEq I] {S : Finset I}
    (hS : S.Nonempty) : Normalized (uniformOn S) := by
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  change (∑ i, ‖uniformOn S i‖ ^ 2) = 1
  calc
    _ = ∑ i, if i ∈ S then (S.card : ℝ)⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · rw [uniformOn, ite_eq_left hi, ite_eq_left hi, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), inv_pow, Real.sq_sqrt hc.le]
      · simp [uniformOn, hi]
    _ = 1 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']

/-- The positive-amplitude target on the legal face layer, normalized when that layer is
nonempty. The empty layer gives the zero vector. -/
def faceState {n : ℕ} (K : ComplexOn n) (w : ℕ) : QState (Label n) := uniformOn (faceLayer K w)

/-- The uniform fixed-Hamming-weight source on the full occupancy register. -/
def dickeState (n w : ℕ) : QState (Label n) := uniformOn (weightLayer n w)

/-- The fraction of fixed-weight basis labels accepted by membership. -/
def density {n : ℕ} (K : ComplexOn n) (w : ℕ) : ℝ :=
  (faceLayer K w).card / (n.choose w : ℝ)

/-- A nonempty face layer has strictly positive density. -/
theorem density_pos {n w : ℕ} {K : ComplexOn n} (h : (faceLayer K w).Nonempty) :
    0 < density K w := by
  have hs : faceLayer K w ⊆ weightLayer n w := filter_subset _ _
  have hc := h.card_pos
  have hw := hc.trans_le (card_le_card hs)
  rw [card_weightLayer] at hw
  exact div_pos (by exact_mod_cast hc) (by exact_mod_cast hw)

/-- The membership projector is diagonal in the occupancy basis. -/
def membershipProjector {n : ℕ} (K : ComplexOn n) (w : ℕ) : Matrix (Label n) (Label n) ℂ :=
  diagonal fun i => if i ∈ faceLayer K w then 1 else 0

/-- The true membership projector is idempotent and Hermitian. -/
theorem membershipProjector_orthogonal {n : ℕ} (K : ComplexOn n) (w : ℕ) :
    IsOrthogonalProjector (membershipProjector K w) := by
  constructor
  · change membershipProjector K w * membershipProjector K w = membershipProjector K w
    rw [membershipProjector, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : i ∈ faceLayer K w <;> simp [h]
  · change (membershipProjector K w)ᴴ = membershipProjector K w
    rw [membershipProjector, diagonal_conjTranspose]
    congr 1
    funext i
    by_cases h : i ∈ faceLayer K w <;> simp [h]

/-- Projecting the Dicke state produces the legal uniform state times the square root of its
acceptance density. -/
theorem project_dickeState {n w : ℕ} {K : ComplexOn n} (h : (faceLayer K w).Nonempty) :
    membershipProjector K w *ᵥ dickeState n w = (Real.sqrt (density K w) : ℂ) • faceState K w := by
  have hc : 0 < ((faceLayer K w).card : ℝ) := by exact_mod_cast h.card_pos
  ext i
  by_cases hi : i ∈ faceLayer K w
  · have hw := (filter_subset _ _ : faceLayer K w ⊆ weightLayer n w) hi
    have hratio : Real.sqrt (density K w) * (Real.sqrt ((faceLayer K w).card : ℝ))⁻¹ =
        (Real.sqrt ((weightLayer n w).card : ℝ))⁻¹ := by
      rw [density, ← card_weightLayer, Real.sqrt_div hc.le, div_eq_mul_inv,
        mul_right_comm, mul_inv_cancel₀ (Real.sqrt_pos.2 hc).ne', one_mul]
    simp only [membershipProjector, mulVec_diagonal, hi, dickeState, faceState, uniformOn, hw,
      ite_true, one_mul, Pi.smul_apply, smul_eq_mul]
    exact_mod_cast hratio.symm
  · simp [membershipProjector, mulVec_diagonal, hi, faceState, uniformOn]

/-- The diagonal basis support used when a second register records the same face label. -/
def copiedSupport {I : Type} [DecidableEq I] (S : Finset I) : Finset (I × I) :=
  S.map ⟨fun i => (i, i), fun _ _ h => congrArg Prod.fst h⟩

/-- Copying the occupancy label into a second register preserves the number of basis terms. -/
theorem card_copiedSupport {I : Type} [DecidableEq I] (S : Finset I) :
    (copiedSupport S).card = S.card := card_map _

/-- The coherent copy of a uniform state has the diagonal support with the same amplitudes. -/
theorem uniformOn_copiedSupport {I : Type} [DecidableEq I] (S : Finset I) (i j : I) :
    uniformOn (copiedSupport S) (i, j) = if i = j then uniformOn S i else 0 := by
  have hm : (i, j) ∈ copiedSupport S ↔ i ∈ S ∧ i = j := by
    constructor
    · intro h
      obtain ⟨a, ha, he⟩ := Finset.mem_map.mp h
      have h₁ : a = i := congrArg Prod.fst he
      have h₂ : a = j := congrArg Prod.snd he
      exact ⟨h₁ ▸ ha, h₁.symm.trans h₂⟩
    · rintro ⟨hi, rfl⟩
      exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
  simp only [uniformOn, hm, card_copiedSupport]
  by_cases he : i = j <;> simp [he]

/-- Tracing the copied label out of the uniform purification gives a diagonal reduced state
with exactly the uniform Born probabilities on the original support. -/
theorem copiedSupport_reduced_entries {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset I) (i j : I) :
    (∑ b, outerProduct (uniformOn (copiedSupport S)) (i, b) (j, b)) =
      if i = j then (BornProb (uniformOn S) i : ℂ) else 0 := by
  by_cases hij : i = j
  · subst j
    simp [outerProduct_apply, uniformOn_copiedSupport, ite_mul,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, BornProb]
  · rw [ite_eq_right hij]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : i = b
    · subst b
      simp [outerProduct_apply, uniformOn_copiedSupport, Ne.symm hij]
    · simp [outerProduct_apply, uniformOn_copiedSupport, hb]

end
end Qatlib.Concepts.SimplicialOps.SimplexState
