/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.AdiabaticFail05.MainResults.ProjectorDriver
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A probability comparison for the projector driver

Only the rank-one part of Eq. (8) of [FarhiGoldstoneGutmannNagaj2008]
can change the probability of any set of computational labels.
Cauchy–Schwarz bounds its instantaneous contribution by the initial
uniform mass of the set to the power one half. Integrating gives a
direct proof of Theorem 1, allowing arbitrary degeneracy.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabaticFail05.MainResults

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Papers.AdiabLimit07.MainResults

variable {N : ℕ} [NeZero N] {h : Fin N → ℝ} {E T : ℝ} {ψ : ℝ → QState (Fin N)}

omit [NeZero N] in
/-- Initial uniform probability of a subset of labels. -/
theorem uniform_mass (S : Finset (Fin N)) :
    MeasureProb (Uniform (Fin N)) S = S.card / (N:ℝ) := by
  simp only [MeasureProb, BornProb, Uniform, Fintype.card_fin, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg N),
    Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

omit [NeZero N] in
private theorem mass_le_one {v : QState (Fin N)} (hv : Normalized v) (S : Finset (Fin N)) :
    MeasureProb v S ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun i _ _ => bornProb_nonneg v i)).trans_eq (bornProb_sum_eq_one hv)

omit [NeZero N] in
private theorem overlap_sum (S : Finset (Fin N)) {v : QState (Fin N)} (hv : Normalized v) :
    ∑ i ∈ S, ‖v i‖ * ‖Uniform (Fin N) i‖ ≤ Real.sqrt (S.card / (N:ℝ)) := by
  have hm : (∑ i ∈ S, ‖Uniform (Fin N) i‖^2) = S.card / (N:ℝ) := uniform_mass S
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt S (fun i => ‖v i‖) (fun i => ‖Uniform (Fin N) i‖)
  rw [hm] at hcs
  exact hcs.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.mpr (mass_le_one hv S)))

omit [NeZero N] in
private theorem path_action (h : Fin N → ℝ) (E T t : ℝ) (v : QState (Fin N)) (i : Fin N) :
    let a := E * (1-t/T)
    let s := Uniform (Fin N)
    (projectorPath h E T t *ᵥ v) i =
      ((a + t/T*h i : ℝ) : ℂ) * v i - (a:ℂ) * (QInner s v * s i) := by
  intro a s
  rw [projectorPath, uniformPenalty, Matrix.add_mulVec, smul_mulVec, smul_mulVec,
    sub_mulVec, one_mulVec, outerProduct_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_diagonal]
  unfold a s QInner
  simp only [smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div]
  ring

private theorem probability_rate (hE : 0 ≤ E) (S : Finset (Fin N))
    (hψ : Evolves (projectorPath h E T) ψ T) (h₀ : ψ 0 = Uniform (Fin N))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    ∃ d, HasDerivAt (fun u => MeasureProb (ψ u) S) d t ∧
      d ≤ 2 * E * Real.sqrt (S.card / (N:ℝ)) * (1-t/T) := by
  let a := E * (1-t/T)
  let s := Uniform (Fin N)
  let α := QInner s (ψ t)
  let r := fun i => -(2*a) * (star (ψ t i) * (α * s i)).im
  have hr (i) : HasDerivAt (fun u => ‖ψ u i‖^2) (r i) t := by
    have hd := (hasDerivAt_pi.mp (hψ.equation t ht) i).norm_sq
    rw [Pi.smul_apply, smul_eq_mul, path_action, inner_val] at hd
    exact hd
  refine ⟨∑ i ∈ S, r i, HasDerivAt.fun_sum (u := S) (fun i _ => hr i), ?_⟩
  have hs : Normalized s := normalized_uniform Fintype.card_pos
  have hp : Normalized (ψ t) := hψ.normalized (fun u _ => projectorPath_hermitian h E T u)
    (h₀.symm ▸ hs) (Set.Ioo_subset_Icc_self ht)
  have hα : ‖α‖ ≤ 1 := by
    have hb := inner_norm_le s (ψ t)
    rwa [show nrmSq s = 1 from hs, show nrmSq (ψ t) = 1 from hp, Real.sqrt_one, one_mul] at hb
  have ha : 0 ≤ 2*a := mul_nonneg (by norm_num) (mul_nonneg hE
    (sub_nonneg.mpr ((div_le_one (ht.1.trans ht.2)).mpr ht.2.le)))
  have hi (i) : r i ≤ 2*a * (‖ψ t i‖ * ‖s i‖) := by
    unfold r
    rw [neg_mul, ← mul_neg]
    apply mul_le_mul_of_nonneg_left _ ha
    refine ((neg_le_abs _).trans (Complex.abs_im_le_norm _)).trans ?_
    rw [norm_mul, norm_star, norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hα)
      (norm_nonneg _)
  have hh := Finset.sum_le_sum (s := S) fun i _ => hi i
  rw [← Finset.mul_sum S (fun i => ‖ψ t i‖ * ‖s i‖)] at hh
  exact (hh.trans (mul_le_mul_of_nonneg_left (overlap_sum S hp) ha)).trans_eq
    (by unfold a; ring)

/-- At any endpoint, the gain in the probability of a set of `k` labels
is at most `E T √(k/N)`. This estimate uses no spectral gap assumption. -/
theorem projector_success_le (hE : 0 ≤ E) (hT : 0 ≤ T) (S : Finset (Fin N))
    (hψ : Evolves (projectorPath h E T) ψ T) (h₀ : ψ 0 = Uniform (Fin N)) :
    MeasureProb (ψ T) S ≤ S.card / (N:ℝ) + E * T * Real.sqrt (S.card / (N:ℝ)) := by
  rcases hT.eq_or_lt with he | ht
  · subst T
    simp [h₀, uniform_mass]
  let C := E * Real.sqrt (S.card / (N:ℝ))
  let g := fun u : ℝ => C * (2*u - u^2 / T)
  let f := fun u => MeasureProb (ψ u) S - g u
  have hc : ContinuousOn (fun u => MeasureProb (ψ u) S) (Set.Icc 0 T) :=
    continuousOn_finsetSum S fun i _ =>
      ((continuous_apply i).comp_continuousOn hψ.continuous).norm.pow 2
  have hg : Continuous g := by unfold g; fun_prop
  have hf : ContinuousOn f (Set.Icc 0 T) := hc.sub hg.continuousOn
  have hd (t) (hmem : t ∈ interior (Set.Icc 0 T)) :
      DifferentiableAt ℝ f t ∧ deriv f t ≤ 0 := by
    obtain ⟨d, hder, hbound⟩ :=
      probability_rate hE S hψ h₀ (by simpa only [interior_Icc] using hmem)
    have hgd : HasDerivAt g (2 * E * Real.sqrt (S.card / (N:ℝ)) * (1-t/T)) t := by
      convert ((((hasDerivAt_id' t).const_mul 2).sub
        (((hasDerivAt_id' t).pow 2).div_const T)).const_mul C) using 1
      unfold C
      ring
    have hh : HasDerivAt f _ t := hder.sub hgd
    exact ⟨hh.differentiableAt, hh.deriv.le.trans (sub_nonpos.mpr hbound)⟩
  have hb := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 T) hf
    (fun t hm => (hd t hm).1.differentiableWithinAt) (fun t hm => (hd t hm).2)
    0 (Set.left_mem_Icc.mpr ht.le) T (Set.right_mem_Icc.mpr ht.le) ht.le
  have hgT : g T = E * T * Real.sqrt (S.card / (N:ℝ)) := by
    unfold g C
    field_simp
    ring
  unfold f at hb
  rw [hgT, h₀, uniform_mass, show g 0 = 0 by simp [g], zero_mul] at hb
  linarith only [hb]

private theorem time_bound {k n b : ℝ} (hk : 0 < k) (hn : 0 < n)
    (hE : 0 < E) (hT : 0 ≤ T) (hb : 0 < b)
    (hu : b ≤ k/n + E*T * Real.sqrt (k/n)) :
    b/E * Real.sqrt (n/k) - 2 * Real.sqrt b / E ≤ T := by
  have hr : Real.sqrt (n/k) * Real.sqrt (k/n) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show n/k * (k/n) = 1 by field_simp, Real.sqrt_one]
  have hx : b ≤ E*T * Real.sqrt (k/n) + 2 * Real.sqrt b * Real.sqrt (k/n) := by
    have hp : 0 ≤ E*T * Real.sqrt (k/n) := by positivity
    have hz : 0 ≤ Real.sqrt b * Real.sqrt (k/n) := by positivity
    rcases le_total b (k/n) with h | h
    · have hm := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg b)
      rw [← sq, Real.sq_sqrt hb.le] at hm
      linarith only [hm, hp, hz]
    · have hm := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg (k/n))
      rw [← sq, Real.sq_sqrt (by positivity)] at hm
      linarith only [hm, hu, hz]
  rw [div_mul_eq_mul_div, ← sub_div, div_le_iff₀ hE]
  apply le_of_mul_le_mul_right _ (show 0 < Real.sqrt (k/n) by positivity)
  rw [sub_mul, mul_assoc, hr, mul_one]
  linarith only [hx]

/-- Theorem 1 for an arbitrary diagonal cost. Both the success probability
and the ground-space dimension are computed from the minimizing labels.
The estimate applies to the actual evolution with the uniform initial state. -/
theorem theorem1_evolution (hE : 0 < E) (hT : 0 ≤ T)
    (hψ : Evolves (projectorPath h E T) ψ T) (h₀ : ψ 0 = Uniform (Fin N))
    (hb : 0 < MeasureProb (ψ T) (minima h)) :
    let b := MeasureProb (ψ T) (minima h)
    let k := (minima h).card
    b/E * Real.sqrt ((N:ℝ)/k) - 2 * Real.sqrt b / E ≤ T := by
  have hk : 0 < (minima h).card := by
    by_contra! he
    have hz := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero he)
    simp [hz, MeasureProb] at hb
  exact time_bound (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr (NeZero.pos N)) hE hT hb
    (projector_success_le hE.le hT (minima h) hψ h₀)

/-- An unrestricted interpretation of the short-time failure discussion
on page 5 needs a condition on the ground-space dimension. For the all-zero
cost, every label minimizes the energy and success is one for every size. -/
theorem full_ground_success (N : ℕ) [NeZero N] (E T : ℝ) (hT : 0 ≤ T) :
    let h : Fin N → ℝ := fun _ => 0
    let ψ := evolve (projectorPath h E T) (Uniform (Fin N))
    (minima h).card = N ∧ MeasureProb (ψ T) (minima h) = 1 := by
  intro h ψ
  have hm : minima h = Finset.univ := by simp [minima, h]
  have hψ : Evolves (projectorPath h E T) ψ T :=
    evolve_solves (projectorPath_continuous h E T) _ _
  have hs : Normalized (ψ 0) := by
    rw [show ψ 0 = Uniform (Fin N) from evolve_zero _ _]
    exact normalized_uniform Fintype.card_pos
  rw [hm, Finset.card_univ, Fintype.card_fin]
  exact ⟨rfl, measureProb_univ (hψ.normalized (fun t _ => projectorPath_hermitian h E T t)
    hs (Set.right_mem_Icc.mpr hT))⟩

end Qatlib.Papers.AdiabaticFail05.MainResults
