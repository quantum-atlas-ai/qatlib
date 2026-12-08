/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.Sharpness.TribeGeometry
public import Qatlib.Papers.Influence26.Sharpness.TribeBoundary
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Directed distance in the opposite orientation

[Turturean2026], §9.1, p. 56. For a rejected input, pick one negative position in each
block. Every accepted input is positive at one of these positions. Filling one whole
block at a time realizes the reverse directed distance 1/m.
-/

@[expose] public section
namespace Qatlib.Papers.Influence26.Sharpness
open scoped Classical BigOperators

/-- Embedded inputs on which at least one block accepts. -/
def oneFiber (w m : ℕ) : Set (TribePoint w m) :=
  {z | ∃ x : TribeInput w m, HasTribe x ∧ z = tribeEmbed x}

/-- A rejecting input provides one negative witness in each block. -/
private theorem exists_negative_selector {w m : ℕ} (x : TribeInput w m) (hx : ¬HasTribe x) :
    ∃ s : Fin m → Fin w, ∀ i, x i (s i) = true := by
  classical
  have h (i : Fin m) : ∃ j, x i j = true := by
    by_contra! hn
    apply hx
    refine ⟨i,?_⟩
    funext j
    cases h : x i j
    · rfl
    · exact (hn j h).elim
  choose s hs using h
  exact ⟨s,hs⟩

/-- On the convex hull of the one fiber, the sum over any one position per block is at least one. -/
theorem chosen_sum_convex_one {w m : ℕ} (s : Fin m → Fin w) {z : TribePoint w m}
    (hz : z ∈ convexHull ℝ (oneFiber w m)) : 1 ≤ ∑ i, z (i,s i) := by
  have hlin : IsLinearMap ℝ (fun v : TribePoint w m => ∑ i, v (i,s i)) := by
    constructor
    · intro x y; simp [Finset.sum_add_distrib]
    · intro r x; simp [Finset.mul_sum]
  refine convexHull_min ?_ (convex_halfSpace_ge hlin (1:ℝ)) hz
  rintro _ ⟨x,⟨i,hi⟩,rfl⟩
  have hp (i : Fin m) : 0 ≤ tribeEmbed x (i,s i) := by unfold tribeEmbed; split <;> norm_num
  simpa [tribeEmbed,hi,positiveBlock] using
    (Finset.single_le_sum (f := fun i => tribeEmbed x (i,s i)) (fun i _ => hp i) (Finset.mem_univ i))

/-- Every rejecting point lies at sup-norm distance at least 1/m from the positive hull. -/
theorem reverse_hull_lower {w m : ℕ} (hm : 0<m) (x : TribeInput w m) (hx : ¬HasTribe x)
    (z : TribePoint w m) (hz : z ∈ convexHull ℝ (oneFiber w m)) :
    1/(m:ℝ) ≤ dist (tribeEmbed x) z := by
  obtain ⟨s,hs⟩ := exists_negative_selector x hx
  have hc (i : Fin m) : z (i,s i) ≤ dist (tribeEmbed x) z := by
    calc
      _ ≤ |z (i,s i)| := le_abs_self _
      _ = ‖(tribeEmbed x-z) (i,s i)‖ := by simp [tribeEmbed,hs, Real.norm_eq_abs]
      _ ≤ ‖tribeEmbed x-z‖ := norm_le_pi_norm _ (i,s i)
      _ = dist (tribeEmbed x) z := (dist_eq_norm _ _).symm
  have hle := (chosen_sum_convex_one s hz).trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  rw [div_le_iff₀ (by positivity : (0:ℝ)<m)]
  simpa [mul_comm] using hle

/-- Satisfy a selected tribe by replacing it by its all-positive block. -/
def fillTribe {w m : ℕ} (x : TribeInput w m) (t : Fin m) : TribeInput w m :=
  Function.update x t (positiveBlock w)

/-- The barycenter of the m points produced by separately filling each tribe. -/
noncomputable def oneBarycenter {w m : ℕ} (x : TribeInput w m) : TribePoint w m :=
  ∑ i, ((1:ℝ)/m) • tribeEmbed (fillTribe x i)

private theorem fill_weights_sum {m : ℕ} (hm : 0<m) : (∑ _i : Fin m, (1:ℝ)/m) = 1 := by
  have hne : (m:ℝ) ≠ 0 := by positivity
  simp [nsmul_eq_mul,hne]

/-- The barycenter of single-block fillings belongs to the accepting convex hull. -/
theorem oneBarycenter_mem {w m : ℕ} (hm : 0<m) (x : TribeInput w m) :
    oneBarycenter x ∈ convexHull ℝ (oneFiber w m) := by
  unfold oneBarycenter
  apply (convex_convexHull ℝ (oneFiber w m)).sum_mem (fun _ _ => by positivity) (fill_weights_sum hm)
  intro t _
  exact subset_convexHull ℝ _ ⟨_,⟨t,by simp [fillTribe]⟩,rfl⟩

private theorem fill_defect {w m : ℕ} (hm : 0<m) (x : TribeInput w m) (p : Fin m × Fin w) :
    oneBarycenter x p - tribeEmbed x p = if x p.1 p.2 then (1:ℝ)/m else 0 := by
  have h :
      (∑ i : Fin m, (1/(m:ℝ))*(tribeEmbed (fillTribe x i) p - tribeEmbed x p)) =
        oneBarycenter x p - tribeEmbed x p := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, fill_weights_sum hm, one_mul]
    simp [oneBarycenter, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← h]
  have hv (i : Fin m) :
      1/(m:ℝ)*(tribeEmbed (fillTribe x i) p - tribeEmbed x p) =
        if i=p.1 then (if x p.1 p.2 then 1/(m:ℝ) else 0) else 0 := by
    by_cases hi : i=p.1
    · subst i
      cases hb : x p.1 p.2 <;> simp [tribeEmbed, fillTribe, positiveBlock,hb]
    · simp [tribeEmbed, fillTribe, Function.update_of_ne (Ne.symm hi),hi]
  simp_rw [hv]
  simp

/-- For every rejecting input the attained distance to the convex hull of accepted inputs is
1/m; for m=2^w this is 2⁻ʷ. -/
theorem reverse_hull_distance_attained {w m : ℕ} (hm : 0<m) (x : TribeInput w m) (hx : ¬HasTribe x) :
    oneBarycenter x ∈ convexHull ℝ (oneFiber w m) ∧
      dist (tribeEmbed x) (oneBarycenter x) = 1/(m:ℝ) ∧
      ∀ z ∈ convexHull ℝ (oneFiber w m), 1/(m:ℝ) ≤ dist (tribeEmbed x) z := by
  have hmem := oneBarycenter_mem hm x
  have hu : dist (tribeEmbed x) (oneBarycenter x) ≤ 1/(m:ℝ) := by
    rw [dist_comm,dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity : 0≤(1:ℝ)/m)]
    intro p
    change ‖oneBarycenter x p - tribeEmbed x p‖ ≤ _
    rw [fill_defect hm,Real.norm_eq_abs]
    split <;> simp
  exact ⟨hmem, le_antisymm hu (reverse_hull_lower hm x hx _ hmem), reverse_hull_lower hm x hx⟩

/-- Exponential decay of the conditional influences beats every positive power in
Lovett and Zhang's proposed distance bound. -/
theorem exists_tribe_width_for_power (C α : ℝ) (hC : 0 < C) (hα : 0 < α) :
    ∃ w : ℕ, 0 < w ∧ C * (1 / ((2 : ℝ)^w - 1))^α < 1 / (w : ℝ) := by
  let r := (2 : ℝ)^α
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hα
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) / r^n) Filter.atTop (nhds 0) := by
    simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have hsmall := hlim.eventually_lt_const (show (0 : ℝ) < 1/(2*C) by positivity)
  obtain ⟨n, hn, hratio⟩ := ((Filter.eventually_gt_atTop (0 : ℕ)).and hsmall).exists
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < r^n := pow_pos (zero_lt_one.trans hr) n
  have hcross := (div_lt_div_iff₀ hpos (show (0 : ℝ) < 2*C by positivity)).mp hratio
  have hle : (2 : ℝ)^n ≤ (2 : ℝ)^(n+1)-1 := by
    rw [pow_succ]
    linarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := n)]
  have hden : (0 : ℝ) < (2 : ℝ)^(n+1)-1 := (pow_pos (by norm_num) n).trans_le hle
  have hpow : ((2:ℝ)^n)^α = r^n := by
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]
  refine ⟨n+1, Nat.succ_pos _, ?_⟩
  calc
    C * (1/((2:ℝ)^(n+1)-1))^α ≤ C * (1/(2:ℝ)^n)^α := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact Real.rpow_le_rpow (one_div_nonneg.mpr hden.le)
        (one_div_le_one_div_of_le (by positivity) hle) hα.le
    _ = C / r^n := by rw [one_div, Real.inv_rpow (by positivity), hpow, div_eq_mul_inv]
    _ < 1 / ((n+1 : ℕ) : ℝ) := by
      apply (div_lt_div_iff₀ hpos (by positivity)).mpr
      push_cast
      nlinarith only [hcross, mul_nonneg hC.le (sub_nonneg.mpr hn')]

/-- Balanced tribes violate every bound of the form `C τ^α` in the direction from
accepting vertices to the convex hull of rejected ones. On this same cube all conditional
coordinate flip probabilities on both fibers are at most `τ`, and the reverse directed
distance is attained at `2⁻ʷ`. -/
theorem tribes_power_distance_counterexample (C α : ℝ) (hC : 0 < C) (hα : 0 < α) :
    ∃ w : ℕ, 0 < w ∧
      let m := 2^w
      let τ := 1 / ((2:ℝ)^w - 1)
      (∃ x : TribeInput w m, HasTribe x) ∧
      (∀ (t : Fin m) (j : Fin w),
        finiteMass (fun x : TribeInput w m => HasTribe x ∧ ¬HasTribe (toggleTribe t j x)) /
          finiteMass (fun x : TribeInput w m => HasTribe x) ≤ τ ∧
        finiteMass (fun x : TribeInput w m => ¬HasTribe x ∧ HasTribe (toggleTribe t j x)) /
          finiteMass (fun x : TribeInput w m => ¬HasTribe x) = τ) ∧
      (∀ (x : TribeInput w m), HasTribe x → ∀ z ∈ convexHull ℝ (zeroFiber w m),
        C*τ^α < dist (tribeEmbed x) z) ∧
      (∀ (x : TribeInput w m), ¬HasTribe x → ∃ z ∈ convexHull ℝ (oneFiber w m),
        dist (tribeEmbed x) z = 1/(m:ℝ)) := by
  obtain ⟨w, hw, hgap⟩ := exists_tribe_width_for_power C α hC hα
  have hm : 0 < (2:ℕ)^w := by positivity
  have hgt : 1 < (2:ℝ)^w := one_lt_pow₀ (by norm_num) hw.ne'
  refine ⟨w, hw, ?_⟩
  dsimp only
  refine ⟨⟨fun _ _ => false, ⟨⟨0,hm⟩,rfl⟩⟩, ?_, ?_, ?_⟩
  · intro t j
    exact ⟨(balanced_conditional_accept_flip hw t j).trans
      (one_div_le_one_div_of_le (sub_pos.mpr hgt) (by linarith)),
      balanced_conditional_reject_flip hw t j⟩
  · intro x hx z hz
    exact hgap.trans_le (tribes_hull_distance_lower hw x hx z hz)
  · intro x hx
    obtain ⟨hz, he, _⟩ := reverse_hull_distance_attained hm x hx
    exact ⟨_, hz, he⟩

end Qatlib.Papers.Influence26.Sharpness
