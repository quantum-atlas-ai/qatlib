/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.CoolingPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential proposal count for the profiles of Eq. (27)

The input is an actual Hamming-weight cost for each size. The
expansion is uniform over all weights, the profile is continuous
on the unit interval and all its global minimizers are left of half.
Every cooling schedule uses a new independent uniform site at each
step, as in the argument on p. 8. The success event is any visit
to any global minimum during the entire run.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Barrier

open Filter Real Set
open scoped Classical Topology
variable {H : ℕ → ℕ → ℝ} {g : ℝ → ℝ} {m r : ℝ}

/-- Probability of reaching an actual global minimum, including
the initial and the last strings of the process. -/
def success (H : ℕ → ℕ → ℝ) (n : ℕ) (l : List Bath) :=
  avg (fair n) (hit (uniformStep (H n)) (Optimal (H n)) l)

/-- A finite first-visit bound for all sufficiently large sizes.
The exponent is fixed before the size and the schedule are chosen. -/
theorem profile_bound (he : Expansion H r g) (hc : ContinuousOn g (Icc (0:ℝ) 1))
    (hl : LeftMinima g) (hg : HasDerivAt g m (1/2)) (hm : m < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ l : List Bath, Cooled l →
      success H n l ≤ ((n:ℝ)+(l.length+1:ℝ)^2)*exp (-c*n) := by
  obtain ⟨δ,hδ,h⟩ := exists_band he hc hl hg hm
  refine ⟨δ^2,sq_pos_of_pos hδ,?_⟩
  filter_upwards [eventually_ge_atTop 1,h] with n hn hh
  obtain ⟨k,v,ht,hb,hv⟩ := hh
  exact fun _ hl' => hit_bound hn ht hb hl' hv

private theorem absorb {n M : ℕ} {c : ℝ} (hc : 0 < c)
    (hM : M ≤ exp (c/4*n)) :
    ((n:ℝ)+(M+1:ℝ)^2)*exp (-c*n) ≤ ((n:ℝ)+4)*exp (-(c/2)*n) := by
  have hh : 1 ≤ exp (c/4*n) := one_le_exp_iff.mpr (by positivity)
  have hp : 1 ≤ exp (c/2*n) := one_le_exp_iff.mpr (by positivity)
  have he : exp (c/4*n)^2 = exp (c/2*n) := by
    rw [sq,← exp_add]
    congr 1
    ring
  have hu := pow_le_pow_left₀ (by positivity : 0 ≤ (M:ℝ)+1)
    (show (M:ℝ)+1 ≤ 2*exp (c/4*n) by linarith) 2
  rw [mul_pow,he] at hu
  have hd : (n:ℝ)+(M+1:ℝ)^2 ≤ ((n:ℝ)+4)*exp (c/2*n) := by
    linarith only [hu,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n)]
  apply (mul_le_mul_of_nonneg_right hd (exp_pos _).le).trans_eq
  rw [mul_assoc,← exp_add,show c/2*(n:ℝ)+ -c*n = -(c/2)*n by ring]

/-- For any fixed success threshold, even an exponentially large
proposal budget with sufficiently small exponent eventually fails
uniformly over all prescribed cooling schedules. -/
theorem exponential_time (he : Expansion H r g) (hc : ContinuousOn g (Icc (0:ℝ) 1))
    (hl : LeftMinima g) (hg : HasDerivAt g m (1/2)) (hm : m < 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ l : List Bath, Cooled l → ε ≤ success H n l → exp (d*n) < l.length := by
  obtain ⟨c,hc',hh⟩ := profile_bound he hc hl hg hm
  refine ⟨c/4,by positivity,fun ε hε => ?_⟩
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+4)*exp (-(c/2)*n)) atTop (𝓝 0) := by
    have hx := tendsto_pow_mul_exp_neg_mul 1 (half_pos hc')
    have hy := tendsto_pow_mul_exp_neg_mul 0 (half_pos hc')
    simpa only [add_mul,pow_one,pow_zero,one_mul,mul_zero,add_zero] using
      hx.add (hy.const_mul 4)
  filter_upwards [hh,ht.eventually (gt_mem_nhds hε)] with n hn hp
  intro l hc₀ h
  by_contra! hb
  exact (lt_of_le_of_lt ((h.trans (hn l hc₀)).trans (absorb hc' hb)) hp).false

/-- In particular the actual probability of success tends to zero
for a polynomial family of cooled step budgets. -/
theorem polynomial_failure (he : Expansion H r g) (hc : ContinuousOn g (Icc (0:ℝ) 1))
    (hl : LeftMinima g) (hg : HasDerivAt g m (1/2)) (hm : m < 0)
    (l : ℕ → List Bath) (a k : ℕ) (ht : ∀ n, Cooled (l n))
    (hb : ∀ n, (l n).length ≤ a*n^k) :
    Tendsto (fun n => success H n (l n)) atTop (𝓝 0) := by
  obtain ⟨d,hd,hh⟩ := exponential_time he hc hl hg hm
  have hu := (tendsto_pow_mul_exp_neg_mul k hd).const_mul (a:ℝ)
  rw [mul_zero] at hu
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hh ε hε,hu.eventually (gt_mem_nhds zero_lt_one),
    eventually_ge_atTop 1] with n hn h₁ h₂
  change (a:ℝ)*((n:ℝ)^k*exp (-d*n)) < 1 at h₁
  rw [neg_mul,exp_neg,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _),one_mul] at h₁
  have ha : 0 ≤ success H n (l n) := Finset.sum_nonneg fun z _ =>
    mul_nonneg (law_nonneg (fair_bounds n) z)
      (hit_bounds (uniform_bounded h₂ _) _ _ z).1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ha]
  by_contra! h
  have hc' : ((l n).length:ℝ) ≤ a*(n:ℝ)^k := by exact_mod_cast hb n
  exact (hn _ (ht n) h).not_ge (hc'.trans h₁.le)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Barrier
