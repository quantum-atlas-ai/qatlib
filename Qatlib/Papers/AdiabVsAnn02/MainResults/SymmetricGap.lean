/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SymmetricCrossing
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SymmetricFlip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exponential upper bound for the finite symmetric gap

The gap is the difference of the two lowest ordered eigenvalues
of the corrected (n+1)-dimensional matrix in Section 4. The crossing
is found on the actual finite path. This upper bound does not identify
the semiclassical instanton action in Eqs. (25)–(26), the minimizing
parameter or a necessary physical running time.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Filter Real Coherent
open scoped Topology
variable {n q : ℕ}

/-- Some parameter of the actual path has exponentially small
eigenvalue gap, with both factors from the cut retained. -/
theorem small_at_crossing (hq : 3 ≤ q) (hn : 10000 ≤ n) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, symGapAt q n s ≤ 4*(n:ℝ)^3*rate^(2*(n/100)) := by
  obtain ⟨s,hs,h⟩ := balanced hq hn
  refine ⟨s,hs,?_⟩
  rcases h with h|⟨u,hu,he,hb,ht⟩
  · rw [h]
    have hp := rate_bounds.1
    positivity
  · have hf : ∑ i, (flip u i)^2 = 1 := by simp only [flip_sq,hu.1]
    exact (ht (flip u) hf ((flip_dot u).trans hb)).trans (shift_bound hq hn hs hu he)

/-- The infimum inherits the finite crossing estimate. -/
theorem finite_bound (hq : 3 ≤ q) (hn : 10000 ≤ n) :
    0 ≤ symGap q n ∧ symGap q n ≤ 4*(n:ℝ)^3*rate^(2*(n/100)) := by
  have hb : 0 ∈ lowerBounds (symGapAt q n '' Set.Icc (0:ℝ) 1) := by
    rintro _ ⟨t,_,rfl⟩
    exact lowTwoGapD_nonneg _ _
  obtain ⟨s,hs,he⟩ := small_at_crossing hq hn
  have hm : symGapAt q n s ∈ symGapAt q n '' Set.Icc (0:ℝ) 1 := ⟨s,hs,rfl⟩
  exact ⟨le_csInf ⟨_,hm⟩ hb,(csInf_le ⟨0,hb⟩ hm).trans he⟩

private theorem floor_bound (hn : 10000 ≤ n) :
    rate^(2*(n/100)) ≤ exp (-(n:ℝ)/4080051) := by
  have hp : rate ≤ exp (-1/80001) := by
    unfold rate
    linarith only [add_one_le_exp (-1/80001)]
  have hh : n ≤ 51*(2*(n/100)) := by omega
  have hx : (n:ℝ) ≤ 51*((2*(n/100):ℕ):ℝ) := by exact_mod_cast hh
  refine (pow_le_pow_left₀ rate_bounds.1.le hp _).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  linarith only [hx]

/-- Uniform exponential upper bound for the Section 4 minimum.
The explicit constant is conservative and independent of q ≥ 3. -/
theorem exponential_bound (hq : 3 ≤ q) (hn : 10000 ≤ n) :
    symGap q n ≤ 4*(n:ℝ)^3 * exp (-(n:ℝ)/4080051) :=
  (finite_bound hq hn).2.trans (mul_le_mul_of_nonneg_left (floor_bound hn) (by positivity))

/-- The finite symmetric minimum gap vanishes faster than every
inverse polynomial. This conclusion also holds for q = 3. -/
theorem superpolynomial (hq : 3 ≤ q) (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^k * symGap q n) atTop (𝓝 0) := by
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one (k+3)
    (exp_pos (-1/4080051)).le (exp_lt_one_iff.mpr (by norm_num))).const_mul 4
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [eventually_ge_atTop 10000] with n hn
    exact mul_nonneg (by positivity) (finite_bound hq hn).1
  · filter_upwards [eventually_ge_atTop 10000] with n hn
    apply (mul_le_mul_of_nonneg_left (exponential_bound hq hn)
      (by positivity : 0 ≤ (n:ℝ)^k)).trans_eq
    rw [← exp_nat_mul,pow_add,show (n:ℝ)*(-1/4080051) = -n/4080051 by ring]
    ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
