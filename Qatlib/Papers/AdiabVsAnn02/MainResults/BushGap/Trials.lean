/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two physical trial states for the root-field path

Uniform ordinary bits with an off root have zero ordinary-bit driver
energy and cost one. For any lower eigenvalue the diagonal excess at all
nonterminal layers therefore covers the full ordinary-bit field scale.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

/-- Uniform ordinary bits with the root fixed to off. -/
def off (n : ℕ) (z : Site n) := if z.1 = 0 then 0 else state n (Real.pi/2) z.2

/-- This trial state has unit norm. -/
theorem off_unit (n : ℕ) : ∑ z, off n z ^ 2 = 1 := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  simp [off,normalized]

/-- Trial energy including the diagonal part of the transverse root field. -/
theorem off_energy (n : ℕ) (d s : ℝ) :
    mean (off n) (bushHLam n d s) = drive s * strength n d + s := by
  have hx : branch (off n) 0 = 0 := by funext i; simp [branch,off]
  have hy : branch (off n) 1 = state n (Real.pi/2) := by funext i; simp [branch,off]
  have h₀ : mean (0 : Fin (n+1) → ℝ) (unitDriver n) = 0 := by simp [mean]
  rw [bushHLam,mean_add,mean_smul,mean_smul,driver_mean,cost_mean,hx,hy,h₀,
    unit_mean,Real.sin_pi_div_two,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp [off,price,bushCost,normalized,drive]
  ring

/-- Ground energy comparison with the exact normalized trial. -/
theorem ground_upper {v : Site n → ℝ} (hv : Ground (bushHLam n d s) v) :
    mean v (bushHLam n d s) ≤ drive s * strength n d + s :=
  (hv.2 _ (off_unit n)).trans_eq (off_energy n d s)

/-- At every nonterminal site the diagonal exceeds any energy below
the off trial by at least n times the single-bit coupling. -/
theorem surplus_lower (hs : 0 ≤ s) (he : E ≤ drive s * strength n d + s)
    (z : Site n) (hz : z.2.val < n) : drive s * n ≤ surplus d s E z := by
  unfold surplus
  linarith [mul_le_mul_of_nonneg_left (price_one z hz) hs]

/-- The unique zero-cost vertex. -/
def target (n : ℕ) : Site n := (0,Fin.last n)

/-- Exact cost of the final computational target. -/
theorem target_zero (n : ℕ) : price (target n) = 0 := by
  simp [target,price,bushCost]

/-- All other configurations cost at least one. -/
theorem other_price {z : Site n} (h : z ≠ target n) : 1 ≤ price z := by
  rcases z with ⟨a,i⟩
  by_cases hi : i.val < n
  · exact price_one _ hi
  have hh : i = Fin.last n := Fin.ext (by simp; omega)
  have ha : a ≠ 0 := fun he => h (by rw [he,hh]; rfl)
  simp [price,ha,bushCost]

/-- Computational-basis state at the target. -/
def finish (n : ℕ) : Site n → ℝ := Pi.single (target n) 1

/-- The final basis vector has unit norm. -/
theorem finish_unit (n : ℕ) : ∑ i, finish n i ^ 2 = 1 := by
  simp [finish,Pi.single_apply]

/-- The terminal diagonal cost is minimized by this basis vector. -/
theorem finish_ground (n : ℕ) (d : ℝ) : Ground (bushHLam n d 1) (finish n) := by
  rw [show bushHLam n d 1 = bushHP n by simp [bushHLam]]
  refine ⟨finish_unit n,?_⟩
  intro x _
  rw [cost_mean,cost_mean]
  have he : (∑ z, (finish n z)^2 * price z) = 0 := by
    simp [finish,Pi.single_apply,target_zero]
  rw [he]
  exact sum_nonneg fun z _ => mul_nonneg (sq_nonneg _) (price_nonneg z)

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
