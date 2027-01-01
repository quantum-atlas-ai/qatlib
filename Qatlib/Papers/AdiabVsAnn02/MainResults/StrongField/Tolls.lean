/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Layer
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ChainGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Absorbing the adjacent leaf bonds

The ordinary-bit driver connects consecutive layers by a square-root
factor. Near the target, both neighbors have only a bounded number of
missing leaves. Elsewhere either edge costs at most half the root field.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Matrix Coherent Tunneling BushGap Finset
variable {n : ℕ} {d s : ℝ}

variable {m : ℕ}

/-- Arithmetic-mean bound on the unscaled ordinary-bit coupling. -/
theorem edge_half {w : ℕ} (_hw : w < n) : edge n w ≤ ((n:ℝ)+1)/2 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  linarith only [sq_nonneg ((n:ℝ)-2*w-1)]

/-- Both endpoints of a bond may charge their own layer allowance. -/
theorem edge_toll (hd : 1 ≤ d) (hs : s ≤ 1)
    (hu : drive s^2*n*(m+1:ℝ) ≤ 1/256) (j : Fin (n+1)) (i : Fin n)
    (hj : j.val ≤ i.val+1) : drive s * edge n i.val ≤ toll m d s j := by
  have hp : 0 ≤ drive s := div_nonneg (sub_nonneg.mpr hs) (by norm_num)
  unfold toll
  split
  · rename_i h
    have h₀ : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    have h₁ : (n:ℝ) ≤ i.val+1+m := by exact_mod_cast (show n ≤ i.val+1+m by omega)
    have he : (edge n i.val)^2 ≤ (n:ℝ)*(m+1) := by
      have ho : 0 ≤ (n:ℝ)-i.val := by linarith
      rw [edge,Real.sq_sqrt (by positivity)]
      exact mul_le_mul h₀ (by linarith) ho (by positivity)
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow]
    linarith only [hu,mul_le_mul_of_nonneg_left he (sq_nonneg (drive s))]
  · have hh := le_mul_of_one_le_left (by positivity : 0 ≤ (n:ℝ)+1) hd
    unfold coupling strength
    linarith only [mul_le_mul_of_nonneg_left (edge_half i.isLt) hp,
      mul_le_mul_of_nonneg_left hh hp]

/-- Sum of the two incident leaf contributions is accounted for by
twice the site allowance. No term is lost at the endpoints. -/
theorem transverse_toll (hd : 1 ≤ d) (hs : s ≤ 1)
    (hu : drive s^2*n*(m+1:ℝ) ≤ 1/256) (v : Fin (n+1) → ℝ) :
    (1-s)*mean v (spinSx n) ≤ 2 * ∑ i, toll m d s i * (v i)^2 := by
  let f (i : Fin (n+1)) := toll m d s i * (v i)^2
  have hp (i) : 0 ≤ f i := mul_nonneg (toll_nonneg (zero_le_one.trans hd) hs m i) (sq_nonneg _)
  have h (i : Fin n) :
      (1-s) * (edge n i * v i.castSucc * v i.succ) ≤ f i.castSucc + f i.succ := by
    have h₀ := edge_toll hd hs hu i.castSucc i (by simp)
    have h₁ := edge_toll hd hs hu i.succ i (by simp)
    have he : 0 ≤ drive s * edge n i :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hs) (by norm_num)) (Real.sqrt_nonneg _)
    have hh := mul_nonneg he (sq_nonneg (v i.castSucc-v i.succ))
    unfold f
    rw [show 1-s = 2*drive s by unfold drive; ring]
    linarith only [hh,mul_le_mul_of_nonneg_right h₀ (sq_nonneg (v i.castSucc)),
      mul_le_mul_of_nonneg_right h₁ (sq_nonneg (v i.succ))]
  have h₀ : ∑ i : Fin n, f i.castSucc ≤ ∑ i, f i := by
    rw [Fin.sum_univ_castSucc f]
    exact le_add_of_nonneg_right (hp _)
  have h₁ : ∑ i : Fin n, f i.succ ≤ ∑ i, f i := by
    rw [Fin.sum_univ_succ f]
    exact le_add_of_nonneg_left (hp _)
  rw [Inertia.transverse,mul_sum,two_mul]
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add h₀ h₁

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
