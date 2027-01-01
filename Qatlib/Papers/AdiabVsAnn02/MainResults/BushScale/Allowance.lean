/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A layerwise bound for the remaining transverse field

Near the all-true ordinary register a small square-root bound applies.
In distant layers the arithmetic-mean bound is better. The minimum of the
two gives one comparison for every residual root coupling.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}

open StrongField (coupling localCost coupling_nonneg form edge_half)
variable {x y c : ℝ} {f v : Site n → ℝ} {z₀ : Fin (n+1)}
  {A B D E F G H : ℕ → ℝ}

/-- Width of the terminal layer in units of a single spin. -/
def residual (n : ℕ) (s : ℝ) := (1-s)*√(N n)

/-- Combined bound assigned to the two ordinary edges at a layer. -/
def allowance (s : ℝ) (j : Fin (n+1)) :=
  min (coupling n 1 s) (residual n s*√((n:ℝ)-j.val+1))

/-- The finite-width parameter is nonnegative on the physical path. -/
theorem residual_nonneg (n : ℕ) (hs : s ≤ 1) : 0 ≤ residual n s :=
  mul_nonneg (sub_nonneg.mpr hs) (sqrt_nonneg _)

/-- Both bounds in the minimum are nonnegative. -/
theorem allowance_nonneg (hs : s ≤ 1) (j : Fin (n+1)) : 0 ≤ allowance s j :=
  le_min (coupling_nonneg n zero_le_one hs)
    (mul_nonneg (residual_nonneg n hs) (sqrt_nonneg _))

/-- Each end of an ordinary edge has a sufficient allowance. -/
theorem edge_allowance (hs : s ≤ 1) (j : Fin (n+1)) (i : Fin n)
    (hj : j.val ≤ i.val+1) : (1-s)*edge n i ≤ allowance s j := by
  have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  have hh : (j.val:ℝ) ≤ i.val+1 := by exact_mod_cast hj
  have hn : 0 ≤ (n:ℝ)-i := by linarith only [hi]
  apply le_min
  · have he := mul_le_mul_of_nonneg_left (edge_half i.isLt) (sub_nonneg.mpr hs)
    unfold coupling strength drive
    linarith only [he]
  rw [residual,mul_assoc,← sqrt_mul (size_pos n).le]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs)
  apply sqrt_le_sqrt
  exact mul_le_mul (by unfold N;linarith only [hi]) (by linarith only [hh]) hn (size_pos n).le

/-- The total ordinary-spin interaction is controlled by the allowances
weighted by actual probability mass. -/
theorem transverse_allowance (hs : s ≤ 1) (v : Fin (n+1) → ℝ) :
    (1-s)*mean v (spinSx n) ≤ ∑ j, allowance s j*(v j)^2 := by
  let f (j : Fin (n+1)) := allowance s j*(v j)^2
  have hp j : 0 ≤ f j := mul_nonneg (allowance_nonneg hs j) (sq_nonneg _)
  have h (i : Fin n) : 2*((1-s)*(edge n i*v i.castSucc*v i.succ)) ≤
      f i.castSucc+f i.succ := by
    have hu := edge_allowance hs i.castSucc i (by simp)
    have hv := edge_allowance hs i.succ i (by simp)
    have he : 0 ≤ (1-s)*edge n i := mul_nonneg (sub_nonneg.mpr hs) (sqrt_nonneg _)
    unfold f
    linarith only [mul_nonneg he (sq_nonneg (v i.castSucc-v i.succ)),
      mul_le_mul_of_nonneg_right hu (sq_nonneg (v i.castSucc)),
      mul_le_mul_of_nonneg_right hv (sq_nonneg (v i.succ))]
  have hu : ∑ i : Fin n, f i.castSucc ≤ ∑ i, f i := by
    rw [Fin.sum_univ_castSucc f]
    exact le_add_of_nonneg_right (hp _)
  have hv : ∑ i : Fin n, f i.succ ≤ ∑ i, f i := by
    rw [Fin.sum_univ_succ f]
    exact le_add_of_nonneg_left (hp _)
  have hh := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib,← mul_sum,← mul_sum,← Inertia.transverse] at hh
  change _ ≤ ∑ i, f i
  linarith only [hu,hv,hh]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
