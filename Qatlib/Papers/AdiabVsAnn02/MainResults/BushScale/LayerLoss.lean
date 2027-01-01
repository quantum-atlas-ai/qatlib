/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.LastTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform energy cost for missing the last layer or its root direction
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

/-- Squared norm in a single weight layer. -/
def rowMass (v : Site n → ℝ) (j : Fin (n+1)) := v (0,j)^2 + v (1,j)^2

/-- The norm is the sum of both root contributions over every layer. -/
theorem row_sum (v : Site n → ℝ) : ∑ j, rowMass v j = ∑ z, v z^2 := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_two,← sum_add_distrib]
  rfl

/-- The last layer is penalized only for its component transverse to
the preferred direction. Every other layer pays its entire squared norm. -/
def rowLoss (s : ℝ) (v : Site n → ℝ) (j : Fin (n+1)) :=
  if j = Fin.last n then (v (1,j)-turnRatio s (driverScale n s)*v (0,j))^2 else rowMass v j

/-- Pointwise quadratic lower bound after paying for all incident edges. -/
theorem layer_floor (hs : s ∈ Set.Icc (1/2:ℝ) 1) (hd : residual n s ≤ 1/16)
    (v : Site n → ℝ) (j : Fin (n+1)) :
    (lowest s (driverScale n s)-2*residual n s)*rowMass v j+
        1/4*rowLoss s v j + allowance s j*rowMass v j ≤
      localCost 1 s j (v (0,j)) (v (1,j)) := by
  have hp : 0 < s := by linarith only [hs.1]
  have hm : 0 ≤ rowMass v j := add_nonneg (sq_nonneg _) (sq_nonneg _)
  by_cases hj : j = Fin.last n
  · subst j
    have ha : allowance s (Fin.last n) ≤ residual n s := by
      simp [allowance]
    have hh : 1/4 ≤ (s+pairGap s (driverScale n s))/2 :=
      by linarith only [hs.1,longitudinal_le s (driverScale n s)]
    rw [pair_square n hp,rowLoss,ite_eq_left rfl]
    unfold rowMass at *
    linarith only [mul_le_mul_of_nonneg_right ha hm,mul_nonneg (residual_nonneg n hs.2) hm,
      mul_le_mul_of_nonneg_right hh
        (sq_nonneg (v (1,Fin.last n)-turnRatio s (driverScale n s)*v (0,Fin.last n)))]
  have hv : j.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt)
    (fun e => hj (Fin.ext e))
  have hh : lowest s (driverScale n s) + 1/4 ≤ s :=
    by linarith only [lowest_le s (driverScale n s),hs.1]
  rw [rowLoss,ite_eq_right hj]
  refine le_trans ?_ (reserve hs hd j hv (v (0,j)) (v (1,j)))
  unfold rowMass at *
  linarith only [mul_le_mul_of_nonneg_right hh hm]

/-- The complete quadratic form includes the cost of the row losses,
up to the vanishing error from the terminal width. -/
theorem floor_with_loss (hs : s ∈ Set.Icc (1/2:ℝ) 1) (hd : residual n s ≤ 1/16)
    (hv : ∑ z, v z^2 = 1) :
    drive s*n+lowest s (driverScale n s)-2*residual n s+
      1/4*(∑ j, rowLoss s v j) ≤ mean v (bushHLam n 1 s) := by
  have ht : (1-s)*(mean (branch v 0) (spinSx n) + mean (branch v 1) (spinSx n)) ≤
      ∑ j, allowance s j*rowMass v j := by
    rw [mul_add]
    refine (add_le_add (transverse_allowance hs.2 _) (transverse_allowance hs.2 _)).trans_eq ?_
    simp only [rowMass,branch,mul_add,sum_add_distrib]
  have he := sum_le_sum (s := univ) fun i _ => layer_floor hs hd v i
  simp only [sum_add_distrib,← mul_sum,row_sum,hv,mul_one] at he
  rw [form,hv]
  linarith only [ht,he]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
