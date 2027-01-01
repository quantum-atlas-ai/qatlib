/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Right
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Layerwise lower bound close to the final point of Eq. (49)

Write κ for the root coupling. A large number of missing ordinary bits
makes its entire kinetic penalty available, up to a constant loss. In
the last few layers the small ordinary-bit edges suffice.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Matrix Coherent Tunneling BushGap Finset
variable {n : ℕ} {d s : ℝ}

/-- Root coupling of the actual driver. -/
def coupling (n : ℕ) (d s : ℝ) := drive s * strength n d

/-- Cost of one incident ordinary-bit edge at layer i. -/
def toll (m : ℕ) (d s : ℝ) (i : Fin (n+1)) :=
  if n ≤ i.val+m then (1/16:ℝ) else coupling n d s / 2

/-- Diagonal energy of one root pair, omitting the common ordinary-bit shift. -/
def localCost (d s : ℝ) (i : Fin (n+1)) (x y : ℝ) :=
  coupling n d s * (x-y)^2 + s*(((n:ℝ)-i.val)*x^2+y^2)

/-- Nonnegative root coupling on the physical path. -/
theorem coupling_nonneg (n : ℕ) (hd : 0 ≤ d) (hs : s ≤ 1) :
    0 ≤ coupling n d s :=
  mul_nonneg (div_nonneg (sub_nonneg.mpr hs) (by norm_num)) (by unfold strength; positivity)

/-- Every toll is nonnegative. -/
theorem toll_nonneg (hd : 0 ≤ d) (hs : s ≤ 1) (m : ℕ) (i : Fin (n+1)) :
    0 ≤ toll m d s i := by
  unfold toll
  split
  · norm_num
  · exact div_nonneg (coupling_nonneg _ hd hs) (by norm_num)

/-- One local inequality covers the near and far regimes. The only
boundary condition comes from orthogonality to the target string. -/
theorem local_lower {m : ℕ} (hd : 0 ≤ d) (hs : s ∈ Set.Icc (1/2:ℝ) 1)
    (hm : 16 * coupling n d s ^ 2 ≤ m) (i : Fin (n+1)) (x y : ℝ) (hx : i.val = n → x = 0) :
    (s-1/8+2*toll m d s i)*(x^2+y^2) ≤ localCost d s i x y := by
  have hp := coupling_nonneg n hd hs.2
  unfold localCost toll
  split
  · have hl : x^2 ≤ ((n:ℝ)-i.val)*x^2 := by
      rcases (Nat.le_of_lt_succ i.isLt).eq_or_lt with h|h
      · simp [hx h]
      have ht : (i.val:ℝ)+1 ≤ n := by exact_mod_cast h
      exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ s by linarith [hs.1]),
      mul_nonneg hp (sq_nonneg (x-y))]
  · rename_i h
    have he : (i.val:ℝ)+m+1 ≤ n := by exact_mod_cast (show i.val+m+1 ≤ n by omega)
    have h₀ : 8*coupling n d s^2 ≤ s*((n:ℝ)-i.val-1) := by
      have hh : 0 ≤ (n:ℝ)-i.val-1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      linarith only [he,hm,mul_le_mul_of_nonneg_right hs.1 hh]
    linarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg x),
      sq_nonneg (8*coupling n d s*x-y),sq_nonneg x]

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
