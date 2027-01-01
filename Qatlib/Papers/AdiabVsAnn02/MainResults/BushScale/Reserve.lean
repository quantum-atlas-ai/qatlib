/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Allowance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separating all layers below full ordinary weight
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

/-- For a layer with at least two false bits, the square-root bound
uses at most one third of the excess diagonal potential. -/
theorem small_allowance (hs : 1/2 ≤ s) (hd : δ ∈ Set.Icc (0:ℝ) (1/16))
    (hk : 2 ≤ a) : 3*(δ*√(a+1)) ≤ s*(a-1) := by
  have he : √(a+1) ≤ 2*(a-1) := by
    apply sqrt_le_iff.mpr
    exact ⟨by linarith,by linarith only [sq_nonneg (a-2),hk]⟩
  have hh : 0 ≤ a-1 := by linarith
  linarith only [mul_le_mul_of_nonneg_left he hd.1,
    mul_le_mul_of_nonneg_right hd.2 hh,mul_le_mul_of_nonneg_right hs hh,hh]

/-- If the coupling bound is competitive with twice the square-root
bound, the cross term can instead be charged to the costly root state. -/
theorem distant_cost (hs : 1/2 ≤ s) (hd : δ ∈ Set.Icc (0:ℝ) (1/16))
    (hk : 2 ≤ a) (hb : 0 ≤ b) (he : b ≤ 2*(δ*√(a+1))) (x y : ℝ) :
    2*b*x*y ≤ s*(a-1)*x^2+2*δ*y^2 := by
  have ht : 0 < s*(a-1) := mul_pos (by linarith) (by linarith)
  have hh := pow_le_pow_left₀ hb he 2
  rw [mul_pow,mul_pow,sq_sqrt (by linarith : 0 ≤ a+1)] at hh
  have h₁ : 4*δ^2*(a+1) ≤ δ*(a-1) := by
    have h₂ := mul_le_mul_of_nonneg_right hd.2
      (mul_nonneg hd.1 (show 0 ≤ a+1 by linarith))
    linarith only [h₂,mul_le_mul_of_nonneg_left hk hd.1,hd.1]
  have h₂ : b^2 ≤ 2*δ*(s*(a-1)) := by
    linarith only [hh,h₁,mul_le_mul_of_nonneg_right hs
      (mul_nonneg hd.1 (show 0 ≤ a-1 by linarith))]
  apply le_of_mul_le_mul_left _ ht
  linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg y),sq_nonneg (s*(a-1)*x-b*y)]

/-- The local Hamiltonian pays both ordinary-spin allowances and retains
at least the one-clause energy, up to twice the width. -/
theorem pair_reserve (hs : 1/2 ≤ s) (hd : δ ∈ Set.Icc (0:ℝ) (1/16))
    (hk : a = 1 ∨ 2 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    (s-2*δ+min b (δ*√(a+1)))*(x^2+y^2) ≤ b*(x-y)^2+s*(a*x^2+y^2) := by
  have hm := add_nonneg (sq_nonneg x) (sq_nonneg y)
  rcases hk with rfl|hk
  · have he : √((1:ℝ)+1) ≤ 2 := by rw [sqrt_le_iff];norm_num
    have hh := (min_le_right b _).trans (mul_le_mul_of_nonneg_left he hd.1)
    linarith only [mul_le_mul_of_nonneg_right hh hm,mul_nonneg hb (sq_nonneg (x-y))]
  rcases le_total b (2*(δ*√(a+1))) with he|he
  · linarith only [distant_cost hs hd hk hb he x y,mul_nonneg hd.1 (sq_nonneg x),
      mul_le_mul_of_nonneg_right (min_le_left b (δ*√(a+1))) hm]
  have hp : 0 ≤ δ*√(a+1) := mul_nonneg hd.1 (sqrt_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right (min_le_right b (δ*√(a+1))) hm,
    mul_nonneg hd.1 hm,mul_le_mul_of_nonneg_right he (sq_nonneg (x-y)),
    mul_nonneg hp (sq_nonneg (2*x-y)),
    mul_le_mul_of_nonneg_right (small_allowance hs hd hk) (sq_nonneg x)]

/-- Uniform reserve on every nonfinal physical weight layer. -/
theorem reserve (hs : s ∈ Set.Icc (1/2:ℝ) 1) (hd : residual n s ≤ 1/16)
    (j : Fin (n+1)) (hj : j.val < n) (x y : ℝ) :
    (s-2*residual n s+allowance s j)*(x^2+y^2) ≤ localCost 1 s j x y := by
  have ha : (n:ℝ)-j.val = 1 ∨ 2 ≤ (n:ℝ)-j.val := by
    rcases (show j.val+1 ≤ n from hj).eq_or_lt with he|he
    · left
      have hh : (j.val:ℝ)+1 = n := by exact_mod_cast he
      linarith
    right
    have hh : (j.val:ℝ)+2 ≤ n := by exact_mod_cast (show j.val+2 ≤ n from he)
    linarith
  exact pair_reserve hs.1 ⟨residual_nonneg n hs.2,hd⟩ ha
    (coupling_nonneg n zero_le_one hs.2) x y

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
