/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Pinned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Potential localization by the moving reference form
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
variable {X Y : Shape} {x y₀ : Site n → ℝ}

/-- All ordered-pair contributions have nonnegative sign for a positive
reference vector and nonpositive off-diagonal entries. -/
theorem term_nonneg {A : Matrix (Site n) (Site n) ℝ}
    (ha : OffNonpos A) (hx : ∀ z, 0 < x z) (z w : Site n) :
    0 ≤ formTerm A x y₀ z w := by
  by_cases he : z = w
  · simp [formTerm,he]
  exact mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr (ha z w he))
    (hx z).le) (hx w).le) (sq_nonneg _)

/-- The corrected row potential is a lower bound on the physical quadratic form. -/
theorem potential_floor (hs : s < 1) (y : Site n → ℝ) :
    ∑ z, y z^2*site n z.2 s z.1 ≤ mean y (bushHLam n 1 s) := by
  let f := fun z : Site n => site n z.2 s z.1
  let A := bushHLam n 1 s-Matrix.diagonal f
  let x := trial n s (fun _ => 1)
  have hx (z : Site n) : 0 < x z := mul_pos (axis_pos n z.2 hs z.1) zero_lt_one
  have ha : A.IsHermitian := (bushHLam_isHermitian n 1 s).sub (Matrix.isHermitian_diagonal _)
  have ho : OffNonpos A := by
    intro z w hz
    unfold A
    rw [Matrix.sub_apply,Matrix.diagonal_apply_ne _ hz,sub_zero]
    exact off_sign n zero_le_one hs.le z w hz
  have he : A *ᵥ x = (0:ℝ) • x := by
    rw [zero_smul]
    unfold A x
    rw [sub_mulVec,reference_action n hs,sub_eq_zero]
    funext z
    rw [mulVec_diagonal]
  have hu : 0 ≤ ∑ z, ∑ w, formTerm A x y z w :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => term_nonneg ho hx _ _
  rw [ground_form ha hx he,zero_mul,sub_zero] at hu
  have hh : mean y A = mean y (bushHLam n 1 s)-mean y (Matrix.diagonal f) := by
    simp only [mean,A,sub_mulVec,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [hh,mean_diag] at hu
  change ∑ z, y z^2*f z ≤ _
  linarith only [hu]

/-- Excess below a prescribed energy threshold at a physical vertex. -/
def gain (n : ℕ) (s r : ℝ) (Y : Shape) (z : Site n) :=
  (r-site n z.2 s z.1)*(Critical.restrict n Y z)^2

/-- A unit trial below the threshold forces a positive total gain. -/
theorem Pin.total (h : Pin n s X Y j) (δ : ℝ) :
    δ-2*bushGapAt n s ≤
      ∑ z, gain n s (energy n s X+δ) Y z := by
  simp only [gain,sub_mul,sum_sub_distrib,← mul_sum,h.unit,mul_one]
  have he := potential_floor h.band.path.time.2 (Critical.restrict n Y)
  simp only [mul_comm (site n _ s _)]
  change _ ≤ _ - ∑ z, (Critical.restrict n Y z)^2*site n z.2 s z.1
  have hl := h.low
  unfold energy at *
  linarith only [he,hl]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
