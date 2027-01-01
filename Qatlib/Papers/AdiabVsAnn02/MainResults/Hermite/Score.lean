/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Weights
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact integral coefficients for both finite-section signs
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}
variable {A B : Sheet}
variable {H : (ℕ → ℝ) → ℝ}

namespace NumberData

variable {P Q : Digits} {A₀ B₀ E₀ : ℤ}

/-- Unnormalized excess of an occupation section after removing all roots. -/
def Digits.score (P : Digits) (E : ℤ) (m p k : ℕ) (f : ℕ → ℝ) :=
  (∑ j ∈ range m, (P.main E j:ℝ)*f (j+2)^2)+
  (∑ j ∈ range p, (leftScale j:ℝ)*P.left j f^2)+
  ∑ j ∈ range k, (P.rightScale j:ℝ)*P.right j f^2

/-- No threshold perturbation is lost by using a common positive integer scale. -/
theorem Digits.score_eq (P : Digits) (E : ℤ) (m p k : ℕ) (hf : Padded f) :
    P.score E m p k f = (den:ℝ)^5*
      (P.sheet.sectionCost m p k (amplitude f)-real E*normSq m (amplitude f)) := by
  have hm := sum_congr (rfl : range m = range m) fun j _ => P.main_eq E f j
  have hl := sum_congr (rfl : range p = range p) fun j _ => P.left_eq hf j
  have hq := sum_congr (rfl : range k = range k) fun j _ => P.right_eq hf j
  rw [score,← hm,← hl,← hq,Sheet.sectionCost]
  simp only [normSq,← mul_sum,sum_sub_distrib]
  ring

/-- Lower sections are certified on all padded input vectors, including
those with arbitrary continuation beyond the finite cutoff. -/
theorem Digits.lower_iff (P : Digits) (E : ℤ) (m : ℕ) (hf : Padded f) :
    0 ≤ P.score E (m+2) (m+1) m f ↔
      real E*normSq (m+2) (amplitude f) ≤ P.sheet.lo m (amplitude f) := by
  rw [score_eq P E _ _ _ hf,mul_nonneg_iff_of_pos_left (pow_pos den_pos _),sub_nonneg]
  rfl

/-- Upper sections include every exterior row of both residuals. -/
theorem Digits.upper_iff (P : Digits) (E : ℤ) (m : ℕ) (hf : Padded f) :
    P.score E m (m+1) (m+2) f ≤ 0 ↔
      P.sheet.hi m (amplitude f) ≤ real E*normSq m (amplitude f) := by
  rw [score_eq P E _ _ _ hf,← neg_nonneg,← mul_neg,
    mul_nonneg_iff_of_pos_left (pow_pos den_pos _),neg_nonneg,sub_nonpos]
  rfl

/-- Every lower section inequality checked in padded coordinates transfers
to the dual spin form on the prescribed hyperplane. -/
theorem Digits.certifies (ht : 0 ≤ P.rateAt E₀ (m+2))
    (hh : ∀ f, Padded f → (q = true → H (amplitude f) = 0) →
      0 ≤ P.score E₀ (m+2) (m+1) m f) : P.sheet.Certifies m q H (real E₀) := by
  refine ⟨tail ht,?_⟩
  intro g hg
  have he := (P.lower_iff E₀ _ (padded_encode g)).mp
    (hh _ (padded_encode g) (by rwa [amplitude_encode]))
  rwa [amplitude_encode] at he

end NumberData

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
