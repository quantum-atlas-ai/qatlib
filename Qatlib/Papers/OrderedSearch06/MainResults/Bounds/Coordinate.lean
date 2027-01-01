/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Bounds.Cut
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Change of the inverse-distance progress measure in one workspace coordinate
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Bounds

open Finset
open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open scoped Real

variable {n k : ℕ} {ι : Type*}

open General

/-- Pairwise correlation with the reciprocal of a positive threshold gap. -/
def term (i j : Fin n) (x y : ℂ) : ℝ :=
  if i < j then (star x * y).re / (j.val-(i.val:ℝ)) else 0

/-- The contribution of one coordinate to the progress measure. -/
def piece (u : Fin n → ℂ) := ∑ i, ∑ j, term i j (u i) (u j)

/-- The input-independent phase cancels from every pair. -/
theorem fixed_phase {s : ℂ} (hs : ‖s‖ = 1) (u : Fin n → ℂ) :
    piece (fun j => s * u j) = piece u := by
  have he (x y : ℂ) : star (s*x) * (s*y) = star x * y := by
    rw [star_mul,mul_assoc,← mul_assoc (star s),phase_star hs,one_mul]
  simp only [piece,term,he]

/-- A pair can lose overlap only when exactly one input is above the
query address. Each such loss is bounded by twice the product of norms. -/
theorem straddles (i j a : Fin n) (x y : ℂ) :
    term i j x y - term i j (sign a i*x) (sign a j*y) ≤
      2 * (if i ≤ a ∧ a < j then ‖x‖*‖y‖ / (j.val-(i.val:ℝ)) else 0) := by
  by_cases hij : i < j
  · by_cases hi : i ≤ a
    · by_cases hj : a < j
      · have hpos : 0 < (j.val:ℝ)-i.val := sub_pos.mpr (by exact_mod_cast Fin.lt_def.mp hij)
        have he : (star x * y).re ≤ ‖x‖*‖y‖ :=
          (Complex.re_le_norm _).trans_eq (by rw [norm_mul,norm_star])
        simp only [term,hij,ite_true,sign,ite_eq_right (not_lt.mpr hi),hj,one_mul,
          neg_one_mul,mul_neg,Complex.neg_re,neg_div,sub_neg_eq_add,hi,and_self]
        linarith only [div_le_div_of_nonneg_right he hpos.le]
      · simp [term,sign,not_lt.mpr hi,hj]
    · have hia := lt_of_not_ge hi
      have hja := lt_trans hia hij
      simp [term,sign,hi,hia,hja]
  · have he : ¬(i ≤ a ∧ a < j) := fun h => hij (lt_of_le_of_lt h.1 h.2)
    simp [term,hij,he]

/-- The loss from an individual workspace coordinate is bounded solely
by its total mass across all promised inputs. -/
theorem one_coordinate (a : Fin n) {s : ℂ} (hs : ‖s‖ = 1) (u : Fin n → ℂ) :
    piece u - piece (fun j => s * sign a j * u j) ≤ π * ∑ j, ‖u j‖^2 := by
  simp_rw [mul_assoc s]
  rw [fixed_phase hs]
  refine le_trans ?_ (cut_bound a (fun i => ‖u i‖))
  rw [piece,piece,← sum_sub_distrib,cut,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib,mul_sum]
  exact sum_le_sum fun j _ => straddles i j a (u i) (u j)

end Qatlib.Papers.OrderedSearch06.MainResults.Bounds
