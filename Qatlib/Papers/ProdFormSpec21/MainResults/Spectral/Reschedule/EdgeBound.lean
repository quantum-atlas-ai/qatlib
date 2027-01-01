/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Total incident cost of the retained ordered pairs

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

variable {D N k d w m n L : ℕ} {τ υ : Type*}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {xs ys zs : List (Matrix (Fin D) (Fin D) ℂ)}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs hs : List (List τ)}
variable {ps : List (τ × τ)} {bs : List (List (τ × τ))}
variable {t ε gap δ J C : ℝ}

/-- Splitting the sources gives two rectangles with the same targets. -/
theorem split_source (sites : τ → Finset (Fin N)) (f : τ → ℝ) (us vs ws : List τ) :
    charge sites f (us ++ vs) ws = charge sites f us ws + charge sites f vs ws := by
  simp only [charge, List.map_append, List.sum_append]

/-- Splitting the targets gives two rectangles with the same sources. -/
theorem split_target (sites : τ → Finset (Fin N)) (f : τ → ℝ) (us vs ws : List τ) :
    charge sites f us (vs ++ ws) = charge sites f us vs + charge sites f us ws := by
  simp only [charge, overlap_append, Nat.cast_add, add_mul, List.sum_map_add]

/-- Nonnegative costs give a nonnegative charge even when labels repeat. -/
theorem charge_nonneg (sites : τ → Finset (Fin N)) {f : τ → ℝ} (hf : ∀ a, 0 ≤ f a)
    (us vs : List τ) : 0 ≤ charge sites f us vs := by
  induction us with
  | nil => exact le_rfl
  | cons a us ih =>
    change 0 ≤ (overlapCount sites a vs : ℝ) * f a + charge sites f us vs
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf a)) ih

/-- Each ordered pair consumes a cost at both endpoints. The two directions
are distinct terms in the rectangular comparison, even for equal labels. -/
theorem rectangle (sites : τ → Finset (Fin N)) {f : τ → ℝ} (hf : ∀ a, 0 ≤ f a)
    (gs : List (List τ)) :
    ((edges sites gs).map fun p => f p.1 + f p.2).sum ≤
      charge sites f gs.flatten gs.flatten := by
  induction gs with
  | nil => exact le_rfl
  | cons us gs ih =>
    rw [edges, List.map_append, List.sum_append, List.sum_map_add, first_total, second_total,
      List.flatten_cons, split_source, split_target, split_target]
    linarith only [ih, charge_nonneg sites hf us us]

/-- At most kd overlaps per term suffice to control all the pair costs.
The charge can be a local indicator or an arbitrary nonnegative real weight. -/
theorem edges_bound {f : τ → ℝ} (hf : ∀ a, 0 ≤ f a)
    (hk : ∀ a ∈ gs.flatten, (sites a).card ≤ k)
    (hd : ∀ j, incidence sites j gs.flatten ≤ d) :
    ((edges sites gs).map fun p => f p.1 + f p.2).sum ≤
      ((k:ℝ)*d) * (gs.flatten.map f).sum := by
  refine (rectangle sites hf gs).trans ?_
  have aux (us : List τ) (hs : ∀ a ∈ us, (sites a).card ≤ k) :
      charge sites f us gs.flatten ≤ ((k:ℝ)*d) * (us.map f).sum := by
    induction us with
    | nil => simp [charge]
    | cons a us ih =>
      have he : (overlapCount sites a gs.flatten:ℝ) ≤ (k:ℝ)*d := by
        exact_mod_cast overlap_bound (hs a List.mem_cons_self) hd
      rw [List.map_cons, List.sum_cons, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right he (hf a))
        (ih (fun b hb => hs b (List.mem_cons_of_mem _ hb)))
  exact aux _ hk

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule
