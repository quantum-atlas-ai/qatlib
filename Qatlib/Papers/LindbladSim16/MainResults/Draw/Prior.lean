/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Draw.Proposal

@[expose] public section

/-!
# Count weights cancel the ordering multiplicity
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Draw

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small vacant support support_card count_support)

variable {X Y : Type} {k r h m q D : ℕ}
variable [DecidableEq X] {z : X} {p : Fin k → Fin r × X}

/-- Unnormalized count weight. The freely chosen factor F accounts
for any residual dependence on the occupied count. -/
def prior (s : ℝ) (F : ℕ → ℝ) (k : ℕ) :=
  F k * s^k/k.factorial

variable [Fintype X] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
  (hr : 0 < r) (F : ℕ → ℝ) (x : Small z r h)

open scoped Classical

include hr hw

theorem scaled_product :
    ((r:ℝ) * ∑ a, w a) ^ (support x).card * likelihood (slot r z w) x =
      ∏ i ∈ support x, w (x.val i) := by
  rw [←Finset.prod_const,likelihood,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => scale_slot hr z hw _ _

/-- Independent fixed-size records, on discarding collisions and blank
letters in the active prefix, have exactly the desired density. -/
theorem weighted :
    (∑ s : Sample X r h, if keep z s ∧ output z s = x then
      base (slot r z w) (prior (r * ∑ a, w a) F) s else 0) =
      F (support x).card * ∏ i ∈ support x, w (x.val i) := by
  rw [grouped _ (slot_total hr z w),prior,←scaled_product hw hr x]
  let k := (support x).card
  have hk : (k.factorial:ℝ) ≠ 0 := by positivity
  rw [←mul_assoc,div_mul_cancel₀ _ hk,mul_assoc]

/-- A scalar normalization of the count prior rescales all accepted
word probabilities by the same factor. -/
theorem weighted_div (c : ℝ) :
    (∑ s : Sample X r h, if keep z s ∧ output z s = x then
      base (slot r z w) (fun k => prior (r * ∑ a, w a) F k / c) s else 0) =
      (F (support x).card * ∏ i ∈ support x, w (x.val i)) / c := by
  rw [←weighted hw hr F x,Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [base,ite_div,zero_div,div_mul_eq_mul_div]

end Qatlib.Papers.LindbladSim16.MainResults.Draw
