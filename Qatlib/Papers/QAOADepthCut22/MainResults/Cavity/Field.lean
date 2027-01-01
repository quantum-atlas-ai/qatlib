/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Base
public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Series
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bookkeeping for external fields

A new marked vertex multiplies the current field by a contraction.
The loss of uniformity in the rescaled perturbation is additive.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


open Definitions Message

variable {p : ℕ}

/-- A contractive boundary whose difference from one is bounded
by A after multiplying by n. -/
def controlled (n : ℕ) (A : ℝ) (u : Bits p → ℂ) : Prop :=
  (∀ x, ‖u x‖ ≤ 1) ∧ ∀ x, ‖change n u x‖ ≤ A

theorem difference (n : ℕ) (K : Bits p → Bits p → ℂ) (b : Bits p)
    (u : Bits p → ℂ) (x : Bits p) :
    change n (attach K b u) x = change n u x * K b x + change n (K b) x := by
  simp only [change,attach]
  ring

variable {n : ℕ} {L A : ℝ} {K : Bits p → Bits p → ℂ}

theorem attach_bound {v : Bits p → ℂ} (hv : ∀ x, ‖v x‖ ≤ A) {b : Bits p}
    (hb : ∀ x, ‖K b x‖ ≤ 1) (x : Bits p) : ‖attach K b v x‖ ≤ A := by
  rw [attach,norm_mul]
  simpa only [mul_one] using
    mul_le_mul (hv x) (hb x) (norm_nonneg _) ((norm_nonneg _).trans (hv x))

theorem attach_controlled {u : Bits p → ℂ} (hu : controlled n A u) {b : Bits p}
    (hb : controlled n L (K b)) : controlled n (A+L) (attach K b u) := by
  refine ⟨attach_bound hu.1 hb.1,fun x => ?_⟩
  rw [difference]
  exact (norm_add_le _ _).trans (add_le_add (attach_bound hu.2 hb.1 x) (hb.2 x))

variable (β γ : Fin p → ℝ) (g : ℝ → ℂ)

/-- A uniform bound on all populations of the previous layer. -/
def boundedLayer (n t : ℕ) (B : ℝ) : Prop :=
  ∀ m ≤ n, ∀ A : ℝ, 0 ≤ A → ∀ u, controlled n A u →
    ‖Z β γ g t m u‖ ≤ Real.exp (A * B)

/-- Total absolute weight on one positive level. -/
def mass (t : ℕ) := ∑ x ∈ shell p t, ‖f β x‖

theorem mass_nonneg (t : ℕ) : 0 ≤ mass β t := Finset.sum_nonneg (fun _ _ => norm_nonneg _)

/-- Per-vertex multiplier in the upper layer, before the factorial
and the magnitude of the incoming perturbation are included. -/
def rate (t : ℕ) (L B : ℝ) := Real.exp (L*B) * mass β t

theorem rate_nonneg (t : ℕ) (L B : ℝ) : 0 ≤ rate β t L B :=
  mul_nonneg (Real.exp_pos _).le (mass_nonneg β t)

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
