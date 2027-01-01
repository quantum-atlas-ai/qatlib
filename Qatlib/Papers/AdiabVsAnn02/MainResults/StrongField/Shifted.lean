/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Balanced
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact shifted excitation energy with a bounded local error
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Finset Coherent Real

variable {n j : ℕ} {d s : ℝ}

namespace Frame
variable (F : Frame d s)

/-- Sum of all nonnegative terms in the chosen weighted splitting. -/
def price (n : ℕ) (x y : ℕ → ℝ) :=
  lowerSum n F.down x y + raiseSum n F.up x y

/-- Ground energy reference after the weighted shift. -/
def shifted (n : ℕ) (x y : ℕ → ℝ) := F.energy n x y+F.L*F.u*normSq n x y

/-- Mixed error coefficient left after the constant shift. -/
def errorX := 2*F.L*F.u*F.β + F.tailX

/-- Excited-root diagonal error coefficient left after the constant shift. -/
def errorY := F.L*F.u*F.β^2+F.N/2+F.R*F.t-F.tailY-F.L*F.u

/-- The local error vanishes exactly for vectors with the root
in its selected state. -/
def err (x y : ℝ) := F.errorX*x*y + F.errorY*y^2

/-- Exact shifted expression in the finite symmetric sector. -/
theorem price_eq (n : ℕ) (x y : ℕ → ℝ) :
    F.price n x y = F.shifted n x y + ∑ j ∈ range (n+1), F.err (x j) (y j) := by
  have h₁ : F.up = triple (F.L*F.u) (F.R*F.t) (F.L*F.u*F.β^2+F.N/2)
      (F.L*F.u*F.β) F.k (F.k*F.β) := by
    funext U V W
    rw [F.up_eq,triple]
    ring
  have h₂ : F.down = triple (F.L-F.L*F.u) (F.R-F.R*F.t)
      (F.L+F.R+F.f-(F.L*F.u*F.β^2+F.N/2)) (F.b-F.L*F.u*F.β) F.k (F.e-F.k*F.β) := by
    funext U V W
    have he := F.squares U V W
    rw [h₁,triple,gram] at he
    unfold triple
    linarith only [he]
  rw [price,h₁,h₂,F.merge,shifted,normSq,mass,mass,← sum_add_distrib,mul_sum,
    add_assoc (F.energy n x y),← sum_add_distrib]
  apply congrArg (F.energy n x y + ·)
  refine sum_congr rfl fun j _ => ?_
  unfold residue layerPart correction err errorX errorY
  ring

/-- Weighted sum is nonnegative without any normalization hypothesis. -/
theorem price_nonneg (n : ℕ) (x y : ℕ → ℝ) : 0 ≤ F.price n x y := by
  have h₁ := F.N_pos
  have h₂ := F.L_pos
  have h₃ := F.R_pos
  have h₄ := F.t_pos
  unfold price lowerSum raiseSum lowerAt raiseAt down up
  exact add_nonneg (sum_nonneg fun _ _ => by positivity) (sum_nonneg fun _ _ => by positivity)

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
