/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Upward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The centered quadratic form on the two excitation chains

The extra root in the n+1 multiplier and the unit penalty on the off
branch give an order-one correction. Both terms remain in the exact
finite-dimensional identity.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Finset Coherent Real

variable {n j : ℕ} {d s : ℝ}

/-- Total squared norm of the two chains. -/
def normSq (n : ℕ) (x y : ℕ → ℝ) := mass n x+mass n y

namespace Frame

variable (F : Frame d s)

/-- Correction to the root diagonal from the extra copy of the
driver and the unit problem cost. -/
def tailY := (1-s)*d*F.h-s*F.Q

/-- The corresponding coefficient with the sign outside the mixed term. -/
def tailX := (1-s)*d*F.Q+s*F.h

/-- Centered order-one root form at any leaf level. -/
def correction (x y : ℝ) := F.tailY*y^2-F.tailX*x*y

/-- Full contribution of a single excitation level to the centered energy. -/
def diag (n j : ℕ) (x y : ℝ) := F.L*j*(x^2+y^2)+F.R*n*y^2+
  F.f*j*y^2+2*F.b*j*x*y+F.correction x y

/-- Transverse contribution at one neighboring pair of levels. -/
def pair (n j : ℕ) (x y a b : ℝ) :=
  2*edge n j*(F.e*y*b+F.k*(x*b+a*y))

/-- Centered energy of the two chains, without normalizing the vector. -/
def energy (n : ℕ) (x y : ℕ → ℝ) :=
  (∑ j ∈ range (n+1), F.diag n j (x j) (y j)) +
  ∑ j ∈ range n, F.pair n j (x j) (y j) (x (j+1)) (y (j+1))

/-- The order-one excess produced by choosing the indicated upward
diagonal coefficients. -/
def residue (a b c l x y : ℝ) :=
  layerPart a c l x y + b*y^2 - F.correction x y

/-- Any two branches whose diagonal and edge coefficients add up to
the Gram coefficients reproduce the exact centered energy, with an
explicit local correction for the upward shift. -/
theorem merge (n : ℕ) (x y : ℕ → ℝ) (a b c l e : ℝ) :
    lowerSum n (triple (F.L-a) (F.R-b) (F.L+F.R+F.f-c) (F.b-l) F.k (F.e-e)) x y +
    raiseSum n (triple a b c l F.k e) x y =
      F.energy n x y + ∑ j ∈ range (n+1), F.residue a b c l (x j) (y j) := by
  rw [lower_expand,raise_expand,energy,add_add_add_comm,← sum_add_distrib,← sum_add_distrib,
    add_right_comm (∑ j ∈ range (n+1), F.diag n j (x j) (y j)),← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    unfold diag residue layerPart
    ring
  · refine sum_congr rfl fun j _ => ?_
    unfold pair
    ring

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
