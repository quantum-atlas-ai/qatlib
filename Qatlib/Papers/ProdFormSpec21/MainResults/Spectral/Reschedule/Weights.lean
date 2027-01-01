/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact site weights of the two opposite half passes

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

/-- The total strength is the sum of the individual site charges. -/
theorem strength_eq (op : τ → Matrix (Fin D) (Fin D) ℂ)
    (sites : τ → Finset (Fin N)) (j : Fin N) (us : List τ) :
    strength op sites j us = (us.map fun a => contribution op sites a j).sum := by
  induction us with
  | nil => rfl
  | cons a us ih => rw [strength, ih, List.map_cons, List.sum_cons]

/-- A row with a common multiplier costs its absolute value times the original
site charge. Negative pulses have a positive cost. -/
theorem tap_weight (op : τ → Matrix (Fin D) (Fin D) ℂ) (sites : τ → Finset (Fin N))
    (j : Fin N) (p : υ → τ) (c : ℝ) (l : List υ) :
    strength (pulse op) (area sites) j (taps p c l) =
      |c| * (l.map fun a => contribution op sites (p a) j).sum := by
  induction l with
  | nil => simp [taps, strength]
  | cons a l ih =>
    change contribution (pulse op) (area sites) (p a, c) j +
      strength (pulse op) (area sites) j (taps p c l) = _
    rw [ih, List.map_cons, List.sum_cons, mul_add]
    by_cases h : j ∈ sites (p a) <;> simp [contribution, area, pulse, h, norm_smul]

/-- Reversing the rows leaves their total weight unchanged. -/
theorem reverse_weight (op : τ → Matrix (Fin D) (Fin D) ℂ) (sites : τ → Finset (Fin N))
    (j : Fin N) (gs : List (List τ)) :
    strength op sites j gs.reverse.flatten = strength op sites j gs.flatten := by
  induction gs with
  | nil => rfl
  | cons us gs ih =>
    simp only [List.reverse_cons, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, strength_append, ih]
    rw [add_comm]

/-- One half pass costs precisely half the input strength. -/
theorem half_weight (op : τ → Matrix (Fin D) (Fin D) ℂ) (sites : τ → Finset (Fin N))
    (j : Fin N) (gs : List (List τ)) :
    strength (pulse op) (area sites) j (halfPass gs).flatten =
      (1/2:ℝ) * strength op sites j gs.flatten := by
  induction gs with
  | nil => simp [halfPass, strength]
  | cons us gs ih =>
    change strength _ _ _ (taps id (1/2) us ++ (halfPass gs).flatten) = _
    rw [List.flatten_cons, strength_append, strength_append, ih, tap_weight, mul_add,
      abs_of_pos (by norm_num : (0:ℝ) < 1/2), strength_eq op sites j us]
    rfl

/-- The two half passes together use exactly the input strength. -/
theorem mirror_weight (op : τ → Matrix (Fin D) (Fin D) ℂ) (sites : τ → Finset (Fin N))
    (j : Fin N) (gs : List (List τ)) :
    strength (pulse op) (area sites) j (mirror gs).flatten = strength op sites j gs.flatten := by
  rw [mirror, List.flatten_append, strength_append, reverse_weight, half_weight]
  ring

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule
