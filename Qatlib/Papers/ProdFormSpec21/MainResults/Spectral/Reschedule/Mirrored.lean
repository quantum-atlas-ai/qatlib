/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule.Pulses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Hamiltonian and quadratic coefficient of the opposite half passes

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

/-- Concatenation preserves every layer boundary of the two schedules. -/
theorem layer_append (op : τ → Matrix (Fin D) (Fin D) ℂ) (gs hs : List (List τ)) :
    labelledLayers op (gs ++ hs) = labelledLayers op gs ++ labelledLayers op hs := by
  induction gs with
  | nil => rfl
  | cons us gs ih => rw [List.cons_append, labelled_cons, labelled_cons, ih, List.cons_append]

/-- Reversing a list of rounds reverses its list of layer Hamiltonians. -/
theorem layer_reverse (op : τ → Matrix (Fin D) (Fin D) ℂ) (gs : List (List τ)) :
    labelledLayers op gs.reverse = (labelledLayers op gs).reverse := by
  induction gs with
  | nil => rfl
  | cons us gs ih =>
    rw [List.reverse_cons, layer_append, ih, labelled_cons op us gs, List.reverse_cons]
    rfl

/-- The forward pass has half the total generator. -/
theorem half_sum (op : τ → Matrix (Fin D) (Fin D) ℂ) (gs : List (List τ)) :
    (labelledLayers (pulse op) (halfPass gs)).sum =
      (1/2:ℝ) • (labelledLayers op gs).sum := by
  induction gs with
  | nil => simp [halfPass, labelled_sum]
  | cons us gs ih =>
    change (labelledLayers (pulse op) (taps id (1/2) us :: halfPass gs)).sum = _
    rw [labelled_cons, labelled_cons, List.sum_cons, List.sum_cons, ih, tap_sum, smul_add]
    rfl

/-- The symmetric part has the same total Hamiltonian as the original term list. -/
theorem mirror_sum (op : τ → Matrix (Fin D) (Fin D) ℂ) (gs : List (List τ)) :
    (labelledLayers (pulse op) (mirror gs)).sum = (gs.flatten.map op).sum := by
  rw [mirror, layer_append, List.sum_append, layer_reverse, List.sum_reverse, half_sum,
    ← add_smul, show (1/2:ℝ) + 1/2 = 1 by norm_num, one_smul, labelled_sum]

/-- The symmetric part makes no contribution to the signed commutator sum. -/
theorem mirror_leading (op : τ → Matrix (Fin D) (Fin D) ℂ) (gs : List (List τ)) :
    leading (labelledLayers (pulse op) (mirror gs)) = 0 := by
  rw [mirror, layer_append, layer_reverse, symmetric_leading]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule
