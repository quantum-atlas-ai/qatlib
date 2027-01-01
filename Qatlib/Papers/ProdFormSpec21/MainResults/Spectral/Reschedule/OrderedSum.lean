/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule.Algebra
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule.Pairs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact signed coefficient of the ordered overlap list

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

/-- The commutator contributed by one overlapping ordered pair. -/
def value (op : τ → Matrix (Fin D) (Fin D) ℂ) (z : τ × τ) :=
  pfComm (op z.1) (op z.2)

/-- A single row accounts for a commutator against the full later sum.
All discarded summands commute with the chosen operator. -/
theorem row_value {a : τ}
    (h : ∀ b ∈ vs, Disjoint (sites a) (sites b) → Commute (op a) (op b)) :
    ((row sites a vs).map (value op)).sum = pfComm (op a) (vs.map op).sum := by
  induction vs with
  | nil => simp [row, pfComm]
  | cons b vs ih =>
    have ht := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    rw [row, List.map_cons, List.sum_cons]
    split
    next hd =>
      rw [ht]
      have hc := (h b List.mem_cons_self hd).eq
      simp only [pfComm, mul_add, add_mul, hc]
      abel
    · rw [List.map_cons, List.sum_cons, ht]
      simp only [value, pfComm, mul_add, add_mul]
      abel

/-- Commutator between the sums of any two blocks. -/
theorem across_value
    (h : ∀ a ∈ us, ∀ b ∈ vs, Disjoint (sites a) (sites b) → Commute (op a) (op b)) :
    ((across sites us vs).map (value op)).sum =
      pfComm (us.map op).sum (vs.map op).sum := by
  induction us with
  | nil => simp [across, pfComm]
  | cons a us ih =>
    have ht := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    change ((row sites a vs ++ across sites us vs).map (value op)).sum = _
    rw [List.map_append, List.sum_append, row_value (h a List.mem_cons_self), ht,
      List.map_cons, List.sum_cons]
    simp only [pfComm, add_mul, mul_add]
    abel

/-- For any grouping into layers, the signed sum agrees exactly with the
one from the prescribed product. The terms within a layer may fail to commute. -/
theorem ordered_sum (h : Supported op sites gs.flatten) :
    ((edges sites gs).map (value op)).sum = leading (labelledLayers op gs) := by
  induction gs with
  | nil => rfl
  | cons us gs ih =>
    rw [List.flatten_cons] at h
    have ht (a : τ) (ha : a ∈ gs.flatten) : a ∈ us ++ gs.flatten :=
      List.mem_append.mpr (.inr ha)
    have hh : Supported op sites gs.flatten :=
      ⟨fun a ha => h.1 a (ht a ha), fun a ha b hb => h.2 a (ht a ha) b (ht b hb)⟩
    rw [edges, List.map_append, List.sum_append, ih hh, labelled_cons, leading, labelled_sum]
    rw [across_value (fun a ha b hb => h.2 a (List.mem_append.mpr (.inl ha)) b (ht b hb))]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule
