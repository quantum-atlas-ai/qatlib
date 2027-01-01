/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LocalPass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pairs of overlapping term occurrences in distinct ordered layers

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

/-- All pairs from one source term into a subsequent list, omitting disjoint terms.
The same label can be used more than once. -/
def row (sites : τ → Finset (Fin N)) (a : τ) : List τ → List (τ × τ)
  | [] => []
  | b :: us => if Disjoint (sites a) (sites b) then row sites a us
      else (a,b) :: row sites a us

/-- Pairs between two blocks, with the first block in the earlier position. -/
def across (sites : τ → Finset (Fin N)) (us vs : List τ) :=
  us.flatMap (fun a => row sites a vs)

/-- The ordered pairs contributing to the signed commutator sum. -/
def edges (sites : τ → Finset (Fin N)) : List (List τ) → List (τ × τ)
  | [] => []
  | us :: gs => across sites us gs.flatten ++ edges sites gs

/-- The support needed to run the pulses associated to a pair. -/
def footprint (sites : τ → Finset (Fin N)) (z : τ × τ) :=
  sites z.1 ∪ sites z.2

/-- Row length is the actual number of overlaps, including repetitions. -/
theorem row_length (sites : τ → Finset (Fin N)) (a : τ) (us : List τ) :
    (row sites a us).length = overlapCount sites a us := by
  induction us with
  | nil => rfl
  | cons b us ih =>
    by_cases h : Disjoint (sites a) (sites b)
    · simp [row, overlapCount, h, ih]
    simp [row, overlapCount, h, ih, Nat.add_comm]

/-- Row enumeration respects concatenation of the target list. -/
theorem row_append (sites : τ → Finset (Fin N)) (a : τ) (us vs : List τ) :
    row sites a (us ++ vs) = row sites a us ++ row sites a vs := by
  induction us with
  | nil => rfl
  | cons b us ih =>
    by_cases h : Disjoint (sites a) (sites b) <;> simp [row, h, ih]

/-- Both labels of a retained pair come from the lists being compared. -/
theorem row_mem {a : τ} {z : τ × τ} (hz : z ∈ row sites a us) :
    z.1 = a ∧ z.2 ∈ us ∧ ¬ Disjoint (sites a) (sites z.2) := by
  induction us with
  | nil => simp [row] at hz
  | cons b us ih =>
    rw [row] at hz
    split at hz
    · obtain ⟨h, h', h''⟩ := ih hz
      exact ⟨h, List.mem_cons_of_mem _ h', h''⟩
    next he =>
      rcases List.mem_cons.mp hz with rfl | h
      · exact ⟨rfl, List.mem_cons_self, he⟩
      obtain ⟨h₁, h₂, h₃⟩ := ih h
      exact ⟨h₁, List.mem_cons_of_mem _ h₂, h₃⟩

/-- The ordered list has no endpoints outside the original decomposition. -/
theorem endpoints {z : τ × τ} (hz : z ∈ edges sites gs) :
    z.1 ∈ gs.flatten ∧ z.2 ∈ gs.flatten := by
  induction gs with
  | nil => simp [edges] at hz
  | cons us gs ih =>
    rw [edges] at hz
    rw [List.flatten_cons]
    rcases List.mem_append.mp hz with h | h
    · obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
      have h' := row_mem h
      exact ⟨List.mem_append.mpr (.inl (h'.1.symm ▸ ha)), List.mem_append.mpr (.inr h'.2.1)⟩
    exact ⟨List.mem_append.mpr (.inr (ih h).1), List.mem_append.mpr (.inr (ih h).2)⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule
