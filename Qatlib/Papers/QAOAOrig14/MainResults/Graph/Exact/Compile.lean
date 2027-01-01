/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Template
public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Width
public import Mathlib.Algebra.Polynomial.OfFn

@[expose] public section

/-!
# Compilation into a finite dense array of integer pairs
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open Polynomial
open scoped Classical
variable {K ι : Type} {t : ι → Record (Counts K)}

/-- One integer program for each coefficient of each univariate test
of each coordinate. Include every power up to the symbolic degree
so that degree drops need no special case. -/
abbrev Slot (t : ι → Record (Counts K)) :=
  Σ i : ι, Σ j : Fin (t i).1, Fin (((t i).2.1 j).natDegree + 1)

/-- One symbolic coefficient as a rational polynomial in the counts. -/
def entry (t : ι → Record (Counts K)) (s : Slot t) : Counts K :=
  ((t s.1).2.1 s.2.1).coeff s.2.2.val

/-- A collection of integer expressions with fixed denominators. -/
abbrev Machine (t : ι → Record (Counts K)) := Slot t → Arithmetic K × ℕ

/-- Meaning of a stored coefficient pair. No reduction to lowest
terms is required for the output integer data. -/
def ratio (p : ℤ × ℕ) : ℚ := (p.1 : ℚ)/p.2

/-- Fill the coefficient array using integer evaluations alone.
The second output counts integer additions and multiplications. -/
def produce [Fintype ι] (m : Machine t) (w : K → ℕ) :
    (Slot t → ℤ × ℕ) × ℕ :=
  (fun s => ((Arithmetic.run w (m s).1).1,(m s).2),
    ∑ s, (Arithmetic.run w (m s).1).2)

/-- Read the resulting array of integer pairs as rational univariate
polynomials and retain the original Boolean tables. -/
def interpret (t : ι → Record (Counts K)) (out : Slot t → ℤ × ℕ)
    (i : ι) : Record ℚ :=
  ⟨(t i).1,(fun j => ofFn (((t i).2.1 j).natDegree + 1)
    (fun k => ratio (out ⟨i,j,k⟩))),(t i).2.2⟩

/-- Correctness for every count vector, including specializations
where any subset of the test polynomials vanishes identically. -/
def Compiles (t : ι → Record (Counts K)) (m : Machine t) : Prop :=
  ∀ s, 0 < (m s).2 ∧ ∀ w,
    ((Arithmetic.run w (m s).1).1 : ℚ)/(m s).2 = countsMap w (entry t s)

/-- Each finite symbolic template can be realized by a fixed
integer program, with only positive constant denominators. -/
theorem compile_exists (t : ι → Record (Counts K)) : ∃ m, Compiles t m := by
  choose e d he using fun s : Slot t => Arithmetic.compilation (entry t s)
  exact ⟨fun s => (e s,d s),he⟩

/-- The integer outputs have exactly the specified rational semantics.
Every power above the fixed array length remains zero. -/
theorem compiled_output [Fintype ι] {m : Machine t} (h : Compiles t m)
    (w : K → ℕ) (i : ι) :
    interpret t (produce m w).1 i = specialize (countsMap w) (t i) := by
  unfold interpret specialize
  congr 2
  funext j
  ext d
  by_cases hd : d < ((t i).2.1 j).natDegree+1
  · rw [ofFn_coeff_eq_val_of_lt _ hd,coeff_map]
    exact (h ⟨i,j,⟨d,hd⟩⟩).2 w
  rw [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hd),coeff_map,
    coeff_eq_zero_of_natDegree_lt (by omega),map_zero]

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
