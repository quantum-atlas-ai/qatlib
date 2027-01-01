/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Cost
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Canonical operators and the ordered pair convention on page 4
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {M : ℕ} {x p : Fin M → Operator D}


/-- The canonical commutation relations for the physical
coordinates x and momenta p on a single inner product domain. -/
structure Canonical (x p : Fin M → Operator D) : Prop where
  /-- The positions are symmetric on the common domain. -/
  position : ∀ i, Skew (Complex.I • x i)
  /-- The momenta are symmetric on the common domain. -/
  momentum : ∀ i, Skew (Complex.I • p i)
  /-- Distinct position coordinates commute. -/
  xx : ∀ i j, ad (x i) (x j) = 0
  /-- Distinct momentum coordinates commute. -/
  pp : ∀ i j, ad (p i) (p j) = 0
  /-- A position and its conjugate momentum give the central
  scalar i. Different modes have zero bracket. -/
  xp : ∀ i j, ad (x i) (p j) = if i = j then Complex.I • (1 : Operator D) else 0

/-- The physical skew generator of a single squared coordinate
or squared momentum with coefficient one half. -/
def square (Q : Operator D) := (-Complex.I/2) • (Q*Q)

/-- The quadratic sum in one direction over all modes. -/
def diagonalPart (x : Fin M → Operator D) := ∑ i, square (x i)

/-- The square in the normalized collective direction. -/
def collective (x : Fin M → Operator D) := (M:ℝ)⁻¹ • square (∑ i, x i)

/-- The orthogonal complement to the collective direction,
still expressed in the original coordinates. -/
def relative (x : Fin M → Operator D) := diagonalPart x - collective x

/-- One ordered cross product. Diagonal pairs contribute zero. -/
def pairTerm (x : Fin M → Operator D) (i j : Fin M) : Operator D :=
  if i = j then 0 else x i * x j

/-- The printed sum over ordered unequal pairs. -/
def interaction (x : Fin M → Operator D) := ∑ i, ∑ j, pairTerm x i j

/-- The sum that includes each unordered pair only once. -/
def unordered (x : Fin M → Operator D) :=
  ∑ i, ∑ j, if i < j then x i * x j else 0

/-- The page 4 Hamiltonian with the pair-counting coefficient
shown explicitly. The printed ordered sum uses κ=1. -/
def hamiltonian (x p : Fin M → Operator D) (κ : ℝ) :=
  (1/2:ℂ) • (∑ i, (p i*p i + x i*x i)) - κ • interaction x

/-- The generator in the evolution exponential. -/
def target (x p : Fin M → Operator D) (κ : ℝ) := -Complex.I • hamiltonian x p κ

/-- Exactly the primitive generators in the coupled example.
The common nonzero cross coefficient is absorbed into real time. -/
def primitive (x p : Fin M → Operator D) : Set (Operator D) :=
  {A | (∃ i, A = square (x i)) ∨ (∃ i, A = square (p i)) ∨
    ∃ i j, i ≠ j ∧ A = Complex.I • (x i*x j)}

/-- Each allowed single direction generates a physical group that
preserves D and realizes its strong derivative at zero. There is
no condition here on the total evolution. -/
def Available (S : Set (Operator D)) :=
  ∀ A ∈ S, ∃ g : Flow D, g.gen = A

/-- Members of the primitive set have unit cost at every signed time. -/
theorem Available.unit {S : Set (Operator D)} (h : Available S)
    {A : Operator D} (ha : A ∈ S) : Builds S 1 A := by
  obtain ⟨g,rfl⟩ := h _ ha
  exact unit_cost g ha

/-- The ordered pair sum is exactly twice the unordered one
for commuting position coordinates. -/
theorem Canonical.pair_count (h : Canonical x p) :
    interaction x = unordered x + unordered x := by
  let f := fun i j => if i < j then x i * x j else 0
  have he (i j : Fin M) : pairTerm x i j = f i j + f j i := by
    rcases lt_trichotomy i j with hh|rfl|hh
    · simp [pairTerm,f,hh,hh.ne,hh.not_gt]
    · simp [pairTerm,f]
    have hc : x i*x j = x j*x i := sub_eq_zero.mp (h.xx i j)
    simp [pairTerm,f,hh,hh.ne',hh.not_gt,hc]
  unfold interaction
  simp only [he,Finset.sum_add_distrib]
  exact congrArg ((∑ i, ∑ j, f i j) + ·) Finset.sum_comm

/-- With coefficient one half the same model is precisely the
Hamiltonian counting each unordered interaction once. -/
theorem Canonical.once (h : Canonical x p) :
    hamiltonian x p (1/2) = (1/2:ℂ) • (∑ i, (p i*p i + x i*x i)) - unordered x := by
  rw [hamiltonian,h.pair_count,← two_smul ℝ (unordered x),← mul_smul,
    show (1/2:ℝ)*2 = 1 by norm_num,one_smul]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
