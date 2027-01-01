/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The symplectic form and symmetrically ordered quadratic observables
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {M : ℕ} {x p : Fin M → Operator D}

/-- Position and momentum indices, in that order. -/
abbrev Axis (M : ℕ) := Fin M ⊕ Fin M

/-- An ordered pair of phase space coordinates. Redundancy
under exchange is harmless for bounding the structure factors. -/
abbrev Pair (M : ℕ) := Axis M × Axis M

/-- The list of canonical observables on the common domain. -/
def observable (x p : Fin M → Operator D) : Axis M → Operator D := Sum.elim x p

/-- Entries of the canonical symplectic form, with the position
before its conjugate momentum carrying a positive sign. -/
def omega : Axis M → Axis M → ℝ
  | .inl _, .inl _ => 0
  | .inr _, .inr _ => 0
  | .inl i, .inr j => if i = j then 1 else 0
  | .inr i, .inl j => if j = i then -1 else 0

/-- Every entry is zero or a unit with sign. -/
theorem omega_bound (a b : Axis M) : |omega a b| ≤ 1 := by
  cases a <;> cases b <;> simp only [omega] <;> (try split_ifs) <;> norm_num

/-- Canonical generators are symmetric as operators on the
common domain, even when not bounded in the ambient norm. -/
theorem symmetry {A : Operator D} (h : Skew (Complex.I • A)) (u v : D) :
    inner ℂ u (A v) = inner ℂ (A u) v := by
  apply mul_left_cancel₀ Complex.I_ne_zero
  simpa only [LinearMap.smul_apply,inner_smul_left,inner_smul_right,Complex.conj_I,
    neg_mul,neg_neg] using h u v

/-- Every canonical coordinate satisfies the symmetry pairing. -/
theorem observable_symmetric (h : Canonical x p) (a : Axis M) (u v : D) :
    inner ℂ u (observable x p a v) = inner ℂ (observable x p a u) v := by
  cases a with
  | inl i => exact symmetry (h.position i) u v
  | inr i => exact symmetry (h.momentum i) u v

/-- The full matrix of canonical commutators. -/
theorem canonical_form (h : Canonical x p) (a b : Axis M) :
    ad (observable x p a) (observable x p b) =
      (Complex.I * (omega a b : ℂ)) • (1 : Operator D) := by
  rcases a with i|i <;> rcases b with j|j
  · simp [observable,omega,h.xx]
  · by_cases he : i = j <;> simp [observable,omega,h.xp,he]
  · rw [reverse_ad]
    by_cases he : j = i <;> simp [observable,omega,h.xp,he]
  simp [observable,omega,h.pp]

/-- Multiplication by −i after symmetric ordering. This convention
includes the trace correction for coincident position and momentum. -/
def quadratic (x p : Fin M → Operator D) (a b : Axis M) : Operator D :=
  (-Complex.I/2) • (observable x p a * observable x p b +
    observable x p b * observable x p a)

/-- Interchanging the two indices leaves the ordered generator unchanged. -/
theorem quadratic_swap (x p : Fin M → Operator D) (a b : Axis M) :
    quadratic x p a b = quadratic x p b a := by rw [quadratic,quadratic,add_comm]

/-- The skew pairing follows from symmetry of the canonical
variables and symmetric ordering of the two products. -/
theorem quadratic_skew (h : Canonical x p) (a b : Axis M) :
    Skew (quadratic x p a b) := by
  intro u v
  simp only [quadratic,LinearMap.smul_apply,LinearMap.add_apply,Module.End.mul_apply,
    inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,
    map_div₀,map_neg,Complex.conj_I,neg_neg,map_ofNat]
  rw [observable_symmetric h a,observable_symmetric h b,
    observable_symmetric h b,observable_symmetric h a]
  ring

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
