/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Commuting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial bounds from conserved even energy moments
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {x p A B : Operator D} {q n m : ℕ}
variable {E : ℝ → Set D} {s u : ℝ} {g : Flow D}


namespace EvenPower
variable {d l : ℕ}


/-- Induction hypothesis on all strictly lower weights.
The number of energy moments is unrestricted and can be
chosen afresh at every step. -/
def Lower (E : ℝ → Set D) (x p : Operator D) (d n : ℕ) :=
  ∀ ⦃a : ℕ⦄, a < n → ∀ ⦃Y : Operator D⦄, Weighted x p (2*d) a Y →
    Moment E x p d a Y

/-- The energy commutator loses two degrees compared with
the desired left factor, so both premises are available. -/
theorem Lower.axes (h : Lower E x p d (2*d+n)) (hd : 0 < d)
    (hc : Relation x p) (hx : Skew (Complex.I • x)) (hp : Skew (Complex.I • p))
    (ha : Weighted x p (2*d) n A) :
    Moment E x p d (2*d+n) (p*A) ∧ Moment E x p d (2*d+n) (x^d*A) :=
  (h (by omega) ha).axes (h (by omega) (energy_bracket hc hd ha)) hx hp

/-- Pure powers above d are reduced by d. Below d the
endpoint interpolation uses only the conserved input moments. -/
theorem EnergyClass.power (h : EnergyClass E x p d) (hd : 0 < d)
    (hc : Relation x p) (hx : Skew (Complex.I • x)) (hp : Skew (Complex.I • p))
    (hi : Lower E x p d (2*l)) : Moment E x p d (2*l) (x^l) := by
  rcases le_total l d with hl|hl
  · exact h.low hx hp hl
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [mul_add] at hi
  rw [mul_add,pow_add]
  exact (hi.axes hd hc hx hp (.position_pow a)).2

/-- The lower-weight hypothesis controls all ordered
polynomials of the current weight. -/
theorem Ordered.control (h : Ordered x p (2*d) n A)
    (he : EnergyClass E x p d) (hd : 0 < d)
    (hc : Relation x p) (hx : Skew (Complex.I • x)) (hp : Skew (Complex.I • p))
    (hi : Lower E x p d n) : Moment E x p d n A := by
  induction h with
  | zero =>
    intro j
    rw [zero_mul]
    exact .zero _ _
  | power _ => exact he.power hd hc hx hp hi
  | momentum hy _ => exact (hi.axes hd hc hx hp hy.weighted).1
  | add _ _ ih jh => exact (ih hi).add (jh hi)
  | scale c _ ih => exact (ih hi).scale c
  | relax hn _ ih => exact (ih fun _ ha _ hy => hi (ha.trans_le hn) hy).relax hn

/-- All Weyl polynomials have their assigned growth on any
class with the corresponding even energy moments. No harmonic
cutoff along the evolved trajectory is used here. -/
theorem EnergyClass.moments (h : EnergyClass E x p d) (hd : 0 < d)
    (hc : Relation x p) (hx : Skew (Complex.I • x)) (hp : Skew (Complex.I • p))
    (ha : Weighted x p (2*d) n A) : Moment E x p d n A := by
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    exact (order hc ha).control h hd hc hx hp (fun a h₀ _ hy => ih a h₀ hy)

/-- The full input condition needed for the recursive defect
estimate follows from conserved energy moments alone. -/
theorem EnergyClass.control (h : EnergyClass E x p d) (hd : 0 < d)
    (hc : Relation x p) (hx : Skew (Complex.I • x)) (hp : Skew (Complex.I • p)) :
    ControlledClass x p (2*d) E := by
  intro n Y hy _
  simpa using h.moments hd hc hx hp hy 0

end EvenPower

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
