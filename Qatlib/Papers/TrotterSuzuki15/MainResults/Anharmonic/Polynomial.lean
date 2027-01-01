/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Higher
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite polynomial observables on oscillator moment classes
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


/-- Arbitrary polynomial words, including sums of monomials
with different numbers of factors, preserve the energy tower
at their assigned weight. -/
theorem Weighted.tower (h : Weighted x p q n A) (hc : Relation x p) (hq : 2 ≤ q)
    (hx : Skew (Complex.I • x)) (hp : Skew (Complex.I • p))
    (hb : Tower E (energy x p) m B) : Tower E (energy x p) (m+n) (A*B) := by
  induction h generalizing m B with
  | zero => rw [zero_mul]; exact .zero _ _ _
  | one => rw [one_mul,add_zero]; exact hb
  | pos => exact (hb.axes hc hx hp).1
  | mom => exact (hb.axes hc hx hp).2.relax (by omega)
  | add _ _ ih jh =>
    rw [add_mul]
    exact (ih hb).add (jh hb)
  | scale c _ ih =>
    rw [smul_mul_assoc]
    exact (ih hb).scale c
  | mul _ _ ih jh =>
    rw [mul_assoc]
    exact (ih (jh hb)).relax (by omega)
  | relax _ _ ih => exact (ih hb).relax (by omega)

/-- It suffices to bound the oscillator moments of the input
itself to obtain every weighted polynomial estimate. -/
theorem Tower.control (h : Tower E (energy x p) 0 1)
    (hc : Relation x p) (hq : 2 ≤ q)
    (hx : Skew (Complex.I • x)) (hp : Skew (Complex.I • p)) :
    ControlledClass x p q E := by
  intro n Y hy _
  simpa only [mul_one,zero_add] using (hy.tower hc hq hx hp h).bound

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
