/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Propagation of all oscillator moments through either canonical axis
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


/-- Commuting the harmonic energy with either axis only
exchanges the two axes, with a fixed scalar coefficient. -/
theorem Relation.energy (h : Relation x p) :
    ad (energy x p) x = (-2*Complex.I) • p ∧
    ad (energy x p) p = (2*Complex.I) • x := by
  have hx (A : Operator D) : ad (A*A) A = 0 := by
    rw [reverse_ad,derivation,self_ad,zero_mul,mul_zero,add_zero,neg_zero]
  have hp : ad (x*x) p = (2*Complex.I) • x := by
    rw [left_product,h,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,← add_smul,two_mul]
  rw [Anharmonic.energy,left_add,left_add,hx,hx,zero_add,add_zero,hp,h.kinetic]
  exact ⟨rfl,rfl⟩

/-- One step of the energy recurrence for either axis. -/
theorem axis_step {H X P : Operator D} {c : ℂ} {j : ℕ}
    (hc : ad H X = c • P)
    (h₁ : Bound E (n+4+2+4*j) (H^j*(X*(H*A))))
    (h₂ : Bound E (n+2+4*j) (H^j*(P*A))) :
    Bound E (n+2+4*(j+1)) (H^(j+1)*(X*A)) := by
  have he : H*X = X*H + c • P := by
    rw [← hc]
    change H*X = X*H + (H*X-X*H)
    abel
  rw [pow_succ,mul_assoc,← mul_assoc H X A,he,add_mul,smul_mul_assoc,
    mul_assoc X H A,mul_add (H^j),mul_smul_comm]
  exact .add (h₁.relax (by omega)) ((h₂.scale c).relax (by omega))

/-- Moment towers propagate through position and momentum
without invoking individual eigenvectors at the new energy.
This handles an arbitrary superposition with the same constants. -/
theorem Tower.axes (h : Tower E (energy x p) n A)
    (hc : Relation x p) (hx : Skew (Complex.I • x)) (hp : Skew (Complex.I • p)) :
    Tower E (energy x p) (n+2) (x*A) ∧ Tower E (energy x p) (n+2) (p*A) := by
  have hi (j : ℕ) :
      Bound E (n+2+4*j) ((energy x p)^j*(x*A)) ∧
      Bound E (n+2+4*j) ((energy x p)^j*(p*A)) := by
    induction j generalizing A n with
    | zero =>
      simp only [pow_zero,one_mul,mul_zero,add_zero]
      exact ⟨h.axis fun v => (le_add_of_nonneg_right (sq_nonneg _)).trans (energy_form hx hp v),
        h.axis fun v => (le_add_of_nonneg_left (sq_nonneg _)).trans (energy_form hx hp v)⟩
    | succ j ih =>
      exact ⟨axis_step hc.energy.1 (ih h.shift).1 (ih h).2,
        axis_step hc.energy.2 (ih h.shift).2 (ih h).1⟩
  exact ⟨fun j => (hi j).1,fun j => (hi j).2⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
