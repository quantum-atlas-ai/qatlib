/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Positive even potentials and energy-form estimates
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


/-- Twice the Hamiltonian when the potential has even degree 2d. -/
def ham (x p : Operator D) (d : ℕ) := p*p + x^(2*d)

/-- The two terms enter as positive forms. The energy norm
controls momentum and exactly half the potential power. -/
theorem positive_form (hx : Skew (Complex.I • x)) (hp : Skew (Complex.I • p))
    (d : ℕ) (v : D) : ‖p v‖^2 + ‖(x^d) v‖^2 ≤ ‖v‖*‖ham x p d v‖ := by
  have he : RCLike.re (inner ℂ v (ham x p d v)) = ‖p v‖^2 + ‖(x^d) v‖^2 := by
    rw [ham,two_mul,pow_add,LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,
      inner_add_right,map_add,symmetry hp,symmetric_power hx,inner_self_eq_norm_sq,
      inner_self_eq_norm_sq]
  exact he.symm.trans_le (re_inner_le_norm (𝕜 := ℂ) _ _)

/-- The square root of a pair of growth estimates, evaluated
via the energy form. -/
theorem axis_bound {H : Operator D} (h₁ : Bound E n A) (h₂ : Bound E (n+4*d) (H*A))
    (hh : ∀ v : D, ‖B v‖^2 ≤ ‖v‖*‖H v‖) :
    Bound E (n+2*d) (B*A) := by
  obtain ⟨C,hC,h₁⟩ := h₁
  obtain ⟨K,hK,h₂⟩ := h₂
  refine ⟨Real.sqrt (C*K),by positivity,fun s hs v hv => ?_⟩
  have hs₀ := zero_le_one.trans hs
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  refine (hh _).trans ((mul_le_mul (h₁ s hs v hv) (h₂ s hs v hv)
    (norm_nonneg _) (by positivity)).trans_eq ?_)
  rw [mul_mul_mul_comm,← pow_add,← pow_mul,show n+(n+4*d) = (n+2*d)*2 by omega]

/-- Weighted bounds after taking any fixed number of energy
powers of the input. Images of A need not have a cutoff. -/
def Moment (E : ℝ → Set D) (x p : Operator D) (d n : ℕ) (A : Operator D) :=
  ∀ j : ℕ, Bound E (n+4*d*j) (A*ham x p d^j)

/-- Enlarging a moment weight preserves the estimate. -/
theorem Moment.relax (h : Moment E x p d n A) (hn : n ≤ m) : Moment E x p d m A :=
  fun j => (h j).relax (by omega)

/-- Moments add at fixed weight. -/
theorem Moment.add (h : Moment E x p d n A) (h' : Moment E x p d n B) :
    Moment E x p d n (A+B) := by
  intro j
  rw [add_mul]
  exact (h j).add (h' j)

/-- Constant multiples preserve moment weight. -/
theorem Moment.scale (h : Moment E x p d n A) (c : ℂ) :
    Moment E x p d n (c • A) := by
  intro j
  rw [smul_mul_assoc]
  exact (h j).scale _

/-- All input energy powers have their natural weights. -/
def EnergyClass (E : ℝ → Set D) (x p : Operator D) (d : ℕ) :=
  ∀ j : ℕ, Bound E (4*d*j) (ham x p d^j)

/-- At the input the half-power of the potential inherits
degree 2d from adjacent conserved-energy moments. -/
theorem EnergyClass.half (h : EnergyClass E x p d)
    (hx : Skew (Complex.I • x)) (hp : Skew (Complex.I • p)) :
    Moment E x p d (2*d) (x^d) := by
  intro j
  have hs := h (j+1)
  rw [Nat.mul_succ,pow_succ'] at hs
  rw [add_comm]
  exact axis_bound (h j) hs fun v =>
    (le_add_of_nonneg_left (sq_nonneg _)).trans (positive_form hx hp _ v)

end EvenPower

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
