/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Growth
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Occupation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Energy towers on scale-indexed families of inputs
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


/-- The operator X²+P² is twice the harmonic oscillator
Hamiltonian in the canonical normalization of the paper. -/
def energy (x p : Operator D) := x*x + p*p

/-- Bound every energy moment of the image under A. Applying
one more power of the energy costs four degrees in the scale. -/
def Tower (E : ℝ → Set D) (H : Operator D) (n : ℕ) (A : Operator D) :=
  ∀ j : ℕ, Bound E (n+4*j) (H^j*A)

variable {H : Operator D}

/-- Every tower includes its order-zero estimate. -/
theorem Tower.bound (h : Tower E H n A) : Bound E n A := by
  simpa using h 0

/-- Increasing the assigned weight preserves the tower. -/
theorem Tower.relax (h : Tower E H n A) (hle : n ≤ m) : Tower E H m A :=
  fun j => (h j).relax (by omega)

/-- Multiplication by the oscillator energy shifts the tower
by one level. -/
theorem Tower.shift (h : Tower E H n A) : Tower E H (n+4) (H*A) := by
  intro j
  rw [← mul_assoc,← pow_succ,show n+4+4*j = n+4*(j+1) by omega]
  exact h (j+1)

/-- The zero polynomial has a zero moment tower. -/
theorem Tower.zero (E : ℝ → Set D) (H : Operator D) (n : ℕ) : Tower E H n 0 := by
  intro j
  rw [mul_zero]
  exact .zero _ _

/-- Equal-weight towers are closed under addition. -/
theorem Tower.add (ha : Tower E H n A) (hb : Tower E H n B) : Tower E H n (A+B) := by
  intro j
  rw [mul_add]
  exact (ha j).add (hb j)

/-- A constant complex factor leaves the weight unchanged. -/
theorem Tower.scale (h : Tower E H n A) (c : ℂ) : Tower E H n (c • A) := by
  intro j
  rw [mul_smul_comm]
  exact (h j).scale _

/-- Basic energy inequality for the common domain. -/
theorem energy_form (hx : Skew (Complex.I • x)) (hp : Skew (Complex.I • p)) (v : D) :
    ‖x v‖^2 + ‖p v‖^2 ≤ ‖v‖*‖energy x p v‖ := by
  have hh := re_inner_le_norm (𝕜 := ℂ) v (energy x p v)
  have he : RCLike.re (inner ℂ v (energy x p v)) = ‖x v‖^2+‖p v‖^2 := by
    rw [energy,LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,
      inner_add_right,map_add,symmetry hx,symmetry hp,inner_self_eq_norm_sq,inner_self_eq_norm_sq]
  exact he.symm.trans_le hh

/-- A coordinate gains only two degrees, by pairing adjacent
energy norms before taking a square root. -/
theorem Tower.axis (h : Tower E H n A) (hh : ∀ v : D, ‖B v‖^2 ≤ ‖v‖*‖H v‖) :
    Bound E (n+2) (B*A) := by
  obtain ⟨C,hC,h₁⟩ := h.bound
  obtain ⟨K,hK,h₂⟩ := h.shift.bound
  refine ⟨Real.sqrt (C*K),by positivity,fun s hs v hv => ?_⟩
  have hs₀ := zero_le_one.trans hs
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  refine (hh _).trans ((mul_le_mul (h₁ s hs v hv) (h₂ s hs v hv)
    (norm_nonneg _) (by positivity)).trans_eq ?_)
  rw [mul_mul_mul_comm,← pow_add,← pow_mul,show n+(n+4) = (n+2)*2 by omega]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
