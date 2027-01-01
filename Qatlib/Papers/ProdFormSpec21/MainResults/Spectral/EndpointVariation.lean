/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.DiscretizationMetric
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ShortFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform relative error when endpoint separation and duration vary together
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Set Filter
open scoped Topology
variable {K K₁ K₂ P₁ R₁ A₁ U₁ : ℝ → Matrix (Fin D) (Fin D) ℂ} {η : ℝ → ℝ}


/-- Relative form of the discretization hypothesis with explicit
nonzero denominator and a factor tending to zero along the mesh. -/
def RelativeControl (A B P Q : Matrix (Fin D) (Fin D) ℂ) (M : ℕ) :=
  0 < adiabaticError A P Q ∧
    |adiabaticError B P Q-adiabaticError A P Q| ≤ adiabaticError A P Q / M

/-- The explicit relative estimate is stronger than the finite
condition used for Proposition 1. -/
theorem RelativeControl.discretized (h : RelativeControl A B P Q M) (hm : 0 < M) :
    Discretized A B P Q := by
  have hh : (1:ℝ) ≤ M := by exact_mod_cast hm
  exact h.2.trans (div_le_self h.1.le hh)

/-- If the endpoint lines are far enough apart compared to the
evolution duration, the relative error is uniformly controlled
even in a family where the endpoint separation may tend to zero. -/
theorem duration_relative (h : ControlledPath K) (hu : Propagates K U₁ t)
    (ht : 0 < t) (hm : 0 < M) (hp : ‖P‖ ≤ 1) (hx : 32*t ≤ ‖P-Q‖) :
    RelativeControl (U₁ 1) (sampled K t M) P Q M := by
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hh := (abs_le.mp (endpoint_distortion (hu.unitary h.1 h₁)
    (unitaryGroup (Fin D) ℂ).one_mem hp Q)).2
  rw [show adiabaticError 1 P Q = ‖P-Q‖ by simp [adiabaticError]] at hh
  have hl : 24*t ≤ adiabaticError (U₁ 1) P Q := by
    linarith only [hx,hh,short_distance h hu ht.le]
  have hv : sampled K t M ∈ unitaryGroup (Fin D) ℂ :=
    sweep_unitary fun _ _ => hamiltonianEvolution_unitary (h.1 _) _
  refine ⟨lt_of_lt_of_le (by positivity) hl,?_⟩
  refine (endpoint_distortion (hu.unitary h.1 h₁) hv hp Q).trans
    ((mul_le_mul_of_nonneg_left (full_discretization h hu ht.le hm) (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [hl]) (by positivity)

/-- A physical propagator with the stronger relative error bound
exists for every controlled path at short duration. -/
theorem relative_flow (h : ControlledPath K) (ht : 0 < t) (h' : t ≤ 1/256)
    (hm : 0 < M) (hp : ‖P‖ ≤ 1) (hx : 32*t ≤ ‖P-Q‖) :
    ∃ U, Propagates K U t ∧ RelativeControl (U 1) (sampled K t M) P Q M := by
  obtain ⟨U,hU⟩ := h.propagator ht.le h'
  exact ⟨U,hU,duration_relative h hU ht hm hp hx⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
