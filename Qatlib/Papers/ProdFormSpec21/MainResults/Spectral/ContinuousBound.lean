/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Instantaneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The continuous adiabatic estimate and the relative discretization hypotheses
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


/-- A direct finite-dimensional adiabatic estimate with
the source functional (22), up to a uniform factor of four.
It applies to every propagator of the stated Hermitian path. -/
theorem continuous_bound (hk : ∀ s, (K s).IsHermitian)
    (h : SmoothGap hk i K₁ K₂ η) (ht : 0 < t) (hu : Propagates K U₁ t) :
    adiabaticError (U₁ 1) (line hk i 0) (line hk i 1) ≤ 4*pathBudget t K₁ K₂ η := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨_,_,hg,hx⟩ := h.2.2 0 h₀
  obtain ⟨_,_,hg',hx'⟩ := h.2.2 1 h₁
  have hp := line_endpoint hk ht hg hx K₁
  have hq := line_endpoint hk ht hg' hx' K₁
  have hb := drop_corrections (hu.unitary hk h₁)
    (hp.trans (le_add_of_nonneg_right (by positivity : 0 ≤ 1/t*(2*‖K₁ 1‖/η 1^2))))
    (hq.trans (le_add_of_nonneg_left (by positivity : 0 ≤ 1/t*(2*‖K₁ 0‖/η 0^2))))
    (corrected_transport hk h ht hu)
  rw [path_budget_eq]
  exact hb.trans_eq (by ring)

/-- A quantitative form of each negligible discretization
condition of (33). It includes any relative distortion
bounded by one, allowing either sign. -/
def Discretized (A B P Q : Matrix (Fin D) (Fin D) ℂ) :=
  |adiabaticError B P Q-adiabaticError A P Q| ≤ adiabaticError A P Q

/-- A relative error of at most one costs at most a factor
of two in the actual endpoint error. -/
theorem Discretized.bound (h : Discretized A B P Q) :
    adiabaticError B P Q ≤ 2*adiabaticError A P Q := by
  linarith only [(abs_le.mp h).2]

/-- Continuous propagation and the prescribed relative
discretization hypothesis imply the source bound for
the actual sampled endpoint. -/
theorem sampled_continuous (hk : ∀ s, (K s).IsHermitian)
    (h : SmoothGap hk i K₁ K₂ η) (ht : 0 < t) (hu : Propagates K U₁ t)
    (hd : Discretized (U₁ 1) B (line hk i 0) (line hk i 1)) :
    adiabaticError B (line hk i 0) (line hk i 1) ≤ 8*pathBudget t K₁ K₂ η := by
  linarith only [hd.bound,continuous_bound hk h ht hu]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
