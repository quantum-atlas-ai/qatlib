/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.IntegrateBound
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.WaveTransport
public import Qatlib.Papers.AdiabBounds06.MainResults.GapTheorems
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The source adiabatic functional for one actual ordered eigenstate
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


/-- Smoothness and spectral assumptions used for the
continuous-time comparison. Only the specified ordered
level must be isolated and both derivative paths refer to
the actual Hamiltonian. -/
def SmoothGap (hk : ∀ s, (K s).IsHermitian) (i : Fin D)
    (K₁ K₂ : ℝ → Matrix (Fin D) (Fin D) ℂ) (η : ℝ → ℝ) :=
  ContinuousOn η (Icc (0:ℝ) 1) ∧ ContinuousOn K₂ (Icc (0:ℝ) 1) ∧
  ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt K (K₁ s) s ∧ HasDerivAt K₁ (K₂ s) s ∧
    0 < η s ∧ EnergyGap (hk s).eigenvalues {i} (η s)

/-- Integrand of equation (22) with the actual local gap
lower bound and the two derivative norms. -/
def pathRate (K₁ K₂ : ℝ → Matrix (Fin D) (Fin D) ℂ) (η : ℝ → ℝ) (s : ℝ) :=
  ‖K₂ s‖/η s^2 + 7*‖K₁ s‖^2/η s^3

/-- The source functional G for one level, using the
existing rank-one instance of the cited spectral gap
functional. -/
def pathBudget (t : ℝ) (K₁ K₂ : ℝ → Matrix (Fin D) (Fin D) ℂ) (η : ℝ → ℝ) :=
  Qatlib.Papers.AdiabBounds06.MainResults.A_gap t (fun _ => 1) η K₁ K₂ 1

/-- Expansion of the rank-one gap functional in the
normalization of equation (22). -/
theorem path_budget_eq (t : ℝ) (K₁ K₂ : ℝ → Matrix (Fin D) (Fin D) ℂ) (η : ℝ → ℝ) :
    pathBudget t K₁ K₂ η = 1/t*(‖K₁ 0‖/η 0^2+‖K₁ 1‖/η 1^2) +
      1/t*∫ s in (0:ℝ)..1, pathRate K₁ K₂ η s := by
  simp only [pathBudget,Qatlib.Papers.AdiabBounds06.MainResults.A_gap,
    Qatlib.Papers.AdiabBounds06.MainResults.upperBound,pathRate,
    one_mul,mul_one,Real.sqrt_one]

/-- The derivative assumptions and positive gap make the
source integrand continuous on the interval of interest. -/
theorem path_rate_continuous {hk : ∀ s, (K s).IsHermitian}
    (h : SmoothGap hk i K₁ K₂ η) :
    ContinuousOn (pathRate K₁ K₂ η) (Icc (0:ℝ) 1) := by
  have hc : ContinuousOn K₁ (Icc (0:ℝ) 1) :=
    fun s hs => (h.2.2 s hs).2.1.continuousAt.continuousWithinAt
  have hn (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : η s ≠ 0 :=
    (h.2.2 s hs).2.2.1.ne'
  exact (h.2.1.norm.div (h.1.pow 2) (fun s hs => pow_ne_zero _ (hn s hs))).add
    ((continuousOn_const.mul (hc.norm.pow 2)).div (h.1.pow 3)
      (fun s hs => pow_ne_zero _ (hn s hs)))

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
