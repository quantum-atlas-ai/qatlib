/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RegisterCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A boundary of the serial interpretation of the QPE resource claim
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {xs ys : List (Matrix (Fin D) (Fin D) ℂ)}
open Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.AmplitudeCore.PhaseEstimation
open Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation
open Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.LocalMachine.LocalTransport


/-- At fixed grid precision, unit time and unit gap,
the real step-count scale is exactly twice the site count. -/
theorem fixed_steps (N : ℕ) : stepsScale N 1 (1/4) 1 = 2*N := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num [stepsScale,h,mul_comm]

/-- For a square site count the scale printed in (40)
becomes cubic in the square root of that count. -/
theorem fixed_depth (k : ℕ) : depthScale (k^2) 1 (1/4) 1 = 8*(k:ℝ)^3 := by
  rw [depth_factor _ _ _ (by norm_num),fixed_steps]
  push_cast
  rw [Real.sqrt_sq (by positivity)]
  ring

/-- The step budget (39) alone cannot imply (40) under
linear serial cost per step. The ratio for the compiled
word is unbounded even with four bins and all other
parameters fixed. This is a count for this implementation,
not a lower bound on alternate parallel circuits. -/
theorem serial_obstruction (hx : 0 ≤ x) :
    ∃ N L : ℕ, 0 < N ∧ (L:ℝ) = phaseTarget N (1/10) 1 (1/4) 1 ∧
      x*depthScale N 1 (1/4) 1 < (phaseCost 4 L N:ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*x)
  have h₀ : 0 < (k:ℝ) := by linarith only [hx,hk]
  have h₁ : 0 < k := by exact_mod_cast h₀
  refine ⟨k^2,2*(k^2),by positivity,?_,?_⟩
  · rw [phaseTarget,fixed_steps]
    push_cast
    ring
  rw [fixed_depth,phaseCost]
  norm_num
  linarith only [mul_pos (sub_pos.mpr hk) (pow_pos h₀ 3),pow_pos h₀ 4]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
