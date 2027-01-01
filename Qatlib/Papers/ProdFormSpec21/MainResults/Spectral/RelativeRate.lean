/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SweepExpansion
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RelativeMetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two-sided fixed-duration projector error bounds with explicit constants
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
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError


/-- At fixed physical time the mean commutator coefficient scales
as one over the sample count, with upper and lower constants. -/
theorem weight_range (t : ℝ) (hm : 2 ≤ M) :
    t^2/(16*M) ≤ sweepWeight (t/M) M M ∧
    sweepWeight (t/M) M M ≤ t^2/(12*M) := by
  have h : 0 < (M:ℝ) := by positivity
  constructor
  · refine le_trans (le_of_eq ?_) (sweepWeight_lower _ hm)
    field_simp
  rw [sweepWeight_total _ (by omega)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (t/M)^2*(M:ℝ)^2 := by gcongr; exact sub_le_self _ zero_le_one
    _ = _ := by field_simp

/-- Uniform two-sided approximation of equation (29), with leading
coefficient the norm of the endpoint bracket acting across the
initial projector, and explicit finite-time remainder. -/
theorem leading_error (hf : F.IsHermitian) (hg : G.IsHermitian)
    (ha : ‖F‖ ≤ 1) (hb : ‖G‖ ≤ 1) (hp : ‖P‖ ≤ 1) (ht : 0 ≤ t) (hm : 2 ≤ M) :
    |totalTrotterError (idealSweep F G t M) (splitSweep F G t M) P -
      sweepWeight (t/M) M M * ‖pfComm (pfComm F G) P‖| ≤ 16*t^3/M := by
  have hu : idealSweep F G t M ∈ unitaryGroup (Fin D) ℂ :=
    sweep_unitary fun _ _ => hamiltonianEvolution_unitary (drive_hermitian hf hg _) _
  have hv : splitSweep F G t M ∈ unitaryGroup (Fin D) ℂ :=
    sweep_unitary fun _ _ => pulse_unitary hf hg _ _
  have hq := (show 0 ≤ t^2/(16*M) by positivity).trans (weight_range t hm).1
  exact (relative_metric_error hu hv hp hq
    (sweep_expansion hf hg ha hb ht (by omega : 0 < M))).trans_eq (by ring)

/-- A nonzero transverse bracket forces an inverse-linear lower bound
throughout a nonempty interval of fixed positive durations. -/
theorem rate_lower (hf : F.IsHermitian) (hg : G.IsHermitian)
    (ha : ‖F‖ ≤ 1) (hb : ‖G‖ ≤ 1) (hp : ‖P‖ ≤ 1) (ht : 0 ≤ t) (hm : 2 ≤ M) :
    t^2/(16*M)*‖pfComm (pfComm F G) P‖ - 16*t^3/M ≤
      totalTrotterError (idealSweep F G t M) (splitSweep F G t M) P := by
  have hh := (abs_le.mp (leading_error hf hg ha hb hp ht hm)).1
  linarith only [hh,mul_le_mul_of_nonneg_right (weight_range t hm).1
    (norm_nonneg (pfComm (pfComm F G) P))]

/-- The corresponding upper bound using the very same finite sweeps. -/
theorem rate_upper (hf : F.IsHermitian) (hg : G.IsHermitian)
    (ha : ‖F‖ ≤ 1) (hb : ‖G‖ ≤ 1) (hp : ‖P‖ ≤ 1) (ht : 0 ≤ t) (hm : 2 ≤ M) :
    totalTrotterError (idealSweep F G t M) (splitSweep F G t M) P ≤
      t^2/(12*M)*‖pfComm (pfComm F G) P‖ + 16*t^3/M := by
  have hh := (abs_le.mp (leading_error hf hg ha hb hp ht hm)).2
  linarith only [hh,mul_le_mul_of_nonneg_right (weight_range t hm).2
    (norm_nonneg (pfComm (pfComm F G) P))]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
