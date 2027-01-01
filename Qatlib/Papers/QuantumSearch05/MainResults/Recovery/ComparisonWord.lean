/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Partial-diffusion amplitudes from the counted oracle word

The reference is [Grover2005], [arXiv:quant-ph/0503205v1](https://arxiv.org/abs/quant-ph/0503205v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QuantumSearch05.MainResults.Recovery

open Matrix Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open scoped Kronecker
namespace Partial
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Real recurrence with initial values zero and one. -/
def poly (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | q+2 => 2*x*poly x (q+1)-poly x q

/-- A reflection after each query. Matrices act on the input from the right. -/
def program (I : Type) [Fintype I] [DecidableEq I] : ℕ → List (PreparedStep (I × Bool))
  | 0 => []
  | q+1 =>
    .gate (ReflectionAbout (outerProduct (seed I))) :: .dataForward :: program I q

/-- Exactly one oracle invocation and one fixed reflection per round. -/
theorem program_counts (q : ℕ) :
    preparedDataQueries (program I q) = q ∧ preparedFixedGates (program I q) = q ∧
      preparedInputQueries (program I q) = 0 := by
  induction q with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ q ih =>
    simp [program,preparedDataQueries,preparedFixedGates,preparedInputQueries,ih.1,ih.2.1,ih.2.2]

/-- Action of the actual program on the standard partial-diffusion input. -/
def run (S : Finset I) (q : ℕ) :=
  evaluatePrepared (wire (mark S)) 1 (program I q) *ᵥ seed I

/-- The counted word appends one query followed by one partial diffusion. -/
theorem step (S : Finset I) (q : ℕ) : run S (q+1) = roundStep S *ᵥ run S q := by
  unfold run roundStep
  rw [program,evaluatePrepared,evaluatePrepared,Matrix.mulVec_mulVec]
  simp only [preparedInstruction,Matrix.mul_assoc]

/-- Every finite partial-diffusion word is unitary on the joint register. -/
theorem program_unitary [Nonempty I] (S : Finset I) (q : ℕ) :
    evaluatePrepared (wire (mark S)) 1 (program I q) ∈ unitaryGroup (I × Bool) ℂ := by
  induction q with
  | zero => exact Submonoid.one_mem _
  | succ q ih =>
    rw [program,evaluatePrepared,evaluatePrepared,← Matrix.mul_assoc]
    exact Submonoid.mul_mem _ (round_unitary S) ih

/-- Recurrence solution including the boundary fractions zero and one. -/
theorem run_profile [Nonempty I] (S : Finset I) (q : ℕ) :
    run S q = profile S (poly (1-fraction S) (q+1)) (poly (1-fraction S) q) := by
  induction q with
  | zero =>
    rw [run,program,evaluatePrepared,one_mulVec]
    exact start S
  | succ q ih =>
    rw [step,ih,advance,poly]

/-- The event of a marked index sums both responses of the auxiliary bit. -/
def success (S : Finset I) (q : ℕ) :=
  ∑ i ∈ S, ∑ b, BornProb (run S q) (i,b)

/-- Closed form for the readout polynomial at any nonempty data size. -/
theorem profile_mass (S : Finset I) (b c : ℝ) :
    (∑ i ∈ S, ∑ a, BornProb (profile S b c) (i,a)) = fraction S*(b^2+c^2) := by
  have he (i) (hi : i ∈ S) : ∑ a, BornProb (profile S b c) (i,a) =
      (b^2+c^2)*(Fintype.card I:ℝ)⁻¹ := by
    have h : ‖Uniform I i‖^2 = (Fintype.card I:ℝ)⁻¹ := bornProb_uniform i
    rw [Fintype.sum_bool]
    simp only [BornProb,profile,hi,ite_true,Bool.false_eq_true,ite_false,norm_mul,norm_neg,
      mul_pow,h,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    ring
  rw [sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,fraction]
  ring

/-- Success of the counted word on the given set of marked inputs. -/
theorem readout [Nonempty I] (S : Finset I) (q : ℕ) :
    success S q = fraction S*
      (poly (1-fraction S) (q+1)^2+poly (1-fraction S) q^2) := by
  rw [success,run_profile,profile_mass]

end Partial

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
