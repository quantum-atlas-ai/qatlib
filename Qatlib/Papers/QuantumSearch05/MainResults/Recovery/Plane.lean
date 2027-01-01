/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.FixedPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two directions of the recursive state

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
open Filter
open scoped Topology
namespace Ray
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U P : Matrix I I ℂ}

/-- Actual column and the probability of a successful projective test. -/
def state (U P : Matrix I I ℂ) (s : I) (j : ℕ) := iterate U P s j *ᵥ Ket s

/-- The Born mass on the target subspace. -/
def weight (U P : Matrix I I ℂ) (s : I) (j : ℕ) :=
  ProjectiveBranchMass P true (state U P s j)

/-- Cumulative complex multiplier on the original target projection. -/
def gain (U P : Matrix I I ℂ) (s : I) : ℕ → ℂ
  | 0 => 1
  | j+1 => LCUFixedPoint.goodCoeff (weight U P s j) * gain U P s j

/-- Both selective phases leave a nonzero multiplier on the target ray. -/
theorem live (s : I) (j : ℕ) : gain U P s j ≠ 0 := by
  induction j with
  | zero => simp [gain]
  | succ j ih => exact mul_ne_zero (LCUFixedPoint.goodCoeff_ne_zero _) ih

/-- The recursive word never mixes different directions inside the
target subspace, even if that subspace has rank greater than one. -/
theorem good (hu : U ∈ unitaryGroup I ℂ) (hp : IsOrthogonalProjector P)
    (s : I) (j : ℕ) :
    P *ᵥ state U P s j = gain U P s j • (P *ᵥ (U *ᵥ Ket s)) := by
  induction j with
  | zero => simp [state,gain]
  | succ j ih =>
    have h := LCUFixedPoint.step_good s (iterate_unitary U P s hu hp j) hp
    change P *ᵥ state U P s (j+1) =
      LCUFixedPoint.goodCoeff (weight U P s j) • (P *ᵥ state U P s j) at h
    rw [h, ih, gain, mul_smul]

/-- Scalar multiplying the orthogonal component of the original column. -/
def decay (p : ℝ) (j : ℕ) : ℂ := piThird^j * ((↑(1-p) : ℂ)^queries j)

/-- The entire residual vector, including its phase. Here the exponent
is the physical target-query count, before squaring and including the
initial unsuccessful branch. -/
theorem bad (hu : U ∈ unitaryGroup I ℂ) (hp : IsOrthogonalProjector P)
    (s : I) (j : ℕ) :
    (1-P) *ᵥ state U P s j =
      decay (weight U P s 0) j • ((1-P) *ᵥ (U *ᵥ Ket s)) := by
  induction j with
  | zero => simp [state,decay,queries]
  | succ j ih =>
    have h := LCUFixedPoint.step_bad s (iterate_unitary U P s hu hp j) hp
    change (1-P) *ᵥ state U P s (j+1) =
      (piThird * (1 - (weight U P s j : ℂ))) • ((1-P) *ᵥ state U P s j) at h
    have hx : 1 - weight U P s j = (1 - weight U P s 0) ^ (3^j) :=
      iterate_failure U P s hu hp j
    have hc : 1 - (weight U P s j : ℂ) =
        ((↑(1 - weight U P s 0) : ℂ) ^ (3^j)) := by
      rw [← Complex.ofReal_pow,← hx,Complex.ofReal_sub,Complex.ofReal_one]
    rw [h,hc,ih,smul_smul]
    congr 1
    have hn : queries (j+1) = 3^j + queries j := by
      rw [queries_succ,three_pow_eq_two_mul_queries];omega
    rw [decay,decay,hn,pow_add,pow_succ]
    ring

/-- The exact two-direction description holds from depth zero on.
A zero branch is allowed, so no choice of a basis at an endpoint is needed. -/
theorem plane (hu : U ∈ unitaryGroup I ℂ) (hp : IsOrthogonalProjector P)
    (s : I) (j : ℕ) :
    state U P s j = gain U P s j • (P *ᵥ (U *ᵥ Ket s)) +
      decay (weight U P s 0) j • ((1-P) *ᵥ (U *ᵥ Ket s)) := by
  rw [← good hu hp,← bad hu hp,← Matrix.add_mulVec,add_sub_cancel,one_mulVec]

/-- The modulus of the target multiplier is fixed by the measured weight. -/
theorem gain_mass (hu : U ∈ unitaryGroup I ℂ) (hp : IsOrthogonalProjector P)
    (s : I) (j : ℕ) :
    weight U P s j = ‖gain U P s j‖^2 * weight U P s 0 := by
  change MeasureProb (P *ᵥ state U P s j) univ = _
  rw [good hu hp,measureProb_smul]
  rfl

end Ray

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
