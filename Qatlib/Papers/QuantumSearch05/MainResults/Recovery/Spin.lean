/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Why a fixed quantum state need not be a fixed vector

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


private theorem spin (hu : U ∈ unitaryGroup I ℂ) (hp : IsOrthogonalProjector P)
    (s : I) (hs : 0 < weight U P s 0) (z : ℂ) :
    ¬ Tendsto (gain U P s) atTop (𝓝 z) := by
  intro hz
  have hr := tendsto_nhds_unique hz.norm (radius hu hp s hs)
  have hn : z ≠ 0 := norm_pos_iff.mp (hr.symm ▸ Real.sqrt_pos.mpr (by positivity))
  have hc : Continuous LCUFixedPoint.goodCoeff := by
    unfold LCUFixedPoint.goodCoeff
    fun_prop
  have hlo := ((hc.tendsto _).comp (hit hu hp s hs)).mul hz
  have hnext : Tendsto (fun j => gain U P s (j+1)) atTop (𝓝 z) :=
    hz.comp (tendsto_atTop_mono (fun j : ℕ => Nat.le_add_right j 1) tendsto_id)
  have hfix : LCUFixedPoint.goodCoeff 1 * z = z := tendsto_nhds_unique hlo hnext
  have he : LCUFixedPoint.goodCoeff 1 = 1 :=
    mul_right_cancel₀ hn (hfix.trans (one_mul z).symm)
  have he' := congrArg Complex.re he
  norm_num [LCUFixedPoint.goodCoeff,LCUFixedPoint.omega] at he'

/-- The unadjusted vectors do not have a limit. The phase multiplier
on the nonzero target projection tends to exp(2πi/3), while the
physical density matrices do converge. -/
theorem no_vector_limit (hu : U ∈ unitaryGroup I ℂ) (hp : IsOrthogonalProjector P)
    (s : I) (hs : 0 < weight U P s 0) (v : QState I) :
    ¬ Tendsto (state U P s) atTop (𝓝 v) := by
  intro hv
  have hn : P *ᵥ (U *ᵥ Ket s) ≠ 0 := by
    intro h
    change 0 < MeasureProb (P *ᵥ (U *ᵥ Ket s)) univ at hs
    simp [h,MeasureProb,BornProb] at hs
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change (P *ᵥ (U *ᵥ Ket s)) i ≠ 0 at hi
  have hc : Continuous (fun w : QState I => (P *ᵥ w) i) := by
    simp only [mulVec,dotProduct]
    fun_prop
  apply spin hu hp s hs ((P *ᵥ v) i / (P *ᵥ (U *ᵥ Ket s)) i)
  refine (((hc.tendsto _).comp hv).div_const _).congr' (Eventually.of_forall fun j => ?_)
  simp only [Function.comp_apply,good hu hp,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hi]

end Ray

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
