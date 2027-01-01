/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Progress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A normalized target and an explicit phase convention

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


/-- Choose a phase that makes the multiplier of the original
successful branch a nonnegative real number. -/
def align (U P : Matrix I I ℂ) (s : I) (j : ℕ) :=
  (↑‖gain U P s j‖ : ℂ) / gain U P s j

/-- This correction is a global phase at every depth. -/
theorem unit (s : I) (j : ℕ) : ‖align U P s j‖ = 1 := by
  rw [align,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.mpr (live s j))

/-- Canonical representative of the limiting ray. -/
def destination (U P : Matrix I I ℂ) (s : I) :=
  (↑(Real.sqrt (1 / weight U P s 0)) : ℂ) • (P *ᵥ (U *ᵥ Ket s))

/-- The proposed limit is a unit vector in the target subspace. -/
theorem destination_spec (hp : IsOrthogonalProjector P)
    (s : I) (hs : 0 < weight U P s 0) :
    Normalized (destination U P s) ∧ P *ᵥ destination U P s = destination U P s := by
  constructor
  · change MeasureProb (destination U P s) univ = 1
    rw [destination,measureProb_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (by positivity)]
    change (1 / weight U P s 0)*weight U P s 0 = 1
    exact div_mul_cancel₀ _ hs.ne'
  · rw [destination,mulVec_smul,mulVec_mulVec,hp.1]

/-- The unused direction vanishes even after correcting the global phase. -/
theorem residual (hu : U ∈ unitaryGroup I ℂ) (hp : IsOrthogonalProjector P)
    (s : I) (hs : 0 < weight U P s 0) :
    Tendsto (fun j => align U P s j * decay (weight U P s 0) j) atTop (𝓝 0) := by
  have hq : Tendsto queries atTop atTop := by
    apply tendsto_atTop_mono (f := fun j : ℕ => j) _ tendsto_id
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => rw [queries_succ];omega
  have he : 0 ≤ 1-weight U P s 0 := sub_nonneg.mpr (range hu hp s 0).2
  have hx : ‖piThird‖ = 1 := by
    have hx : ‖piThird‖^2 = 1 := LCUFixedPoint.omega_norm_sq
    nlinarith [norm_nonneg piThird]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine ((tendsto_pow_atTop_nhds_zero_of_lt_one he (by linarith only [hs])).comp hq).congr'
    (Eventually.of_forall fun j => ?_)
  simp only [Function.comp_apply,norm_mul,unit,decay,norm_pow,hx,one_pow,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]

end Ray

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
