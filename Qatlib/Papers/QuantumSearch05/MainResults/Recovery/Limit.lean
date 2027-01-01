/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Orientation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The limiting ray and its density matrix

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


/-- The actual state converges to the normalized projection of the initial
column, up to one global phase per depth. -/
theorem converge (hu : U ∈ unitaryGroup I ℂ) (hp : IsOrthogonalProjector P)
    (s : I) (hs : 0 < weight U P s 0) :
    Tendsto (fun j => align U P s j • state U P s j) atTop (𝓝 (destination U P s)) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp (radius hu hp s hs)
  have ht := (h.smul_const (P *ᵥ (U *ᵥ Ket s))).add
    ((residual hu hp s hs).smul_const ((1-P) *ᵥ (U *ᵥ Ket s)))
  rw [zero_smul,add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  dsimp only [Function.comp_apply]
  rw [plane hu hp,smul_add,smul_smul,smul_smul,align,div_mul_cancel₀ _ (live s j)]

omit [Fintype I] [DecidableEq I] in
/-- Rank-one density matrices ignore the correcting phase. -/
theorem forget_phase (v : QState I) (z : ℂ) (hz : ‖z‖ = 1) :
    outerProduct (z • v) = outerProduct v := by
  have hh : z * star z = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    norm_num
  ext i k
  change z * v i * star (z * v k) = v i * star (v k)
  rw [star_mul']
  rw [show z*v i*(star z*star (v k)) = (z * star z) * (v i * star (v k)) by ring,
    hh,one_mul]

/-- Entrywise convergence of the physical state, with no phase choice
in the statement and no restriction on the rank of the target. -/
theorem density (hu : U ∈ unitaryGroup I ℂ) (hp : IsOrthogonalProjector P)
    (s : I) (hs : 0 < weight U P s 0) (i k : I) :
    Tendsto (fun j => outerProduct (state U P s j) i k) atTop
      (𝓝 (outerProduct (destination U P s) i k)) := by
  have hc : Continuous (fun v : QState I => outerProduct v i k) := by
    simp only [outerProduct]
    fun_prop
  refine ((hc.tendsto _).comp (converge hu hp s hs)).congr' (Eventually.of_forall fun j => ?_)
  simp only [Function.comp_apply,forget_phase _ _ (unit s j)]

end Ray

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
