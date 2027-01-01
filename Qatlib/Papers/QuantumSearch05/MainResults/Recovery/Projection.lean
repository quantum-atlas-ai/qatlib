/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Partial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Projection of the queried two-component profile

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

omit [DecidableEq I] in
private theorem factor (i : I) (z : ℂ) :
    star (Uniform I i)*(z*Uniform I i) = z*(Fintype.card I:ℂ)⁻¹ := by
  have h : (star (Uniform I i))*Uniform I i = (Fintype.card I:ℂ)⁻¹ := by
    unfold Uniform
    rw [RCLike.star_def,map_inv₀,Complex.conj_ofReal,← mul_inv,← sq,
      ← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  rw [← h]
  ring

/-- The zero-response projection sums the marked and unmarked branches
coherently. Amplitudes on the one-response branch do not enter this sum. -/
private theorem column (S : Finset I) (b c : ℝ) (i : I) :
    (∑ a : Bool, star (seed I (i,a))*(wire (mark S) *ᵥ profile S b c) (i,a)) =
      (((b:ℂ)-c)-(if i ∈ S then b else 0 : ℂ))*(Fintype.card I:ℂ)⁻¹ := by
  rw [Fintype.sum_bool,query_apply,query_apply]
  by_cases h : i ∈ S
  · simpa [seed,profile,h,sub_sub_cancel_left] using factor i (-(c:ℂ))
  simpa [seed,profile,h] using factor i ((b:ℂ)-c)

/-- Normalized overlap after the Boolean query. -/
theorem overlap [Nonempty I] (S : Finset I) (b c : ℝ) :
    Inner (seed I) (wire (mark S) *ᵥ profile S b c) =
      (((1-fraction S)*b-c:ℝ):ℂ) := by
  have hp : (Fintype.card I:ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := I)).ne'
  have hh : (∑ i, if i ∈ S then (b:ℂ) else 0) = S.card*(b:ℂ) := by
    rw [← Finset.sum_filter]
    simp
  rw [Qatlib.Foundations.PureStateMath.Inner,dotProduct,Fintype.sum_prod_type]
  simp only [Pi.star_apply,column,← sum_mul,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul,hh,fraction]
  push_cast
  field_simp
  ring

/-- Each physical diffusion step advances the recurrence with one membership query. -/
theorem advance [Nonempty I] (S : Finset I) (b c : ℝ) :
    roundStep S *ᵥ profile S b c = profile S (2*(1-fraction S)*b-c) b := by
  rw [roundStep,← Matrix.mulVec_mulVec]
  change ApplyGate (ReflectionAbout _) _ = _
  rw [applyGate_reflectionAbout,ApplyGate,outerProduct_mulVec,overlap]
  funext ⟨i,a⟩
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,query_apply]
  cases a <;> by_cases h : i ∈ S <;>
    simp [profile,seed,h] <;> ring

end Partial

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
