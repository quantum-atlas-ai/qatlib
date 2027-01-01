/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.AbsolutePath
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Mixed evolution and unitarity without global continuity

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I] {T t a b δ : ℝ}
variable {H G U V : ℝ → Matrix I I ℂ}


namespace Comparison

/-- A solution in the integral sense. Both hypotheses on the generator
are local to the interval, and the equation may fail on a null set. -/
structure Solves (H U : ℝ → Matrix I I ℂ) (T : ℝ) : Prop where
  /-- Begin at the identity. -/
  initial : U 0 = 1
  /-- Excludes singular changes invisible to an almost-everywhere derivative. -/
  regular : AbsolutelyContinuousOnInterval U 0 T
  /-- The original Hamiltonian governs the solution almost everywhere. -/
  equation : ∀ᵐ t : ℝ, t ∈ Icc 0 T →
    (H t).IsHermitian ∧ HasDerivAt U (-(Complex.I • (H t * U t))) t

/-- The interaction-picture product remains absolutely continuous. -/
theorem mixed (hu : Solves H U T) (hv : Solves G V T) :
    AbsolutelyContinuousOnInterval (fun t => star (U t) * V t) 0 T := by
  have hc : AbsolutelyContinuousOnInterval (fun t => star (U t)) 0 T :=
    star_isometry.lipschitzWith.comp_absolutelyContinuousOnInterval hu.regular
  exact multiply hc hv.regular

/-- Phase-sensitive derivative of the interaction-picture product. -/
theorem differentiate (hu : Solves H U T) (hv : Solves G V T) :
    ∀ᵐ t : ℝ, t ∈ Icc 0 T → HasDerivAt (fun t => star (U t) * V t)
      (Complex.I • (star (U t) * (H t - G t) * V t)) t := by
  filter_upwards [hu.equation,hv.equation] with t h1 h2
  intro ht
  obtain ⟨hh,dh⟩ := h1 ht
  have he : star (H t) = H t := hh.eq
  refine (dh.star.mul (h2 ht).2).congr_deriv ?_
  rw [star_neg,star_smul,star_mul,he,RCLike.star_def,Complex.conj_I,neg_smul,
    neg_neg,smul_mul_assoc,mul_neg,mul_smul_comm,← sub_eq_add_neg,← smul_sub,
    mul_sub,sub_mul,mul_assoc (star (U t)) (G t)]

/-- Unitarity follows from the integral equation and Hermiticity alone. -/
theorem unitary (hu : Solves H U T) (ht : t ∈ Icc 0 T) :
    U t ∈ Matrix.unitaryGroup I ℂ := by
  have he : ∀ᵐ x : ℝ, x ∈ uIcc 0 T →
      HasDerivAt (fun s => star (U s) * U s) 0 x := by
    rw [uIcc_of_le (ht.1.trans ht.2)]
    filter_upwards [differentiate hu hu] with x hx
    exact fun h => by simpa using hx h
  obtain ⟨C,hC⟩ := (mixed hu hu).const_of_ae_hasDerivAt_zero he
  rw [uIcc_of_le (ht.1.trans ht.2)] at hC
  rw [Matrix.mem_unitaryGroup_iff',hC t ht,← hC 0 (left_mem_Icc.mpr (ht.1.trans ht.2)),
    hu.initial,star_one,one_mul]

end Comparison

end Qatlib.Papers.AdiabPower02.MainResults.Physical
