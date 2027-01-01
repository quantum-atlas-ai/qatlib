/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.GraphTime
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Time-dependent scalar shifts change the solution by a global phase

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


namespace Runtime

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
open scoped Matrix.Norms.L2Operator
variable {T ε g M : ℝ}

/-- The lifted operator for the identity matrix acts as the identity. -/
theorem identity_action (v : EuclideanSpace ℂ V) :
    lift (1 : Matrix V V ℝ) v = v := by simp [lift]

/-- Restoring the original additive energy at any instant. -/
theorem restore (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ)
    (x : V) (s : ℝ) (v : EuclideanSpace ℂ V) :
    operator G W s v =
      operator G (relative W x) s v + ((s:ℂ)*(W x:ℂ)) • v := by
  rw [operator,operator,translate,lift_add,lift_scale,_root_.add_apply,
    _root_.smul_apply,identity_action,← Complex.coe_smul]
  push_cast
  rw [neg_smul,add_assoc,neg_add_cancel,add_zero]

/-- Phase accumulated by the scalar part of the original potential. -/
def phase (F : ℝ → ℝ) (T c s : ℝ) :=
  Complex.exp ((-Complex.I*(T:ℂ))*(c:ℂ)*((∫ y in (0:ℝ)..s, F y):ℝ))

/-- The scalar phase has unit modulus. -/
theorem phase_norm (F : ℝ → ℝ) (T c s : ℝ) : ‖phase F T c s‖ = 1 := by
  simp [phase,Complex.norm_exp]

variable {F : ℝ → ℝ}

/-- Integrated energy is differentiated in real time. -/
theorem phase_derivative (h : Continuous F) (T c s : ℝ) :
    HasDerivAt (phase F T c) (phase F T c s*((-Complex.I*(T:ℂ))*(c:ℂ)*(F s:ℂ))) s :=
  ((h.integral_hasStrictDerivAt 0 s).hasDerivAt.ofReal_comp.const_mul
    ((-Complex.I*(T:ℂ))*(c:ℂ))).cexp

/-- The phase-twisted solution solves exactly the original differential equation. -/
theorem twisting (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ)
    (x : V) (h : Continuous F) (T s : ℝ) :
    let u := fun t => phase F T (W x) t • evolution G (relative W x) F T t
    HasDerivAt u ((-Complex.I*(T:ℂ)) • operator G W (F s) (u s)) s := by
  have hd := (phase_derivative h T (W x) s).smul (derivative G (relative W x) h T s)
  dsimp only
  rw [map_smul,restore G W x,smul_add,smul_add]
  convert hd using 1
  simp only [smul_smul]
  module

/-- Uniqueness of the full Hilbert-space solution identifies the two paths. -/
theorem phase_relation (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ)
    (x : V) (h : Continuous F) (T s : ℝ) :
    evolution G W F T s = phase F T (W x) s • evolution G (relative W x) F T s := by
  have he := Evolution.determined ((regular G W).comp h) (fun r => self G W (F r))
    (τ := T) (ψ := fun t => phase F T (W x) t • evolution G (relative W x) F T t)
    (fun t => twisting G W x h T t) s
  have ht : phase F T (W x) 0 = 1 := by simp [phase]
  rw [ht,one_smul,initial G _ h] at he
  exact he.symm

/-- Consequently the shift used in the run-time calculation preserves probabilities. -/
theorem success_eq (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ)
    (x : V) (h : Continuous F) (T : ℝ) :
    success G W F T x = success G (relative W x) F T x := by
  rw [success,success,phase_relation G W x h,PiLp.smul_apply,norm_smul,phase_norm,one_mul]

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
