/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.HalfInitial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Identification of the physical state on the first half-path

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.UnstrRandom10.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults.Physical
open Qatlib.Papers.AdiabPower02.GapExamples
open Qatlib.Papers.AdiabaticFail05.MainResults
open Set Filter
variable {n : ℕ} {s t d a b ε M : ℝ} {f : Reg n → ℝ}


namespace Tracking

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
variable {T : ℝ}

open Evolution

variable [NeZero n]

/-- Evaluate the half-path's time-ordered solution in physical time. -/
def trajectory (h : Separated f) (T t : ℝ) : QState (Reg n) :=
  (state (data h).H (T/2) (ket (Uniform (Reg n))) (t/(T/2))).ofLp

/-- The rescaled generator is exactly the original Hamiltonian at physical time t. -/
theorem derivative (h : Separated f) (ht : 0 < T) (t : ℝ) :
    HasDerivAt (trajectory h T)
      ((-Complex.I) • (Hamming.path f (t/T) *ᵥ trajectory h T t)) t := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Reg n => ℂ)).toContinuousLinearMap
  have hu := state_derivative (data h).smooth.continuous (T/2)
    (ket (Uniform (Reg n))) (t/(T/2))
  have hc := hu.scomp t ((hasDerivAt_id' t).div_const (T/2))
  have hv := L.hasFDerivAt.comp_hasDerivAt t hc
  rw [actual,show t/(T/2)/2 = t/T by ring] at hv
  rw [Crossing.path_eq]
  refine hv.congr_deriv ?_
  funext x
  change (1/(T/2)) • ((-Complex.I * ((T/2:ℝ):ℂ)) *
    ((liftReal (field f (t/T)) *ᵥ trajectory h T t) x)) = (-Complex.I) *
      ((liftReal (field f (t/T)) *ᵥ trajectory h T t) x)
  rw [Complex.real_smul]
  push_cast
  have hT : (T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp

/-- Both propagator conventions give the same state for each elapsed time. -/
theorem identify (h : Separated f) (ht : 0 < T) (hs : t ∈ Icc (0:ℝ) T) :
    trajectory h T t = Motion.driven f T t := by
  have he : Evolves (fun t => Hamming.path f (t/T)) (trajectory h T) T :=
    ⟨(continuous_iff_continuousAt.mpr fun u => (derivative h ht u).continuousAt).continuousOn,
      fun u _ => derivative h ht u⟩
  refine he.unique (Motion.equation f T).1 (fun _ _ => Crossing.hermitian _ _) ?_ hs
  rw [(Motion.equation f T).2,trajectory,zero_div,state_initial (data h).smooth.continuous]
  rfl

/-- Midpoint leakage amplitude for the actual path. -/
theorem leakage (h : Separated f) (hf : Bounded f) (ht : 0 < T) :
    let v := ket (Motion.driven f T (T/2))
    ‖(data h).P 1 v - v‖ ≤ 4000000 * ((n:ℝ)+1)^2 / T := by
  dsimp only
  rw [← identify h ht ⟨by linarith,by linarith⟩,trajectory,div_self (by positivity : T/2 ≠ 0)]
  have hw : ‖ket (Uniform (Reg n))‖ = 1 := unit_ket (normalized_uniform Fintype.card_pos)
  refine le_trans ((data h).state_error (right_mem_Icc.mpr zero_le_one)
    (show 0 < T/2 by positivity) (initial h) hw) ?_
  refine (div_le_div_of_nonneg_right (budget h hf) (by positivity : 0 ≤ T/2)).trans ?_
  exact le_of_eq (by ring)

end Tracking

end Qatlib.Papers.AdiabPower02.MainResults.Physical
