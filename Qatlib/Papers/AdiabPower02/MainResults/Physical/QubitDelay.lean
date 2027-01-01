/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.BlochTime
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.LateBit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A quantitative departure from the instantaneous ground state

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabLimit07.MainResults
open Qatlib.Papers.AdiabPower02.GapExamples
open Set Filter
variable {n : ℕ} {t s T a b ε d M : ℝ} {f : Reg n → ℝ}


namespace Bloch

open Motion

/-- Staying at the initial point incurs a residual of size at most T s through s. -/
theorem lag (ht : 0 < T) (hs : s ∈ Icc (0:ℝ) 1) :
    (physical T).z s ≤ 3*T*s^2 := by
  let v : Curve := ⟨fun _ => 1,fun _ => 0,fun _ => 0⟩
  have hc : Regular v := ⟨continuousOn_const,continuousOn_const,continuousOn_const⟩
  have hd (u : ℝ) (hu : u ∈ Ioo (0:ℝ) s) : Fits v T (T*s) u := by
    have h1 := mul_nonneg ht.le hs.1
    refine ⟨0,T*u,0,by simpa using h1,?_,by simpa using h1,?_,?_,?_⟩
    · rw [abs_of_pos (mul_pos ht hu.1)]
      exact mul_le_mul_of_nonneg_left hu.2.le ht.le
    · simpa [v] using hasDerivAt_const u (1:ℝ)
    · rw [show T*((1-u)*v.z u-u*v.x u)+T*u = 0 by unfold v; dsimp; ring]
      exact hasDerivAt_const _ _
    · simpa [v] using hasDerivAt_const u (0:ℝ)
  have h := Bloch.compare (equation T) hc le_rfl hs.2 hs.1 (mul_nonneg ht.le hs.1) hd
  have hz : separation (physical T) v 0 = 0 := by
    simp [separation,v,(start T).1,(start T).2.1,(start T).2.2]
  rw [hz,Real.sqrt_zero] at h
  have hl : (physical T).z s ≤ Real.sqrt (separation (physical T) v s) := by
    apply Real.le_sqrt_of_sq_le
    simp only [separation,v,sub_zero]
    linarith [sq_nonneg ((physical T).x s-1),sq_nonneg ((physical T).y s)]
  linarith

/-- Probability in the one-coordinate of the instantaneous lower column. -/
theorem lower_bit (hs : s ∈ Icc (0:ℝ) 1) :
    ‖IndependentBit.path.ground s true‖ ^ 2 ≤ (1-s)/2 := by
  have h : IndependentBit.gap s ^ 2 = s^2 + (1-s)^2 :=
    Real.sq_sqrt (by positivity)
  have hd : 1-s ≤ IndependentBit.gap s := by
    unfold IndependentBit.gap
    apply Real.le_sqrt_of_sq_le
    linarith [sq_nonneg s]
  have h0 : 0 < (IndependentBit.gap s + s)^2 + (1-s)^2 := by
    nlinarith [sq_nonneg (1-s)]
  have hb : 2*(1-s) ≤ (IndependentBit.gap s+s)^2 + (1-s)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hd hs.1]
  change ‖(IndependentBit.oneAmplitude s : ℂ)‖ ^ 2 ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,IndependentBit.oneAmplitude,
    div_pow,IndependentBit.scale,Real.sq_sqrt h0.le,div_le_iff₀ h0]
  linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hs.2)]

/-- A witness time strictly inside the interpolation for every positive duration. -/
def observe (T : ℝ) := 1/(6*(T+1))

/-- Validity of the normalized observation point. -/
theorem observe_mem (ht : 0 < T) : observe T ∈ Ioo (0:ℝ) 1 :=
  ⟨by unfold observe; positivity,(div_lt_one (by positivity : 0 < 6*(T+1))).mpr (by linarith)⟩

/-- The actual probability in the one-coordinate exceeds its instantaneous
ground value by at least s/4 at the observation point. -/
theorem missed (ht : 0 < T) :
    observe T/4 ≤ ‖bit T (observe T) true‖^2 -
      ‖IndependentBit.path.ground (observe T) true‖^2 := by
  have hs := Ioo_subset_Icc_self (observe_mem ht)
  have h : 6*(T+1)*observe T = 1 := mul_one_div_cancel (by positivity)
  have h1 : 3*T*observe T^2 ≤ observe T/2 := by
    nlinarith [congrArg (fun t : ℝ => t * observe T) h]
  have h2 := (lag ht hs).trans h1
  change ‖bit T (observe T) false‖^2 - ‖bit T (observe T) true‖^2 ≤ _ at h2
  linarith [normalized T hs,lower_bit hs]

end Bloch

end Qatlib.Papers.AdiabPower02.MainResults.Physical
