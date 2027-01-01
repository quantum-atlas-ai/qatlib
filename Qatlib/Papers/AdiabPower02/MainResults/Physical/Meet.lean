/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.ComplexLine
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.UnitPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Matching the two actual trajectories at the midpoint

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

open Qatlib.Papers.AdiabLimit07.MainResults

/-- Common scale of the errors from evolving and from changing the ground direction. -/
def tolerance (n : ℕ) (T : ℝ) :=
  4000000 * ((n:ℝ)+1)^2 / T + 32 * remainder n

variable [NeZero n]

/-- Projecting onto the midpoint ground line yields an actual eigenvector. -/
theorem projected (h : Separated f) (v : EuclideanSpace ℂ (Reg n)) :
    lift (field f (1/2)) ((data h).P 1 v) = bottom f (1/2) • ((data h).P 1 v) := by
  have hc := (data h).isolated 1 (right_mem_Icc.mpr zero_le_one)
  have he := DFunLike.congr_fun hc.shift_proj v
  change (data h).H 1 ((data h).P 1 v) -
    groundEnergy ((data h).H 1) • ((data h).P 1 v) = 0 at he
  rw [actual,energy] at he
  exact sub_eq_zero.mp he

/-- On each half-path, the true midpoint state is near a phase times
the common trial state. -/
theorem close (h : Separated f) (hf : Bounded f) (ha : Aligned f) (ht : 0 < T) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖ket (Motion.driven f T (T/2)) - z • ket (Hamming.vector n (1/2))‖ ≤
        2 * tolerance n T := by
  let v := ket (Motion.driven f T (T/2))
  let w := ket (Hamming.vector n (1/2))
  have hv : ‖v‖ = 1 := unit_ket (Motion.unit f ⟨by linarith,by linarith⟩)
  have hw : ‖w‖ = 1 := unit_ket (Hamming.normalized (ZeroStr n)
    (show (1/2:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num))
  have hc := (data h).isolated 1 (right_mem_Icc.mpr zero_le_one)
  have hp : ‖(data h).P 1 v‖ ≤ 1 := by
    refine ((data h).P 1).le_opNorm v |>.trans ?_
    rw [hv,mul_one]
    exact hc.proj_norm.le
  obtain ⟨z,hz⟩ := ground_distance h ha (projected h v)
  refine Phase.normalize hv hw z (d := tolerance n T) ?_
  refine (Phase.triangle v ((data h).P 1 v) (z • w)).trans (add_le_add ?_ ?_)
  · rw [norm_sub_rev]
    exact leakage h hf ht
  · exact hz.trans (mul_le_of_le_one_right (by unfold remainder; positivity) hp)

/-- The two actual trajectories meet up to global phase and a controlled error. -/
theorem matched (hn : 100 ≤ n) (ht : 0 < T) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ Real.sqrt (nrmSq
      (Motion.driven perturbedPot T (T/2) - z • IndependentRegister.run n T (T/2))) ≤
      4 * tolerance n T := by
  obtain ⟨z,hz,h1⟩ := close (marked hn) (marked_box n) (aligned_marked hn) ht
  obtain ⟨w,hw,h2⟩ := close (plain n) (plain_box n) (aligned_plain n) ht
  obtain ⟨c,hc,hb⟩ := Phase.align hz hw h1 h2
  rw [Motion.reference] at hb
  refine ⟨c,hc,?_⟩
  rw [← norm_ket,show 4 * tolerance n T = 2 * (2 * tolerance n T) by ring]
  exact hb

end Tracking

end Qatlib.Papers.AdiabPower02.MainResults.Physical
