/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.MarkedRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform readout guarantee at square-root cost

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Papers.LocAdiabSrch01.MainResults
open Qatlib.Papers.LocAdiabSrch01.MainResults.GapSchedule
open Qatlib.Papers.UnstrRandom10.MainResults.Physical
open Qatlib.Papers.AdiabPower02.GapExamples
variable {N n : ℕ} {s ε : ℝ}
open Qatlib.Papers.AdiabaticFail05.MainResults

namespace Lookup

/-- The inverse schedule moves from the first endpoint to the second and
its speed is the square of the actual gap multiplied by the accuracy parameter. -/
theorem clock (hn : 0 < n) (u : Reg n) (he : 0 < ε) :
    let R : ℝ := (2^n : ℕ)
    let T := localAdiabaticTime ε R
    let σ := Search.clock ε R
    σ 0 = 0 ∧ σ T = 1 ∧ ∀ t ∈ Set.Ioo (0:ℝ) T,
      HasDerivAt σ (ε * (Levels.separation (self_adjoint u (σ t)))^2) t := by
  have hN : (1 : ℕ) < 2^n := Nat.one_lt_pow (by omega) (by norm_num)
  have hR : (1:ℝ) < (↑(2^n : ℕ) : ℝ) := by exact_mod_cast hN
  have hT := (local_elapsed_time_pos he hR).le
  obtain ⟨h0,h1⟩ := elapsed_schedule_endpoints he hR
  refine ⟨(Search.clock_on (Set.left_mem_Icc.mpr hT)).trans h0,
    (Search.clock_on (Set.right_mem_Icc.mpr hT)).trans h1, ?_⟩
  intro t ht
  have hr := Search.clock_range he hR t
  rw [(energies hn u hr).2.2, searchGap, radicand (by linarith : (0:ℝ) < (↑(2^n : ℕ) : ℝ)),
    Real.sq_sqrt (gapSq_pos hR).le]
  exact Search.clock_rate he hR ht

/-- Actual search in continuous time. At the half-speed setting the error is at
most ε² and the time bound holds uniformly in the marked input. -/
theorem success (hn : 0 < n) (u : Reg n) (he : 0 < ε) :
    let R : ℝ := (2^n : ℕ)
    let T := localAdiabaticTime (ε/2) R
    let σ := Search.clock (ε/2) R
    0 < T ∧ T ≤ (2 * Real.pi / ε) * Real.sqrt R ∧
      Evolves (fun t => matrix u (σ t)) (trajectory u σ) T ∧
      trajectory u σ 0 = Uniform (Reg n) ∧
      1-ε^2 ≤ BornProb (trajectory u σ T) u := by
  have hN : (1 : ℕ) < 2^n := Nat.one_lt_pow (by omega) (by norm_num)
  have hR : (1:ℝ) < (↑(2^n : ℕ) : ℝ) := by exact_mod_cast hN
  have hR' : (2:ℝ) ≤ (↑(2^n : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ (2^n : ℕ) by omega)
  have ep : 0 < ε/2 := by positivity
  have r := solves u (Search.clock_continuous ep hR) (localAdiabaticTime (ε/2) (2^n : ℕ))
  refine ⟨local_elapsed_time_pos ep hR, ?_, r.1, r.2,
    (Search.accurate_search hN (labels n u) he).2.2⟩
  rw [time hn u, integral hn]
  exact (div_le_div_of_nonneg_right (delayIntegral_le hR') ep.le).trans_eq
    (by rw [div_div_eq_mul_div]; ring)

end Lookup

end Qatlib.Papers.AdiabPower02.MainResults.Physical
