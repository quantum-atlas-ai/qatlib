/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LocAdiabSrch01.MainResults.SearchProbability
public import Qatlib.Papers.LocAdiabSrch01.MainResults.MainResult.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Readout, marked action and runtime of the same evolution

At the original speed parameter `ε` of [RolandCerf2002], the ratio of
runtime to `√N` tends to `π/(2ε)`. The direct finite-time estimate here
guarantees success at least `1/(1+4ε²)`. Choosing parameter `ε/2` instead
certifies error at most `ε²` with limiting ratio `π/ε`. Both costs are
continuous Hamiltonian time. The marked-term action is the integral of
the oracle coefficient of the same stopped clock over the physical run.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LocAdiabSrch01.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open GapSchedule
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

open Filter
open scoped Topology

variable {R ε T : ℝ}

private theorem loss_uniform (hR : 1 < R) (ε : ℝ) :
    1 / (1 + 4 * ε^2) ≤ 1 - loss R ε := by
  let x := 4 * ε^2 * ((R-1)/R)
  have h : 0 < R := by linarith
  have hp : 0 < (R-1)/R := div_pos (by linarith) h
  have hx : 0 ≤ x := by unfold x; positivity
  have hb : x ≤ 4 * ε^2 := mul_le_of_le_one_right (by positivity)
    ((div_le_one h).mpr (by linarith))
  have he : 1 - loss R ε = 1/(1 + x) := by
    change 1 - x/(1+x) = 1/(1+x)
    field_simp
    ring
  rw [he]
  exact one_div_le_one_div_of_le (by positivity) (add_le_add_right hb 1)

/-- For the same clock which generates `run`, integration of the
marked-projector coefficient gives exactly one half of the elapsed time. -/
theorem clock_action (hε : 0 < ε) (hR : 1 < R) :
    (∫ t in (0:ℝ)..localAdiabaticTime ε R, clock ε R t) = localAdiabaticTime ε R / 2 := by
  rw [← elapsed_schedule_marked_action hε hR]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (local_elapsed_time_pos hε hR).le]
  exact fun _ ht => clock_on ht

/-- The source clock itself, with both continuous-time costs and a uniform
lower bound on the actual success probability for each marked item. -/
theorem local_guarantee (hN : 1 < N) (m : Fin N) (hε : 0 < ε) :
    let T := localAdiabaticTime ε N
    0 < T ∧ (∫ t in (0:ℝ)..T, clock ε N t) = T/2 ∧
      1/(1+4*ε^2) ≤ BornProb (run m (clock ε N) T) m := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  exact ⟨local_elapsed_time_pos hε hn, clock_action hε hn,
    (loss_uniform hn ε).trans (local_readout hN m hε)⟩

/-- Error at most `ε²` from the explicit half-speed clock. -/
theorem accurate_search (hN : 1 < N) (m : Fin N) (hε : 0 < ε) :
    let T := localAdiabaticTime (ε/2) N
    T = 2 * localAdiabaticTime ε N ∧
      (∫ t in (0:ℝ)..T, clock (ε/2) N t) = T/2 ∧
      1-ε^2 ≤ BornProb (run m (clock (ε/2) N) T) m := by
  obtain ⟨_, hw, hp⟩ := local_guarantee hN m (by positivity : 0 < ε/2)
  refine ⟨?_, hw, le_trans ?_ hp⟩
  · unfold localAdiabaticTime
    ring
  · rw [le_div_iff₀ (by positivity : 0 < 1+4*(ε/2)^2)]
    nlinarith [sq_nonneg (ε^2)]

/-- The reciprocal accuracy factor explicitly appears in both asymptotic
runtime constants. The equality in Eq. (19) is an asymptotic statement. -/
theorem runtime_ratios (hε : 0 < ε) :
    Tendsto (fun n : ℕ => localAdiabaticTime ε n / Real.sqrt n) atTop
        (𝓝 (Real.pi / (2 * ε))) ∧
    Tendsto (fun n : ℕ => localAdiabaticTime (ε/2) n / Real.sqrt n) atTop
        (𝓝 (Real.pi / ε)) := by
  refine ⟨(MainResult.source_local_adiabatic_time_asymptotic hε).comp
    tendsto_natCast_atTop_atTop, ?_⟩
  have he := MainResult.source_local_adiabatic_time_asymptotic (by positivity : 0 < ε/2)
  rw [show 2 * (ε/2) = ε by ring] at he
  exact he.comp tendsto_natCast_atTop_atTop

/-- The linear clock also gives a real readout guarantee at the
global runtime budget of Eq. (15). -/
theorem linear_guarantee (hN : 1 < N) (m : Fin N) (hε : 0 < ε)
    (hT : (N:ℝ)/ε ≤ T) : 1/(1+4*ε^2) ≤ BornProb (run m (fun t => t/T) T) m := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hT
  refine le_trans ?_ ((loss_uniform hn _).trans (linear_readout hN m ht))
  apply one_div_le_one_div_of_le (by positivity)
  have he : (N:ℝ)/T ≤ ε := (div_le_iff₀ ht).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp hT)
  gcongr

end Qatlib.Papers.LocAdiabSrch01.MainResults.Search
