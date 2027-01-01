/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Inverse
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Conversion
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Limits
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An if and only if precision criterion for high physical success

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {n : ℕ} {v w : JohnsonVertex n 3} {t γ E β δ ε a b : ℝ}

open CubicSpectrum

/-- In the time-independent setting, near-perfect success forces the
relative mismatch in search units to tend to zero, regardless of the time. -/
theorem necessary {p rate time : ℕ → ℝ} (h : samples p rate time) (hp : Tendsto p atTop (𝓝 1)) :
    Tendsto (fun n => detuning n (rate n)) atTop (𝓝 0) := by
  have hm : Tendsto (fun n => Real.sqrt (1 - p n)) atTop (𝓝 0) := by
    simpa using (hp.const_sub 1).sqrt
  have hb : Tendsto (fun n : ℕ => 20*ρ n + 12*Real.sqrt (1-p n)) atTop (𝓝 0) := by
    simpa using (rho_limit.const_mul 20).add (hm.const_mul 12)
  apply squeeze_zero' (Eventually.of_forall fun _ => detuning_nonneg _ _) _ hb
  filter_upwards [h,eventually_ge_atTop 16,hp.eventually
    (le_mem_nhds (show 1/4 < (1:ℝ) by norm_num))] with n hn hl hq
  obtain ⟨w,hw⟩ := hn
  rw [hw] at hq ⊢
  exact inverse hl w _ _ hq

/-- The scaled detuning vanishes exactly when the error relative to (7)
is little-o of the negative five-halves power of the ground-set size. -/
theorem equivalent (rate : ℕ → ℝ) :
    Tendsto (fun n => detuning n (rate n)) atTop (𝓝 0) ↔
    Tendsto (fun n => offset n (rate n)) atTop (𝓝 0) := by
  constructor
  · intro h
    have hh : Tendsto (fun n => 4 * (detuning n (rate n) + detuning n (gammaC n)))
        atTop (𝓝 0) := by simpa using (h.add matched).const_mul 4
    exact squeeze_zero' (Eventually.of_forall fun n => by unfold offset; positivity)
      ((eventually_ge_atTop 6).mono fun n hn => to_offset hn (rate n)) hh
  intro h
  have hh : Tendsto (fun n => 18 * offset n (rate n) + detuning n (gammaC n))
      atTop (𝓝 0) := by simpa using (h.const_mul 18).add matched
  exact squeeze_zero' (Eventually.of_forall fun _ => detuning_nonneg _ _)
    ((eventually_ge_atTop 6).mono fun n hn => from_offset hn (rate n)) hh

/-- At either asymptotically equivalent timing convention, the stated precision
is necessary and sufficient on actual graphs. The observed vertex may vary with n. -/
theorem precision {p rate time : ℕ → ℝ} (h : samples p rate time)
    (ht : Tendsto (fun n => time n/clock n) atTop (𝓝 1)) :
    Tendsto p atTop (𝓝 1) ↔
      Tendsto (fun n => |rate n - (1/(3*(n:ℝ)) + 7/(6*(n:ℝ)^2))| *
        ((n:ℝ)^2 * Real.sqrt n)) atTop (𝓝 0) := by
  exact ⟨fun hp => (equivalent rate).mp (necessary h hp),
    fun hr => robust h ((equivalent rate).mpr hr) ht⟩

/-- Even if measurement times are optimized separately for each size,
convergence to unit success is possible exactly at this rate resolution. -/
theorem possible (rate : ℕ → ℝ) :
    (∃ p time, samples p rate time ∧ Tendsto p atTop (𝓝 1)) ↔
      Tendsto (fun n => offset n (rate n)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨p,t,h,hp⟩
    exact (equivalent rate).mp (necessary h hp)
  intro h
  obtain ⟨p,hp⟩ := realizable rate nominal
  exact ⟨p,nominal,hp,robust hp ((equivalent rate).mpr h) nominal_scale⟩

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
