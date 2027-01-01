/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Whole
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Stability
public import Qatlib.Papers.JohnsonWalk16.MainResults.SearchTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Asymptotic success at both stopping-time conventions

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

/-- Actual trials, allowing the marked subset, rate and stopping time to vary. -/
def samples (p rate time : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ w : JohnsonVertex n 3, p n = hit w (rate n) (time n)

/-- Such experiments exist for every choice of rates and times. -/
theorem realizable (rate time : ℕ → ℝ) : ∃ p, samples p rate time := by
  have h (n : ℕ) : ∃ x : ℝ, 6 ≤ n → ∃ w : JohnsonVertex n 3,
      x = hit w (rate n) (time n) := by
    by_cases hn : 6 ≤ n
    · obtain ⟨w⟩ := (connected (k:=3) (n:=n) (by omega)).nonempty
      exact ⟨_,fun _ => ⟨w,rfl⟩⟩
    exact ⟨0,fun e => (hn e).elim⟩
  choose p hp using h
  exact ⟨p,(eventually_ge_atTop 6).mono hp⟩

/-- The printed time from the approximate gap, read literally. -/
def nominal (n : ℕ) := Real.pi / SearchTime.reportedGap n

/-- The nominal time has precisely the scalar closed form from Section 2.4. -/
theorem nominal_exact (hn : 6 ≤ n) :
    nominal n = Real.pi / 2 * Real.sqrt ((n:ℝ)^3/6) :=
  SearchTime.search_time_exact (by exact_mod_cast (by omega : 0 < n))

/-- The previously established ratio limit uses the same physical vertex count. -/
theorem nominal_scale :
    Tendsto (fun n => nominal n / clock n) atTop (𝓝 1) := by
  refine SearchTime.search_time_asymptotic.congr' ?_
  filter_upwards [eventually_ge_atTop 6] with n hn
  have h : SearchTime.vertexCount n = n.choose 3 := by
    rw [SearchTime.vertexCount]
    linarith only [three_count (n:=n) (by omega)]
  rw [h]
  rfl

/-- Error due solely to moving the stopping time, in relative units. -/
theorem time_relative (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ t : ℝ) :
    |hit w γ t - hit w γ (clock n)| ≤ Real.pi * |t/clock n-1| := by
  refine (time_bound hn w γ t (clock n)).trans_eq ?_
  have hc := clock_pos hn
  have he : t-clock n = clock n*(t/clock n-1) := by field_simp
  rw [he,abs_mul,abs_of_pos hc,← mul_assoc (ρ (n.choose 3))]
  have h : ρ (n.choose 3)*clock n = Real.pi/2 := rho_clock (Nat.choose_pos (by omega))
  rw [h]
  ring

/-- At any asymptotically equivalent stopping time and asymptotically
negligible scaled detuning, physical success converges to one. -/
theorem robust {p rate time : ℕ → ℝ} (hs : samples p rate time)
    (hr : Tendsto (fun n => detuning n (rate n)) atTop (𝓝 0))
    (ht : Tendsto (fun n => time n/clock n) atTop (𝓝 1)) :
    Tendsto p atTop (𝓝 1) := by
  have h₀ : Tendsto (fun n => |time n / clock n - 1|) atTop (𝓝 0) := by
    simpa using (ht.sub_const 1).abs
  have h₁ : Tendsto (fun n => Real.pi * |time n / clock n - 1| +
      4*Real.pi*(ρ n + detuning n (rate n))) atTop (𝓝 0) := by
    simpa using (h₀.const_mul Real.pi).add ((rho_limit.add hr).const_mul (4*Real.pi))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ h₁
  filter_upwards [hs,eventually_ge_atTop 6] with n h hn
  obtain ⟨w,hw⟩ := h
  rw [Real.norm_eq_abs,hw]
  exact (abs_sub_le _ (hit w (rate n) (clock n)) _).trans
    (add_le_add (time_relative hn w _ _) (success hn w _))

/-- At the exact rate in (7) the scaled mismatch vanishes. -/
theorem matched : Tendsto (fun n : ℕ => detuning n (gammaC n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => 15*ρ n) atTop (𝓝 0) := by
    simpa using rho_limit.const_mul 15
  exact squeeze_zero' (Eventually.of_forall fun n => by unfold detuning; positivity)
    ((eventually_ge_atTop 6).mono fun _ hn => drift_bound hn) h

/-- The physical probability tends to one at either expression for the
stopping time in the paper. The conclusion is uniform in the chosen marks. -/
theorem high_success {p : ℕ → ℝ}
    (h : samples p (fun n => gammaC n) clock ∨ samples p (fun n => gammaC n) nominal) :
    Tendsto p atTop (𝓝 1) := by
  rcases h with h|h
  · refine robust h matched ?_
    refine tendsto_const_nhds.congr' ?_
    exact (eventually_ge_atTop 6).mono fun _ hn => (div_self (clock_pos hn).ne').symm
  exact robust h matched nominal_scale

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
