/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.CompleteExamples
public import Qatlib.Papers.WongMultimark16.Search.Physical.ConstantPeak
public import Qatlib.Papers.WongMultimark16.Search.Physical.RateWindow
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact asymptotic window for arbitrary fixed-size accepted sets

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {n k : ℕ} {F : Finset (Fin n)} {a b c γ β t ω : ℝ} {x y : EuclideanSpace ℂ (Fin n)}


namespace Complete

variable {f : (n : ℕ) → Finset (Fin n)} {g u : ℕ → ℝ}

/-- The relevant rate error for a given number of marks. -/
def mismatch (n k : ℕ) (γ : ℝ) :=
  scaledError (n*γ) (lastCoupling n k)

/-- The scaled error is N^(3/2)(γ−1/N)/√k. -/
theorem mismatch_eq (hn : 0 < n) (hk : 0 < k) (γ : ℝ) :
    mismatch n k γ = Real.sqrt n * ((n:ℝ)*γ-1) * ρ k := by
  rw [mismatch,scaledError,lastCoupling,ρ,ρ]
  field_simp

/-- The duration scale is √(N/k), expressed in physical units. -/
theorem reciprocal_clock (hn : 0 < n) (hk : 0 < k) :
    lastCoupling n k * Real.sqrt ((n:ℝ)/k) = 1 := by
  have he := last_clock hn hk
  rw [last_time_eq,mul_left_comm] at he
  exact mul_left_cancel₀ (by positivity : Real.pi/2 ≠ 0) (he.trans (mul_one _).symm)

/-- For a fixed positive count the general and the printed windows coincide. -/
theorem mismatch_iff (hk : 0 < k) :
    Tendsto (fun n => mismatch n k (g n)) atTop (𝓝 0) ↔ Tuned 1 g := by
  constructor
  · intro h
    have he := h.const_mul (Real.sqrt k)
    rw [mul_zero] at he
    apply he.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [mismatch_eq hn hk,mul_left_comm,sqrt_rho hk,mul_one]
  · intro h
    unfold Tuned at h
    have he := h.mul_const (ρ k)
    rw [zero_mul] at he
    exact he.congr' ((eventually_gt_atTop 0).mono fun n hn => (mismatch_eq hn hk _).symm)

/-- The full graph and its exact scalar probability agree for every
sufficiently large physical size. -/
theorem probability_eventually (hk : 0 < k) (hf : ∀ᶠ n in atTop, (f n).card = k)
    (hg : ∀ᶠ n in atTop, 0 < g n) (u : ℕ → ℝ) :
    (fun n => chance (f n) (walk (search (f n) (g n)) (u n) (start n))) =ᶠ[atTop]
      (fun n => binaryProbability (n*g n) (lastCoupling n k) (u n)) := by
  filter_upwards [hf,hg,eventually_gt_atTop k] with n hn hp hc
  have h := model (hk.trans hc) hk hn (g n)
  exact h.probability (mul_pos (by exact_mod_cast hk.trans hc) hp)
    (overlap_range hk hc).1 (u n)

/-- The initial overlap tends to zero for fixed positive count. -/
theorem coupling_limit (k : ℕ) : Tendsto (fun n => lastCoupling n k) atTop (𝓝 0) := by
  simpa only [lastCoupling,mul_zero] using rho_limit.const_mul (Real.sqrt k)

/-- The dimensionless hopping rate is eventually positive. -/
theorem scaled_pos (hg : ∀ᶠ n in atTop, 0 < g n) :
    ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ)*g n := by
  filter_upwards [hg,eventually_gt_atTop 0] with n h hn
  positivity

/-- The printed precision is necessary at every observation time. -/
theorem any_time (hk : 0 < k) (hf : ∀ᶠ n in atTop, (f n).card = k)
    (hg : ∀ᶠ n in atTop, 0 < g n)
    (hs : Tendsto (fun n => chance (f n) (walk (search (f n) (g n)) (u n) (start n)))
      atTop (𝓝 1)) : Tuned 1 g := by
  have ht := hs.congr' (probability_eventually hk hf hg u)
  refine (mismatch_iff hk).mp (unit_requires (coupling_limit k) ?_ (scaled_pos hg) ht)
  filter_upwards [eventually_gt_atTop k] with n h
  exact ⟨(overlap_range hk h).1,(overlap_range hk h).2.le⟩

/-- Necessity and sufficiency at the prescribed time for every fixed k.
The chosen vertex sets may change arbitrarily with N. -/
theorem unit_iff (hk : 0 < k) (hf : ∀ᶠ n in atTop, (f n).card = k)
    (hg : ∀ᶠ n in atTop, 0 < g n) :
    Tendsto (fun n => chance (f n) (walk (search (f n) (g n)) (lastTime n k) (start n)))
      atTop (𝓝 1) ↔ Tuned 1 g := by
  refine ⟨any_time hk hf hg,fun ht => ?_⟩
  refine (tuned_clock (coupling_limit k) ?_ (scaled_pos hg) ?_
    ((mismatch_iff hk).mpr ht)).congr' (probability_eventually hk hf hg _).symm
  · exact (eventually_gt_atTop k).mono (fun n hn => (overlap_range hk hn).1)
  exact (eventually_gt_atTop 0).mono (fun n hn => last_clock hn hk)

end Complete

end Qatlib.Papers.WongMultimark16.Search.Physical
