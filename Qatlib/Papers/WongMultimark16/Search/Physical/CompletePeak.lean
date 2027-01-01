/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.CompleteWindows
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A positive success floor and the exact duration scale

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

/-- Pointwise lower and upper clock constants are strictly positive. -/
theorem clock_pos (b : ℝ) : 0 < lowerClock b ∧ 0 < 2/(b^2+2) := by
  unfold lowerClock
  constructor <;> positivity

/-- Bounded scaled detuning gives constant success in time Θ(√(N/k))
with explicit constants independent of N. -/
theorem constant_success (hk : 0 < k) (hf : ∀ᶠ n in atTop, (f n).card = k)
    (hg : ∀ᶠ n in atTop, 0 < g n)
    (he : ∀ᶠ n in atTop, |mismatch n k (g n)| ≤ b) :
    ∀ᶠ n : ℕ in atTop, ∃ t : ℝ, lowerClock b*Real.sqrt ((n:ℝ)/k) ≤ t ∧
      t ≤ Real.pi*Real.sqrt ((n:ℝ)/k) ∧
      2/(b^2+2) ≤ chance (f n) (walk (search (f n) (g n)) t (start n)) := by
  let v := fun n : ℕ => peakTime (n*g n) (lastCoupling n k)
  have hf' := probability_eventually hk hf hg v
  have ht := bounded_peak (g := fun n : ℕ => (n:ℝ)*g n) (coupling_limit k)
    ((eventually_gt_atTop k).mono fun n hn => (overlap_range hk hn).1) he
  filter_upwards [hf',ht,eventually_gt_atTop k] with n hp hs hn
  have hc := (overlap_range hk hn).1
  have hw := reciprocal_clock (hk.trans hn) hk
  refine ⟨v n,?_,?_,hs.1.trans_eq hp.symm⟩
  · apply (mul_le_mul_iff_right₀ hc).mp
    rw [mul_left_comm,hw,mul_one]
    exact hs.2.1
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [mul_left_comm _ Real.pi,hw,mul_one]
  exact hs.2.2

/-- Conversely a constant success floor at any sequence of times
requires a bounded scaled detuning. -/
theorem constant_necessary (hk : 0 < k) (hf : ∀ᶠ n in atTop, (f n).card = k)
    (hg : ∀ᶠ n in atTop, 0 < g n) (ha : 0 < a)
    (hs : ∀ᶠ n in atTop, a ≤ chance (f n) (walk (search (f n) (g n)) (u n) (start n))) :
    ∀ᶠ n in atTop, |mismatch n k (g n)| ≤ max 1 (8/(a/2)) := by
  have hh : ∀ᶠ n in atTop, a ≤ binaryProbability (n*g n) (lastCoupling n k) (u n) := by
    filter_upwards [hs,probability_eventually hk hf hg u] with n hn he
    exact hn.trans_eq he
  refine success_controls (coupling_limit k) ?_ (scaled_pos hg) ha hh
  filter_upwards [eventually_gt_atTop k] with n hn
  exact ⟨(overlap_range hk hn).1,(overlap_range hk hn).2.le⟩

end Complete

end Qatlib.Papers.WongMultimark16.Search.Physical
