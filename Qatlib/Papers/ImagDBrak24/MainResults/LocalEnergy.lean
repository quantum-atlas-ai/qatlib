/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.PureFlow
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Energy and variance versus the number of terms

Equations (43)–(44) of arXiv:2412.04554v2 concern the Euclidean
operator norm. The estimates hold in any basis and at every time.
We keep the number of terms explicit: a uniform norm bound per term
and a linear term count give the stated system-size orders.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.LocalEnergy

open Matrix Filter
open scoped Matrix.Norms.L2Operator Asymptotics
open Qatlib.Papers.DoubleBracket22.MainResults.Model (Mat)
open Qatlib.Concepts.ImaginaryFlow.Normalize (State)
open Qatlib.Papers.RiemannQITE25.MainResults.PureState
open Qatlib.Papers.RiemannQITE25.MainResults.PureFlow

variable {d : ℕ} {H : Mat d} {v : State d}

/-- A normalized expectation has absolute value bounded by the operator norm. -/
theorem abs_energy (H : Mat d) (hv : ‖v‖ = 1) : |energy H v| ≤ ‖H‖ := by
  have hm : ‖toEuclideanLin H v‖ ≤ ‖H‖ * ‖v‖ := H.l2_opNorm_mulVec v
  have hi := norm_inner_le_norm v (toEuclideanLin H v) (𝕜 := ℂ)
  rw [hv, one_mul] at hi
  rw [hv, mul_one] at hm
  exact (Complex.abs_re_le_norm _).trans (hi.trans hm)

/-- Equation (43) including the actual second moment `⟨v,H²v⟩`. -/
theorem variance_bounds (hH : H.IsHermitian) (hv : ‖v‖ = 1) :
    let m := (inner ℂ v (toEuclideanLin H (toEuclideanLin H v))).re
    variance H v ≤ m ∧ m ≤ ‖H‖ ^ 2 := by
  intro m
  have hm : ‖toEuclideanLin H v‖ ≤ ‖H‖ * ‖v‖ := H.l2_opNorm_mulVec v
  rw [hv, mul_one] at hm
  constructor
  · rw [variance_second_moment hH hv]
    exact sub_le_self _ (sq_nonneg _)
  · unfold m
    rw [← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) v, inner_self_eq_norm_sq_to_K]
    change ((‖toEuclideanLin H v‖ : ℂ) ^ 2).re ≤ _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact pow_le_pow_left₀ (norm_nonneg _) hm _

/-- A fixed output state's energy changes by at most the perturbation norm,
with no requirement that the two operators commute. -/
theorem same_state_perturbation (A B : Mat d) (hv : ‖v‖ = 1) :
    |energy A v - energy B v| ≤ ‖A - B‖ := by
  have h := abs_energy (A - B) hv
  simpa only [energy, map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re] using h

/-- Two separately optimized energies also agree within the perturbation
norm if both states minimize their own operators over all unit vectors. -/
theorem minimum_perturbation (A B : Mat d) {u : State d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ha : ∀ w : State d, ‖w‖ = 1 → energy A u ≤ energy A w)
    (hb : ∀ w : State d, ‖w‖ = 1 → energy B v ≤ energy B w) :
    |energy A u - energy B v| ≤ ‖A - B‖ := by
  have h₁ := (abs_le.mp (same_state_perturbation A B hu)).1
  have h₂ := (abs_le.mp (same_state_perturbation A B hv)).2
  exact abs_le.mpr ⟨by linarith [hb u hu], by linarith [ha v hv]⟩

/-- Explicit cost of summing `m` terms of norm at most `C`. -/
theorem sum_bound {m : ℕ} (terms : Fin m → Mat d) {C : ℝ} (hc : ∀ i, ‖terms i‖ ≤ C) :
    ‖∑ i, terms i‖ ≤ m * C := by
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hc i)).trans_eq
    (by simp [nsmul_eq_mul]))

/-- The exact exponential trajectory satisfies both finite estimates,
regardless of the times used at different system sizes. -/
theorem ite_bounds {m : ℕ} (terms : Fin m → Mat d) (h : H = ∑ i, terms i)
    (hH : H.IsHermitian) {C : ℝ} (hc : ∀ i, ‖terms i‖ ≤ C)
    (hv : v ≠ 0) (t : ℝ) :
    let w := trajectory H v t
    |energy H w| ≤ m * C ∧ |variance H w| ≤ (m * C) ^ 2 := by
  intro w
  have hn : ‖w‖ = 1 := ite_norm H hv t
  have hr : ‖H‖ ≤ m * C := h.symm ▸ sum_bound terms hc
  have hb := variance_bounds hH hn
  rw [abs_of_nonneg (show 0 ≤ variance H w from sq_nonneg _)]
  exact ⟨(abs_energy H hn).trans hr, hb.1.trans (hb.2.trans (pow_le_pow_left₀ (norm_nonneg _) hr _))⟩

/-- Equation (44) with the term-count hypothesis separated from the
number of qubits and no restriction on the input family. -/
theorem size_orders (m : ℕ → ℕ) (H : ∀ n : ℕ, Mat (2 ^ n))
    (terms : ∀ n, Fin (m n) → Mat (2 ^ n)) (v : ∀ n : ℕ, State (2 ^ n)) (t : ℕ → ℝ)
    {C K : ℝ} (hc : 0 ≤ C)
    (hs : ∀ᶠ n in atTop, (m n : ℝ) ≤ K * n ∧ H n = ∑ i, terms n i ∧
      (H n).IsHermitian ∧ (∀ i, ‖terms n i‖ ≤ C) ∧ v n ≠ 0) :
    let w := fun n => trajectory (H n) (v n) (t n)
    (fun n => energy (H n) (w n)) =O[atTop] (fun n : ℕ => (n : ℝ)) ∧
    (fun n => variance (H n) (w n)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  intro w
  have he : ∀ᶠ n in atTop, |energy (H n) (w n)| ≤ K * C * n ∧
      |variance (H n) (w n)| ≤ (K * C * n) ^ 2 := by
    filter_upwards [hs] with n hn
    obtain ⟨hm, h, hH, hb, hv⟩ := hn
    have ht := ite_bounds (terms n) h hH hb hv (t n)
    have hl : (m n : ℝ) * C ≤ K * C * n :=
      (mul_le_mul_of_nonneg_right hm hc).trans_eq (by ring)
    exact ⟨ht.1.trans hl, ht.2.trans (pow_le_pow_left₀ (by positivity) hl _)⟩
  constructor
  · apply Asymptotics.IsBigO.of_bound (K * C)
    filter_upwards [he] with n hn
    simpa only [Real.norm_eq_abs, Nat.abs_cast] using hn.1
  · apply Asymptotics.IsBigO.of_bound ((K * C) ^ 2)
    filter_upwards [he] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n : ℝ)), ← mul_pow]
    exact hn.2

end Qatlib.Papers.ImagDBrak24.MainResults.LocalEnergy
