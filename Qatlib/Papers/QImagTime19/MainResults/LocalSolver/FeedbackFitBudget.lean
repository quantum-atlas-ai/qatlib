/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.FitFeedback
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit accuracy for actual QITE fitting from exact moments

The feedback controller reads each visited state and solves a real
fit on its local domain. In the worst-case budget the coefficient for
ideal-only clustering uses the full dimension `2^N`. This removes any
circular dependence on the radius at the cost of a large dependence on `N`.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open scoped ComplexOrder
open LatticeSupport Resource.PauliTable RealFit CorrelationStep
open LatticeEvolution (index radius propagate)
open Qatlib.Foundations.PureStateMath (HamiltonianEvolution hamiltonianEvolution_unitary)

namespace PauliFit

variable {N m n d k : ℕ}

variable [NeZero m] {p : Fin N ↪ (Fin d → ℤ)} {S : Fin m → Finset (Fin N)}
    {H : Fin m → Matrix (Bits N) (Bits N) ℂ} {ψ : State (Bits N)} {C β v ε : ℝ}

/-- The explicit local controller meets both feedback estimates using
exact moments at the actual inputs. No normal solution is assumed. -/
theorem feedback_bounds (rule : FitRule)
    (hs : ∀ i, Supported (S i) (H i)) (hk : ∀ i, (S i).card ≤ k)
    (hh : ∀ i, (H i).IsHermitian) (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1)
    (hβ : 0 ≤ β) (hn : 0 < n) (ht : 2*β ≤ n) (hv : 0 ≤ v) :
    let T := regions p S v
    let Φ := trotterSeq H (β/n) ψ
    let Y := feedbackRun T rule (terms T H) (β/n) ψ
    let δ := 2 * Real.sqrt 2 * Real.exp (-v / (2*C))
    let q := min N (k * (2 * ⌊v⌋₊ + 1)^d)
    let R := m * β^2 / n * rule.rate (2^q)
    ((∀ s < n*m, Clustering p C (Φ s)) →
      ‖Φ (n*m) - Y (n*m)‖ ≤
        (8 * (n*m:ℕ) * δ + R) * Real.exp (feedbackExponent (2^q) * β * m)) ∧
    ((∀ s < n*m, Clustering p C (Y s)) →
      ‖Φ (n*m) - Y (n*m)‖ ≤ ((n*m:ℕ) * δ + R) * Real.exp (2 * β * m)) := by
  intro T Φ Y δ q R
  let μ := fun s => moments (T s) (marginal (T s) (Y s))
  let b := fromMoments T rule (terms T H) (β/n) μ
  have he : Y = qiteSeq (schedule T (β/n) b) ψ := feedback_schedule _ _ _ _ _
  have hτ : |β / (n:ℝ)| ≤ 1/2 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity : (0:ℝ) < n)]
    linarith
  rw [he]
  refine feedback_trajectory rule hs hk hh hH hψ hβ hn ht hv b ?_
  intro s _
  have hy : ‖Y s‖ = 1 := by rw [he]; exact schedule_norm _ _ _ hψ s
  have hb : b s = solution (T s) rule (terms T H s) (β/n) (marginal (T s) (Y s)) := by
    dsimp only [b, fromMoments, μ]
    rw [recovery]
  have h := solution_spec (T s) rule hy (term_hermitian _ (hh (index m s)))
    (term_bound _ (hH _)) hτ
  rw [← he, hb]
  exact ⟨h.1, h.2.1⟩

omit [NeZero m] in
/-- A finite cycle count pays the requested half-budget for every
domain with at most `N` sites. -/
theorem cycles_budget (rule : FitRule) (N m : ℕ) (β : ℝ) (hε : 0 < ε) :
    let n := cycles rule N m β ε
    0 < n ∧ 2*β ≤ n ∧ ∀ q ≤ N, m * β^2 / n * rule.rate (2^q) ≤ ε/2 := by
  intro n
  have hn : 0 < n := Nat.succ_le_iff.mp (le_max_left _ _)
  have ht : 2*β ≤ n := (Nat.le_ceil _).trans (by
    exact_mod_cast (show ⌈2*β⌉₊ ≤ n from (le_max_left _ _).trans (le_max_right _ _)))
  have hb : 2 * m * β^2 * rule.rate (2^N) ≤ n * ε := by
    apply (div_le_iff₀ hε).mp
    exact (Nat.le_ceil _).trans (by
      exact_mod_cast (show ⌈2 * m * β^2 * rule.rate (2^N) / ε⌉₊ ≤ n from
        (le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨hn, ht, fun q hq => ?_⟩
  have h := (mul_le_mul_of_nonneg_left (rule.rate_mono (Nat.pow_le_pow_right (by decide) hq))
    (by positivity : 0 ≤ 2 * m * β^2)).trans hb
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < n)]
  linarith only [h]

/-- Target error under ideal-only clustering. The factor `8` on the
localization error is paid explicitly by using `ε/(16B)` for the
radius, where `B` is the conservative amplification factor. The actual
states drive the fits throughout. -/
theorem feedback_calibrated (rule : FitRule) (p : Fin N ↪ (Fin d → ℤ))
    (hs : ∀ i, Supported (S i) (H i)) (hk : ∀ i, (S i).card ≤ k)
    (hh : ∀ i, (H i).IsHermitian) (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1)
    (hC : 0 < C) (hβ : 0 ≤ β) (hε : 0 < ε) :
    let B := Real.exp (feedbackExponent (2^N) * β * m)
    let n := cycles rule N m β (ε/B)
    let v := radius C n m (ε/(16*B))
    let T := regions p S v
    let Φ := trotterSeq H (β/n) ψ
    let Y := feedbackRun T rule (terms T H) (β/n) ψ
    (∀ s < n*m, Clustering p C (Φ s)) → ‖Φ (n*m) - Y (n*m)‖ ≤ ε := by
  intro B n v T Φ Y hc
  have hB : 0 < B := Real.exp_pos _
  obtain ⟨hn, ht, hb⟩ := cycles_budget rule N m β (show 0 < ε/B by positivity)
  let q := min N (k * (2 * ⌊v⌋₊ + 1)^d)
  have hq : q ≤ N := min_le_left _ _
  have hr := (feedback_bounds (p := p) (C := C) rule hs hk hh hH hψ hβ hn ht
    (show 0 ≤ v from le_max_left _ _)).1 hc
  have hl := LatticeEvolution.budget (m := m) hC hn (by positivity : 0 < ε / (16*B))
  have hx : Real.exp (feedbackExponent (2^q) * β * m) ≤ B := by
    dsimp only [B]
    gcongr
    exact feedbackExponent_mono (Nat.pow_le_pow_right (by decide) hq)
  refine hr.trans (le_trans (mul_le_mul ?_ hx (Real.exp_pos _).le
    (show 0 ≤ ε / B by positivity)) (div_mul_cancel₀ ε hB.ne').le)
  have he : 8 * (ε / (16 * B)) + ε / B / 2 = ε/B := by ring
  refine le_trans ?_ he.le
  rw [mul_assoc 8]
  exact add_le_add (mul_le_mul_of_nonneg_left hl (by norm_num)) (hb q hq)

/-- Target error under clustering along the actual measured trajectory.
Here the amplification is `exp(2βm)` and the localization loss is one. -/
theorem measured_calibrated (rule : FitRule) (p : Fin N ↪ (Fin d → ℤ))
    (hs : ∀ i, Supported (S i) (H i)) (hk : ∀ i, (S i).card ≤ k)
    (hh : ∀ i, (H i).IsHermitian) (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1)
    (hC : 0 < C) (hβ : 0 ≤ β) (hε : 0 < ε) :
    let B := Real.exp (2 * β * m)
    let n := cycles rule N m β (ε/B)
    let v := radius C n m ((ε/B)/2)
    let T := regions p S v
    let Φ := trotterSeq H (β/n) ψ
    let Y := feedbackRun T rule (terms T H) (β/n) ψ
    (∀ s < n*m, Clustering p C (Y s)) → ‖Φ (n*m) - Y (n*m)‖ ≤ ε := by
  intro B n v T Φ Y hc
  have hB : 0 < B := Real.exp_pos _
  obtain ⟨hn, ht, hb⟩ := cycles_budget rule N m β (show 0 < ε/B by positivity)
  let q := min N (k * (2 * ⌊v⌋₊ + 1)^d)
  have hr := (feedback_bounds (p := p) (C := C) rule hs hk hh hH hψ hβ hn ht
    (show 0 ≤ v from le_max_left _ _)).2 hc
  have hl := LatticeEvolution.budget (m := m) hC hn (by positivity : 0 < ε / B / 2)
  have he := (add_le_add hl (hb q (min_le_left _ _))).trans_eq (add_halves _)
  exact hr.trans ((mul_le_mul_of_nonneg_right he hB.le).trans_eq (div_mul_cancel₀ ε hB.ne'))

end PauliFit

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
