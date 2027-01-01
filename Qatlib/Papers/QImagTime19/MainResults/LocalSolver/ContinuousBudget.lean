/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.NormalizedRate
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.TransportedReadout
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.FeedbackFitBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Joint QITE accuracy relative to the continuous state

A product approximation and a feedback approximation must use the
same term order, step count and step size. The choice below budgets
the two errors separately. The noisy polar controller is evaluated
on the states it actually prepares.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open LatticeSupport CorrelationStep
open LatticeEvolution (radius)

namespace NormalizedProduct

variable {N n m k d : ℕ} [NeZero m] {C β ε v : ℝ} {p : Fin N ↪ (Fin d → ℤ)}
    {S : Fin m → Finset (Fin N)} {H : Fin m → Matrix (Bits N) (Bits N) ℂ}
    {ψ : State (Bits N)}

section General

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Sufficient cycle count for the requested product error, also
ensuring a positive count and the small-step condition `2β ≤ n`. -/
def productCycles (G : Fin m → Matrix ι ι ℂ) (β ε : ℝ) : ℕ :=
  max 1 (max ⌈2*β⌉₊ ⌈coefficient (factors G) β * β / ε⌉₊)

/-- The product budget is valid at this count and all larger counts,
so that independent implementation requirements can also be met. -/
theorem product_budget (G : Fin m → Matrix ι ι ℂ) {x : State ι} (hx : ‖x‖ = 1)
    (hβ : 0 ≤ β) (hε : 0 < ε) (hn : productCycles G β ε ≤ n) :
    0 < n ∧ 2*β ≤ n ∧
    ‖imaginaryStep (∑ i, G i) β x - trotterSeq G (β/n) x (n*m)‖ ≤ ε := by
  have hp : 0 < n := (show 1 ≤ n from (le_max_left _ _).trans hn)
  have ht : 2*β ≤ n := (Nat.le_ceil _).trans (by
    exact_mod_cast (show ⌈2*β⌉₊ ≤ n from
      (le_max_left _ _).trans ((le_max_right _ _).trans hn)))
  have hc : coefficient (factors G) β * β / ε ≤ n := (Nat.le_ceil _).trans (by
    exact_mod_cast (show ⌈coefficient (factors G) β * β / ε⌉₊ ≤ n from
      (le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  refine ⟨hp, ht, ?_⟩
  rw [norm_sub_rev]
  refine (chronological_error G β hx hp).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ β/n), ← mul_div_assoc,
    div_le_iff₀ (by positivity : (0:ℝ) < n), mul_comm ε]
  exact (div_le_iff₀ hε).mp hc

/-- Transfer any error estimate for the normalized trajectory to the
true normalized exponential of the sum with the same step count. -/
theorem joint_budget (G : Fin m → Matrix ι ι ℂ) {x y : State ι} (hx : ‖x‖ = 1)
    (hβ : 0 ≤ β) (hε : 0 < ε) (hn : productCycles G β (ε/2) ≤ n)
    (hy : ‖trotterSeq G (β/n) x (n*m) - y‖ ≤ ε/2) :
    ‖imaginaryStep (∑ i, G i) β x - y‖ ≤ ε := by
  have hp := (product_budget G hx hβ (half_pos hε) hn).2.2
  exact (norm_sub_le_norm_sub_add_norm_sub _ (trotterSeq G (β/n) x (n*m)) _).trans
    ((add_le_add hp hy).trans_eq (add_halves _))

end General

/-- The noisy feedback run approximates the continuous target. The
chosen input tolerance is tested against the actual marginal at each
visited state. Only the ideal trajectory must satisfy clustering. -/
theorem noisy_continuous (p : Fin N ↪ (Fin d → ℤ))
    (hs : ∀ i, Supported (S i) (H i)) (hH : ∀ i, ‖H i‖ ≤ 1)
    (hψ : ‖ψ‖ = 1) (hC : 0 < C) (hβ : 0 ≤ β) (hε : 0 < ε) :
    let n := productCycles H β (ε/2)
    let W := transportWeight N n m β
    let T := regions p S (feedbackRadius C W (ε/2))
    (∀ s < n*m, Clustering p C (trotterSeq H (β/n) ψ s)) →
    ∀ read : Reconstruction T,
      let Y := feedback T (terms T H) (β/n) ψ read
      (∀ s < n*m, traceDist (read s (marginal (T s) (Y s))) (marginal (T s) (Y s)) ≤
        feedbackTolerance W (ε/2)) →
      ‖imaginaryStep (∑ i, H i) β ψ - Y (n*m)‖ ≤ ε := by
  intro n W T hc read Y hr
  obtain ⟨hn, ht, -⟩ := product_budget H hψ hβ (half_pos hε) le_rfl
  exact joint_budget H hψ hβ hε le_rfl
    (transported_target hs hH hψ hC hβ hn ht (half_pos hε) hc read hr)

/-- Finite continuous-state error for the real fitted feedback process.
The first term is the product defect. The remaining terms are
localization and fitting errors after propagation. -/
theorem continuous_error (rule : FitRule)
    (hs : ∀ i, Supported (S i) (H i)) (hk : ∀ i, (S i).card ≤ k)
    (hh : ∀ i, (H i).IsHermitian) (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1)
    (hβ : 0 ≤ β) (hn : 0 < n) (ht : 2*β ≤ n) (hv : 0 ≤ v) :
    let T := regions p S v
    let Φ := trotterSeq H (β/n) ψ
    let Y := PauliFit.feedbackRun T rule (terms T H) (β/n) ψ
    let x := imaginaryStep (∑ i, H i) β ψ
    let P := coefficient (factors H) β * |β/n|
    let δ := 2 * Real.sqrt 2 * Real.exp (-v / (2*C))
    let q := min N (k * (2 * ⌊v⌋₊ + 1)^d)
    let R := m * β^2 / n * rule.rate (2^q)
    ((∀ s < n*m, Clustering p C (Φ s)) →
      ‖x - Y (n*m)‖ ≤ P +
        (8 * (n*m:ℕ) * δ + R) * Real.exp (feedbackExponent (2^q) * β * m)) ∧
    ((∀ s < n*m, Clustering p C (Y s)) →
      ‖x - Y (n*m)‖ ≤ P + ((n*m:ℕ) * δ + R) * Real.exp (2 * β * m)) := by
  intro T Φ Y x P δ q R
  have hp : ‖x - Φ (n*m)‖ ≤ P := by rw [norm_sub_rev]; exact chronological_error H β hψ hn
  have h := PauliFit.feedback_bounds (p := p) (C := C) rule hs hk hh hH hψ hβ hn ht hv
  have he := norm_sub_le_norm_sub_add_norm_sub x (Φ (n*m)) (Y (n*m))
  exact ⟨fun hc => he.trans (add_le_add hp (h.1 hc)), fun hc => he.trans (add_le_add hp (h.2 hc))⟩

end NormalizedProduct

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
