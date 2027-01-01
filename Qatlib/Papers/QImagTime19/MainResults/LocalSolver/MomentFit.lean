/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.FitTrajectory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From exact Pauli moments to a controlled QITE run

The local solver needs one table of exact moments per ideal input in
the Trotter sequence. The gates then run on the approximate states.
Half the error budget goes to localization and half to the fitted
pulses. The explicit worst-case choice of cycle count uses the full
register dimension and is an existence bound. The sharper estimate
can use the actual support budget.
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

/-- Convert exact local Pauli moments into a coefficient sequence for
the chosen fitting rule. No amplitudes outside a domain are requested. -/
def fromMoments (T : ℕ → Finset (Fin N)) (rule : FitRule) (A : Table T) (τ : ℝ)
    (μ : ∀ s, Label (T s) → ℂ) : ∀ s, Label (T s) → ℝ :=
  fun s => solution (T s) rule (A s) τ (reconstruct (T s) (μ s))

/-- A sufficient cycle count even when the neighborhoods reach the
whole system. Its exponential dependence on `N` is explicit. -/
def cycles (rule : FitRule) (N m : ℕ) (β ε : ℝ) : ℕ :=
  max 1 (max ⌈2 * β⌉₊ ⌈2 * m * β^2 * rule.rate (2^N) / ε⌉₊)

variable [NeZero m] {p : Fin N ↪ (Fin d → ℤ)} {S : Fin m → Finset (Fin N)}
    {H : Fin m → Matrix (Bits N) (Bits N) ℂ} {ψ : State (Bits N)} {C β ε : ℝ}

/-- Exact moment tables of the ideal states suffice for the requested
accuracy if the indicated fitting overhead fits in half the budget.
The real normal solutions are constructed by the local solver. -/
theorem accuracy (rule : FitRule)
    (hs : ∀ i, Supported (S i) (H i)) (hk : ∀ i, (S i).card ≤ k)
    (hh : ∀ i, (H i).IsHermitian) (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1)
    (hC : 0 < C) (hβ : 0 ≤ β) (hn : 0 < n) (ht : 2*β ≤ n) (hε : 0 < ε)
    (hc : ∀ s < n*m, Clustering p C (trotterSeq H (β/n) ψ s))
    (hcost : let v := radius C n m (ε/2)
      let q := min N (k * (2 * ⌊v⌋₊ + 1)^d)
      2 * m * β^2 * rule.rate (2^q) ≤ n * ε) :
    let v := radius C n m (ε/2)
    let T := regions p S v
    let τ := β / n
    let Φ := trotterSeq H τ ψ
    let μ := fun s => moments (T s) (marginal (T s) (Φ s))
    let b := fromMoments T rule (terms T H) τ μ
    let U := schedule T τ b
    (∀ s < n*m, U s ∈ Matrix.unitaryGroup (Bits N) ℂ ∧
      ActsOnAtMost (min N (k * (2 * ⌊v⌋₊ + 1)^d)) (U s) ∧
      ∀ a, loss (family (T s)) (Φ s) (target (T s) rule (terms T H s) τ (Φ s)) (b s) ≤
        loss (family (T s)) (Φ s) (target (T s) rule (terms T H s) τ (Φ s)) a) ∧
    ‖Φ (n*m) - qiteSeq U ψ (n*m)‖ ≤ ε := by
  intro v T τ Φ μ b U
  let q := min N (k * (2 * ⌊v⌋₊ + 1)^d)
  have hτ : |τ| ≤ 1/2 := by
    dsimp only [τ]
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity : (0:ℝ) < n)]
    linarith
  have hb (s : ℕ) :
      let P := family (T s)
      let Δ := target (T s) rule (terms T H s) τ (Φ s)
      system P (Φ s) *ᵥ b s = rhs P (Φ s) Δ ∧
      ‖FitDirection.generator (test (T s)) (b s)‖ ≤ Real.sqrt ((2:ℝ)^(T s).card) * Real.exp 1 ∧
      ∀ a, loss P (Φ s) Δ (b s) ≤ loss P (Φ s) Δ a := by
    dsimp only [b, fromMoments, μ]
    rw [recovery]
    exact solution_spec (T s) rule (trotterSeq_norm_eq_one H τ hψ s)
      (term_hermitian _ (hh (index m s))) (term_bound _ (hH _)) hτ
  have hr := trajectory rule hs hk hh hH hψ hβ hn ht (show 0 ≤ v from le_max_left _ _) hc b
    (fun s _ => ⟨(hb s).1, (hb s).2.1⟩)
  refine ⟨fun s h => ⟨(hr.1 s h).2.1, (hr.1 s h).2.2.2.1, (hb s).2.2⟩, hr.2.trans ?_⟩
  have hm : m * β^2 / n * rule.rate (2^q) ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < n)]
    change 2 * m * β^2 * rule.rate (2^q) ≤ n * ε at hcost
    linarith only [hcost]
  exact (add_le_add (LatticeEvolution.budget hC hn (half_pos hε)) hm).trans_eq
    (add_halves _)

/-- A closed sufficient choice of the cycle count and support radius
for either real fit. Correlation decay is required on that chosen ideal
trajectory. The count is conservative if support stays local. -/
theorem calibrated (rule : FitRule)
    (hs : ∀ i, Supported (S i) (H i)) (hk : ∀ i, (S i).card ≤ k)
    (hh : ∀ i, (H i).IsHermitian) (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1)
    (hC : 0 < C) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hc : let n := cycles rule N m β ε
      ∀ s < n*m, Clustering p C (trotterSeq H (β/n) ψ s)) :
    let n := cycles rule N m β ε
    let v := radius C n m (ε/2)
    let T := regions p S v
    let τ := β / n
    let Φ := trotterSeq H τ ψ
    let μ := fun s => moments (T s) (marginal (T s) (Φ s))
    let U := schedule T τ (fromMoments T rule (terms T H) τ μ)
    0 < n ∧ 2*β ≤ n ∧
    (∀ s < n*m, U s ∈ Matrix.unitaryGroup (Bits N) ℂ ∧
      ActsOnAtMost (min N (k * (2 * ⌊v⌋₊ + 1)^d)) (U s)) ∧
    ‖Φ (n*m) - qiteSeq U ψ (n*m)‖ ≤ ε := by
  intro n v T τ Φ μ U
  have hn : 0 < n := Nat.succ_le_iff.mp (le_max_left _ _)
  have ht : 2*β ≤ n := (Nat.le_ceil _).trans (by
    exact_mod_cast (show ⌈2*β⌉₊ ≤ n from (le_max_left _ _).trans (le_max_right _ _)))
  have hb : 2 * m * β^2 * rule.rate (2^N) ≤ n * ε := by
    apply (div_le_iff₀ hε).mp
    exact (Nat.le_ceil _).trans (by
      exact_mod_cast (show ⌈2 * m * β^2 * rule.rate (2^N) / ε⌉₊ ≤ n from
        (le_max_right _ _).trans (le_max_right _ _)))
  have hr := accuracy rule hs hk hh hH hψ hC hβ hn ht hε hc (by
    intro _ q
    exact (mul_le_mul_of_nonneg_left (rule.rate_mono
      (Nat.pow_le_pow_right (by decide) (show q ≤ N from min_le_left _ _))) (by positivity)).trans hb)
  exact ⟨hn, ht, fun s h => ⟨(hr.1 s h).1, (hr.1 s h).2.1⟩, hr.2⟩

end PauliFit

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
