/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.FeedbackPropagation
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.MomentFit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actual feedback for bounded real QITE fits

The normal systems now use the state reached by the preceding pulses.
Both an arbitrary bounded normal solution and the explicit local
selection are supported. The two feedback estimates differ in which
states are required to satisfy the correlation hypothesis.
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
open Qatlib.Foundations.PureStateMath (HamiltonianEvolution hamiltonianEvolution_unitary)

/-- The recursive Pauli fit. Each step accesses exact local moments of
the state actually produced by its predecessors. -/
def feedbackRun (T : ℕ → Finset (Fin N)) (rule : FitRule) (A : Table T)
    (τ : ℝ) (ψ : State (Bits N)) : ℕ → State (Bits N)
  | 0 => ψ
  | s+1 =>
    let y := feedbackRun T rule A τ ψ s
    let t := moments (T s) (marginal (T s) y)
    let a := solution (T s) rule (A s) τ (reconstruct (T s) t)
    act (lift (splitSites (T s))
      (HamiltonianEvolution (FitDirection.generator (test (T s)) a) τ)) y

/-- Closed-loop selection agrees at every time with the library
execution of the realized table of pulse coefficients. -/
theorem feedback_schedule (T : ℕ → Finset (Fin N)) (rule : FitRule) (A : Table T)
    (τ : ℝ) (ψ : State (Bits N)) :
    let Y := feedbackRun T rule A τ ψ
    let μ := fun s => moments (T s) (marginal (T s) (Y s))
    Y = qiteSeq (schedule T τ (fromMoments T rule A τ μ)) ψ := by
  intro Y μ
  funext s
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [qiteSeq, ← ih]
    rfl

/-- Any real coefficient table produces a unit vector at every step. -/
theorem schedule_norm (T : ℕ → Finset (Fin N)) (τ : ℝ) (b : ∀ s, Label (T s) → ℝ)
    {ψ : State (Bits N)} (hψ : ‖ψ‖ = 1) (s : ℕ) :
    ‖qiteSeq (schedule T τ b) ψ s‖ = 1 := by
  induction s with
  | zero => exact hψ
  | succ s ih =>
    rw [qiteSeq]
    have h := hamiltonianEvolution_unitary
      (FitDirection.generator_hermitian (hermitian (T s)) (b s)) τ
    exact (norm_act_unitary (lift_unitary _ h) _).trans ih

variable [NeZero m] {p : Fin N ↪ (Fin d → ℤ)} {S : Fin m → Finset (Fin N)}
    {H : Fin m → Matrix (Bits N) (Bits N) ℂ} {ψ : State (Bits N)} {C β v : ℝ}

/-- Any bounded real fit on the actual inputs. The first bound needs
only ideal clustering. The second uses clustering along the measured
trajectory. Both depend on the total time of all `m` terms. -/
theorem feedback_trajectory (rule : FitRule)
    (hs : ∀ i, Supported (S i) (H i)) (hk : ∀ i, (S i).card ≤ k)
    (hh : ∀ i, (H i).IsHermitian) (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1)
    (hβ : 0 ≤ β) (hn : 0 < n) (ht : 2*β ≤ n) (hv : 0 ≤ v)
    (b : ∀ s, Label (regions p S v s) → ℝ)
    (hb : ∀ s < n*m,
      let T := regions p S v s
      let G := localTerm T (H (index m s))
      let y := qiteSeq (schedule (regions p S v) (β/n) b) ψ s
      system (family T) y *ᵥ b s = rhs (family T) y (target T rule G (β/n) y) ∧
      ‖FitDirection.generator (test T) (b s)‖ ≤ Real.sqrt ((2:ℝ)^T.card) * Real.exp 1) :
    let Φ := trotterSeq H (β/n) ψ
    let Y := qiteSeq (schedule (regions p S v) (β/n) b) ψ
    let δ := 2 * Real.sqrt 2 * Real.exp (-v / (2*C))
    let q := min N (k * (2 * ⌊v⌋₊ + 1)^d)
    let R := m * β^2 / n * rule.rate (2^q)
    ((∀ s < n*m, Clustering p C (Φ s)) →
      ‖Φ (n*m) - Y (n*m)‖ ≤
        (8 * (n*m:ℕ) * δ + R) * Real.exp (feedbackExponent (2^q) * β * m)) ∧
    ((∀ s < n*m, Clustering p C (Y s)) →
      ‖Φ (n*m) - Y (n*m)‖ ≤ ((n*m:ℕ) * δ + R) * Real.exp (2 * β * m)) := by
  intro Φ Y δ q R
  let T := regions p S v
  let κ := rule.rate (2^q) * (β/n)^2
  have hκ : 0 ≤ κ := by
    dsimp only [κ, FitRule.rate]
    cases rule <;> simp only [FitRule.penalty] <;> positivity
  have hy (s : ℕ) : ‖Y s‖ = 1 := schedule_norm T (β/n) b hψ s
  have h := propagate_feedback (p := p) (C := C) hs hk hH hψ hβ hn ht hv hκ Y rfl hy (by
    intro s hsl
    let i := index m s
    have h := step (T s) rule (hy s) (term_hermitian _ (hh i)) (term_bound _ (hH i))
      hβ hn ht (hb s hsl).1 (hb s hsl).2
    dsimp only at h
    have hr : lift (splitSites (T s)) (localTerm (T s) (H i)) = H i :=
      recover (hs i) (subset_neighborhood p (S i) hv)
    rw [hr] at h
    have hq : (T s).card ≤ q := regions_size p v hk s
    have hm : rule.rate (2^(T s).card) ≤ rule.rate (2^q) :=
      rule.rate_mono (Nat.pow_le_pow_right (by decide) hq)
    exact h.2.2.2.trans (add_le_add_right (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) _))
  have hR : ((n*m:ℕ):ℝ) * κ = R := by
    dsimp only [κ, R]
    push_cast
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have he (d₀ : ℝ) : ((n*m:ℕ):ℝ) * (d₀ + κ) = ((n*m:ℕ):ℝ) * d₀ + R := by
    rw [mul_add, hR]
  constructor
  · intro hc
    refine (h.1 hc).trans_eq ?_
    rw [he, mul_left_comm ((n*m:ℕ):ℝ) 8, ← mul_assoc]
  · intro hc
    refine (h.2 hc).trans_eq ?_
    rw [he]

end PauliFit

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
