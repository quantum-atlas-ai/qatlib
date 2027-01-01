/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.SampledHistory
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.ContinuousBudget

@[expose] public section

/-!
# Finite sign samples for the continuous imaginary-time target

Use measured estimates of the marginal of the state actually reached
at each step. The selector maximizes the overlap for that estimate.
Conditional accuracy and the physical-time stability bound give a
success probability for the normalized exponential of the sum. The
number of preparations includes the measurement copies and one output.
The constants can be large in the register size and total time.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.SampledContinuous

open Matrix LocalFilter LatticeSupport LocalSolver SampleBudget AdaptiveReadout
open NormalizedProduct CorrelationStep SampledEvolution
open scoped Matrix.Norms.L2Operator

variable {N d m n k : ℕ} [NeZero m] {S : Fin m → Finset (Fin N)}
    {H : Fin m → Matrix (Bits N) (Bits N) ℂ} {ψ : State (Bits N)} {C β ε δ : ℝ}

/-- First target the normalized product at a prescribed cycle count.
There are no assumptions on the accuracy of the individual sampled tables. -/
theorem product (p : Fin N ↪ (Fin d → ℤ))
    (hs : ∀ i, Supported (S i) (H i)) (hk : ∀ i, (S i).card ≤ k)
    (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1) (hC : 0 < C)
    (hβ : 0 ≤ β) (hn : 0 < n) (ht : 2*β ≤ n) (hε : 0 < ε) (hδ : 0 < δ)
    (hc : ∀ s < n*m, Clustering p C (trotterSeq H (β/n) ψ s)) :
    let W := transportWeight N n m β
    let v := feedbackRadius C W ε
    let T := regions p S v
    let q := min N (k * (2 * ⌊v⌋₊ + 1)^d)
    let R := repetitions q (feedbackTolerance W ε) (δ / (n*m:ℕ))
    let x := trotterSeq H (β/n) ψ (n*m)
    1 - δ ≤ after T (terms T H) (β/n) R (hit x ε) (n*m) 0 ψ := by
  intro W v T q R x
  have hη := feedbackTolerance_pos (transportWeight_pos N β (m := m) hn) hε
  have hq (s : ℕ) (_ : s < n*m) : (T s).card ≤ q := regions_size p v hk s
  refine SampledHistory.confidence T (terms T H) (β/n) hψ (Nat.mul_pos hn (Nat.pos_of_neZero m))
    hη hδ le_rfl hq ?_ ?_
  · intro z
    unfold hit
    split <;> norm_num
  · intro ω Y h
    have he : ‖x - Y (n*m)‖ ≤ ε :=
      transported_target hs hH hψ hC hβ hn ht hε hc (SampledHistory.read T ω) h
    rw [hit,ite_eq_left he]

/-- A complete finite choice of the cycle count, sites, repetitions
and total failure budget. The clustering hypothesis is on the ideal
product trajectory alone. The target is the normalized continuous state. -/
theorem continuous (p : Fin N ↪ (Fin d → ℤ))
    (hs : ∀ i, Supported (S i) (H i)) (hk : ∀ i, (S i).card ≤ k)
    (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1)
    (hC : 0 < C) (hβ : 0 ≤ β) (hε : 0 < ε) (hδ : 0 < δ) :
    let n := productCycles H β (ε/2)
    let W := transportWeight N n m β
    let v := feedbackRadius C W (ε/2)
    let T := regions p S v
    let q := min N (k * (2 * ⌊v⌋₊ + 1)^d)
    let R := repetitions q (feedbackTolerance W (ε/2)) (δ / (n*m:ℕ))
    let x := imaginaryStep (∑ i, H i) β ψ
    (∀ s < n*m, Clustering p C (trotterSeq H (β/n) ψ s)) →
      1 - δ ≤ after T (terms T H) (β/n) R (hit x ε) (n*m) 0 ψ ∧
      PrefixCost.samples T R (n*m) + 1 ≤ (n*m) * (4^q * R) + 1 := by
  intro n W v T q R x hc
  have hn : 0 < n := (product_budget H hψ hβ (half_pos hε) le_rfl).1
  have hη := feedbackTolerance_pos (transportWeight_pos N β (m := m) hn) (half_pos hε)
  have hq (s : ℕ) (_ : s < n*m) : (T s).card ≤ q := regions_size p v hk s
  refine ⟨?_, PrefixCost.preparations T hq R⟩
  refine SampledHistory.confidence T (terms T H) (β/n) hψ (Nat.mul_pos hn (Nat.pos_of_neZero m))
    hη hδ le_rfl hq ?_ ?_
  · intro z
    unfold hit
    split <;> norm_num
  · intro ω Y h
    have he : ‖x - Y (n*m)‖ ≤ ε :=
      noisy_continuous p hs hH hψ hC hβ hε hc (SampledHistory.read T ω) h
    rw [hit,ite_eq_left he]

end Qatlib.Papers.QImagTime19.MainResults.Resource.SampledContinuous
