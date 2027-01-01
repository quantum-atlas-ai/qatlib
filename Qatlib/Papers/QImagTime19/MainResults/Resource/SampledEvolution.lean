/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.AdaptiveReadout
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.FeedbackBudget

@[expose] public section

/-!
# Accuracy of QITE with finite sampling on the actual input

The conditional sampling process uses the marginal of each state
as it is reached, with fresh preparations for all its sign readings.
Clustering is imposed on the ideal normalized Trotter trajectory
alone. The resulting conservative propagation factor can be exponential
in the number of updates. The guarantee is finite and does not imply
efficient feedback for long trajectories.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.SampledEvolution

open Matrix
open scoped Matrix.Norms.L2Operator
open LocalFilter LocalSolver LatticeSupport CorrelationStep SampleBudget AdaptiveReadout
open LatticeEvolution (index)

variable {N d m : ℕ} [NeZero m] {p : Fin N ↪ (Fin d → ℤ)}
    {S : Fin m → Finset (Fin N)} {H : Fin m → Matrix (Bits N) (Bits N) ℂ}
    {ψ : State (Bits N)} {C τ v η ε δ : ℝ} {L R k q : ℕ}

/-- Indicator of a successful final state. -/
def hit (x : State (Bits N)) (ε : ℝ) (y : State (Bits N)) : ℝ :=
  if ‖x - y‖ ≤ ε then 1 else 0

/-- The geometric weight also obeys its forward recurrence. -/
theorem weight_succ (τ : ℝ) (t : ℕ) :
    feedbackWeight τ (t+1) = (1 + 2 * Real.exp (2*|τ|)) * feedbackWeight τ t + 1 := by
  unfold feedbackWeight
  rw [Finset.sum_range_succ']
  simp only [pow_succ', pow_zero, ← Finset.mul_sum]

/-- End-to-end success for specified local tolerances and a prescribed
number of independent trials per moment. -/
theorem with_tolerances (hs : ∀ i, Supported (S i) (H i)) (hH : ∀ i, ‖H i‖ ≤ 1)
    (hψ : ‖ψ‖ = 1) (ht : |τ| ≤ 1/2) (hv : 0 ≤ v)
    (hc : ∀ t < L, Clustering p C (trotterSeq H τ ψ t))
    (hη : 0 < η) (hδ : 0 < δ) (hr : repetitions q η δ ≤ R)
    (hq : ∀ i < L, (regions p S v i).card ≤ q)
    (he : (2 * Real.sqrt 2 * Real.exp (-v / (2*C)) + 2 * Real.sqrt (Real.exp 1 * η)) *
      feedbackWeight τ L ≤ ε) :
    let T := regions p S v
    1 - L * δ ≤ after T (terms T H) τ R (hit (trotterSeq H τ ψ L) ε) L 0 ψ := by
  intro T
  let B := 2 * Real.sqrt 2 * Real.exp (-v / (2*C)) + 2 * Real.sqrt (Real.exp 1 * η)
  let P (t : ℕ) (x : State (Bits N)) := ‖trotterSeq H τ ψ t - x‖ ≤ B * feedbackWeight τ t
  have hi : P 0 ψ := by simp [P, feedbackWeight, trotterSeq]
  have hf (x : State (Bits N)) : 0 ≤ hit (trotterSeq H τ ψ L) ε x := by
    unfold hit
    split <;> norm_num
  have hg (x : State (Bits N)) (hx : P L x) : 1 ≤ hit (trotterSeq H τ ψ L) ε x := by
    have hx' : ‖trotterSeq H τ ψ L - x‖ ≤ ε := le_trans hx he
    rw [hit, ite_eq_left hx']
  refine AdaptiveReadout.confidence T (terms T H) τ hη hδ hr hq P ?_ hf hg L 0
    (zero_add _) hψ hi
  intro t htl x hx hp ω hω
  have h := feedback_step_of_ideal (trotterSeq_norm_eq_one H τ hψ t) hx (hc t htl)
    (hs (index m t)) (hH _) ht hv hω
  unfold P
  refine h.trans ?_
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hp (by positivity)) B).trans_eq ?_
  rw [weight_succ]
  ring

/-- A choice of radius, matrix tolerance and repetitions from a final
vector tolerance ε and a total failure budget δ. -/
theorem target (hL : 0 < L) (hC : 0 < C) (hε : 0 < ε) (hδ : 0 < δ)
    (hs : ∀ i, Supported (S i) (H i)) (hk : ∀ i, (S i).card ≤ k)
    (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1) (ht : |τ| ≤ 1/2)
    (hc : ∀ t < L, Clustering p C (trotterSeq H τ ψ t)) :
    let W := feedbackWeight τ L
    let v := feedbackRadius C W ε
    let q := min N (k * (2 * ⌊v⌋₊ + 1)^d)
    let R := repetitions q (feedbackTolerance W ε) (δ / L)
    let T := regions p S v
    1 - δ ≤ after T (terms T H) τ R (hit (trotterSeq H τ ψ L) ε) L 0 ψ := by
  intro W v q R T
  have hW := feedbackWeight_pos τ hL
  have hx (t : ℕ) (_ : t < L) : (T t).card ≤ q := by
    apply le_min
    · simpa using Finset.card_le_univ (T t)
    · exact (neighborhood_card _ _ _).trans (Nat.mul_le_mul_right _ (hk _))
  have hb : 0 < δ / (L : ℝ) := by positivity
  have hh := with_tolerances hs hH hψ ht (show 0 ≤ v from le_max_left _ _) hc
    (feedbackTolerance_pos hW hε) hb le_rfl hx (feedback_budget hW hC hε)
  rw [mul_div_cancel₀ _ (by positivity : (L : ℝ) ≠ 0)] at hh
  exact hh

end Qatlib.Papers.QImagTime19.MainResults.Resource.SampledEvolution
