/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.PrefixCost
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.Feedback

@[expose] public section

/-!
# Transfer a deterministic feedback guarantee to sampled histories

Each actual history determines a sequence of local reconstruction
maps. Before a new table is measured the earlier maps and visited
states are unchanged. This allows a deterministic theorem quantified
over accurate histories to be used under conditional sampling on all
visited states, without requiring independent steps.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.SampledHistory

open Matrix LocalFilter LatticeSupport LocalSolver SampleBudget AdaptiveReadout PrefixCost

variable {N L q R : ℕ} (T : ℕ → Finset (Fin N)) (A : Table T) (τ : ℝ)
  {ψ : State (Bits N)} {η δ : ℝ}

/-- A fixed history is read as its actual estimates on each region. -/
def read (ω : Records T R) : Reconstruction T := fun s _ => estimate (T s) (ω s)

/-- The gates using the recorded data really produce the visited states. -/
theorem replay (ω : Records T R) (x : State (Bits N)) :
    feedback T A τ x (read T ω) = qiteSeq (gates T A τ (matrices T ω)) x :=
  feedback_eq _ _ _ _ _

/-- Replacing the record of one step leaves its input and every
previous state unchanged. -/
theorem prior (ω : Records T R) (s : ℕ) (z : Record (T s) R)
    (x : State (Bits N)) (t : ℕ) (ht : t ≤ s) :
    feedback T A τ x (read T (Function.update ω s z)) t =
      feedback T A τ x (read T ω) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [feedback,feedback,ih (Nat.le_of_succ_le ht)]
    simp only [read,Function.update_of_ne (Nat.ne_of_lt ht)]

/-- A terminal statistic that is nonnegative everywhere and at least
one on all accurate histories has expectation at least 1 − δ. -/
theorem confidence (hψ : ‖ψ‖ = 1) (hL : 0 < L) (hη : 0 < η) (hδ : 0 < δ)
    (hr : repetitions q η (δ / L) ≤ R) (hq : ∀ i < L, (T i).card ≤ q)
    {f : State (Bits N) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ ω : Records T R,
      let Y := feedback T A τ ψ (read T ω)
      (∀ s < L, traceDist (estimate (T s) (ω s)) (marginal (T s) (Y s)) ≤ η) →
      1 ≤ f (Y L)) :
    1 - δ ≤ after T A τ R f L 0 ψ := by
  let P (t : ℕ) (x : State (Bits N)) := ∃ ω : Records T R,
    let Y := feedback T A τ ψ (read T ω)
    x = Y t ∧ ∀ s < t, traceDist (estimate (T s) (ω s)) (marginal (T s) (Y s)) ≤ η
  have h₀ : P 0 ψ := ⟨fun _ _ _ => false,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have he (x : State (Bits N)) (hx : P L x) : 1 ≤ f x := by
    obtain ⟨ω,rfl,hw⟩ := hx
    exact hg ω hw
  have hs (t : ℕ) (_ : t < L) (x : State (Bits N)) (_ : ‖x‖ = 1) (hx : P t x)
      (z : Record (T t) R)
      (hz : traceDist (estimate (T t) z) (marginal (T t) x) ≤ η) :
      P (t+1) (nextState T A τ t x z) := by
    obtain ⟨ω,rfl,hw⟩ := hx
    refine ⟨Function.update ω t z,?_,?_⟩
    · rw [feedback, prior T A τ ω t z ψ t le_rfl]
      simp only [read,Function.update_self,nextState]
    · intro s h
      rw [prior T A τ ω t z ψ s (Nat.le_of_lt_succ h)]
      rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | h'
      · rw [Function.update_self]
        exact hz
      · rw [Function.update_of_ne h'.ne]
        exact hw s h'
  have h := AdaptiveReadout.confidence T A τ hη (by positivity : 0 < δ/L)
    hr hq P hs hf he L 0 (zero_add _) hψ h₀
  rwa [mul_div_cancel₀ _ (by positivity : (L:ℝ) ≠ 0)] at h

end Qatlib.Papers.QImagTime19.MainResults.Resource.SampledHistory
