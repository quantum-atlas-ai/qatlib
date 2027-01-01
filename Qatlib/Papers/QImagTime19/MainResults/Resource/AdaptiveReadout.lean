/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.SampleBudget
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.Trajectory

@[expose] public section

/-!
# Conditional sampling on the actual QITE trajectory

A step measures independent preparations of the state obtained from
the already chosen gates. The measured signs determine the next local
matrix and hence its gate. Path probabilities are computed recursively,
so the distribution of the next table can depend on every preceding
outcome. No ideal-state data are supplied to this process.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.AdaptiveReadout

open Matrix
open LocalFilter LatticeSupport LocalSolver SampleBudget

variable {N : ℕ} (T : ℕ → Finset (Fin N)) (A : Table T) (τ : ℝ) {R : ℕ}

/-- Update using only one observed table and the local Hamiltonian. -/
def nextState (t : ℕ) (φ : State (Bits N)) (ω : Record (T t) R) : State (Bits N) :=
  act (update (T t) (A t) τ (estimate (T t) ω)) φ

theorem norm_next (t : ℕ) {φ : State (Bits N)} (hφ : ‖φ‖ = 1) (ω : Record (T t) R) :
    ‖nextState T A τ t φ ω‖ = 1 :=
  (norm_act_unitary (update_local _ _ _ _).2 φ).trans hφ

/-- Conditional expectation of a terminal statistic f, starting at t
with l updates left to run. -/
def after (R : ℕ) (f : State (Bits N) → ℝ) : ℕ → ℕ → State (Bits N) → ℝ
  | 0, _, φ => f φ
  | l+1, t, φ => ∑ ω, weight (T t) φ R ω *
      after R f l (t+1) (nextState T A τ t φ ω)

/-- The finite recursion has total probability one. -/
theorem normalized (R l t : ℕ) (φ : State (Bits N)) :
    after T A τ R (fun _ => 1) l t φ = 1 := by
  induction l generalizing t φ with
  | zero => rfl
  | succ l ih => simp only [after, ih, mul_one, weight_sum]

/-- No negative contribution can occur along a normalized path. -/
theorem nonnegative {f : State (Bits N) → ℝ} (hf : ∀ φ, 0 ≤ f φ)
    (R l t : ℕ) {φ : State (Bits N)} (hφ : ‖φ‖ = 1) :
    0 ≤ after T A τ R f l t φ := by
  induction l generalizing t φ with
  | zero => exact hf _
  | succ l ih =>
    rw [after]
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (weight_nonneg _ _ hφ _)
      (ih (t+1) (norm_next T A τ t hφ ω))

/-- A property preserved whenever that step's reconstructed marginal
is accurate holds with failure probability at most lδ. This statement
uses conditional accuracy, even on histories of very low probability. -/
theorem confidence {L q : ℕ} {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hr : repetitions q η δ ≤ R) (hq : ∀ i < L, (T i).card ≤ q)
    (P : ℕ → State (Bits N) → Prop)
    (hs : ∀ i < L, ∀ x, ‖x‖ = 1 → P i x → ∀ ω : Record (T i) R,
      traceDist (estimate (T i) ω) (marginal (T i) x) ≤ η →
      P (i+1) (nextState T A τ i x ω))
    {f : State (Bits N) → ℝ} (hf : ∀ φ, 0 ≤ f φ) (hg : ∀ φ, P L φ → 1 ≤ f φ)
    (l t : ℕ) (hl : t + l = L) {φ : State (Bits N)} (hφ : ‖φ‖ = 1) (hp : P t φ) :
    1 - l * δ ≤ after T A τ R f l t φ := by
  induction l generalizing t φ with
  | zero =>
    rw [after, Nat.cast_zero, zero_mul, sub_zero]
    exact hg φ (by simpa [← hl] using hp)
  | succ l ih =>
    have ht : t < L := by omega
    let good := 1 - (l : ℝ) * δ
    let w := weight (T t) φ R
    let g (ω : Record (T t) R) := after T A τ R f l (t+1) (nextState T A τ t φ ω)
    have hb : failure (T t) φ R η ≤ δ :=
      SampleBudget.confidence _ _ hφ (hq t ht) hη hδ hr
    have ha (ω : Record (T t) R) :
        w ω * good - (if η < traceDist (estimate (T t) ω) (marginal (T t) φ)
          then w ω else 0) ≤ w ω * g ω := by
      have hw : 0 ≤ w ω := weight_nonneg _ _ hφ _
      split
      next =>
        have h₀ : 0 ≤ g ω := nonnegative T A τ hf _ _ _ (norm_next T A τ t hφ ω)
        exact le_trans (sub_nonpos.mpr (mul_le_of_le_one_right hw
          (sub_le_self 1 (by positivity)))) (mul_nonneg hw h₀)
      next h =>
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left
          (ih (t+1) (by omega) (norm_next T A τ t hφ ω)
            (hs t ht φ hφ hp ω (le_of_not_gt h))) hw
    have hw : ∑ ω, w ω = 1 := weight_sum _ _ _
    have e : good - failure (T t) φ R η ≤ ∑ ω, w ω * g ω := by
      have e' := Finset.sum_le_sum (s := Finset.univ) fun ω _ => ha ω
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul] at e'
      exact e'
    rw [after]
    exact le_trans (by unfold good; push_cast; linarith only [hb]) e

end Qatlib.Papers.QImagTime19.MainResults.Resource.AdaptiveReadout
