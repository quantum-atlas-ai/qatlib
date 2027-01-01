/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Threshold.Exact

@[expose] public section

/-!
# Variable-runtime counters with convergent finite observations
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Threshold

open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Foundations.PureStateMath
open Filter Topology

/-- The lower bound passes to convergent finite observations. The workspace and readout
may grow with the cutoff. Only correct-output probabilities and the expected cost on the
lower layer need converge, so the assumptions do not include any uniform depth bound. -/
theorem exact_limit {N t : ℕ} (ht : t < N) (hle : 2 * t ≤ N)
    {W : ℕ → Type} [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
    (P : ∀ k, ObservedCircuit ((Fin N × Bool) × W k))
    (ψ : ∀ k, QState ((Fin N × Bool) × W k))
    (hP : ∀ k, observedWellFormed (P k)) (hψ : ∀ k, Normalized (ψ k))
    (f : ℕ → Readout ℕ) (cost : (Fin N → Bool) → ℝ)
    (hs : ∀ x, countOnes x = t ∨ countOnes x = t + 1 → ∃ a : ℝ, 3 / 4 ≤ a ∧
      Tendsto (fun k => outputMass (workspaceBitOracle x) (P k) (ψ k) (f k) (countOnes x))
        atTop (𝓝 a))
    (hc : ∀ x, countOnes x = t →
      Tendsto (fun k => expectedObservedQueries (workspaceBitOracle x) (P k) (ψ k))
        atTop (𝓝 (cost x))) :
    ∃ x, countOnes x = t ∧ Real.sqrt ((N : ℝ) * (t + 1 : ℕ)) ≤ 4800 * cost x := by
  by_contra! hlow
  have he : ∀ᶠ k in atTop, ∀ x, countOnes x = t ∨ countOnes x = t + 1 →
      2 / 3 ≤ outputMass (workspaceBitOracle x) (P k) (ψ k) (f k) (countOnes x) := by
    apply eventually_all.mpr
    intro x
    by_cases hx : countOnes x = t ∨ countOnes x = t + 1
    · obtain ⟨a, ha, hl⟩ := hs x hx
      exact (hl.eventually (lt_mem_nhds (by linarith : (2 / 3 : ℝ) < a))).mono
        (fun _ hk _ => le_of_lt hk)
    exact Eventually.of_forall (fun _ h => False.elim (hx h))
  have hec : ∀ᶠ k in atTop, ∀ x, countOnes x = t →
      4800 * expectedObservedQueries (workspaceBitOracle x) (P k) (ψ k) <
        Real.sqrt ((N : ℝ) * (t + 1 : ℕ)) := by
    apply eventually_all.mpr
    intro x
    by_cases hx : countOnes x = t
    · have hl := (hc x hx).const_mul 4800
      exact (hl.eventually (gt_mem_nhds (hlow x hx))).mono (fun _ hk _ => hk)
    exact Eventually.of_forall (fun _ h => False.elim (hx h))
  obtain ⟨k, hk, hkc⟩ := (he.and hec).exists
  obtain ⟨x, hx, h⟩ := exact_expected ht hle (P k) (ψ k) (hP k) (hψ k) (f k) hk
  exact (not_lt.mpr h) (hkc x hx)

end Qatlib.Papers.QCounting98.MainResults.Threshold
