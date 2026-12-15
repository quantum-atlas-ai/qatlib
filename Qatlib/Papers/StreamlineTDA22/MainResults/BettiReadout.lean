/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StreamlineTDA22.MainResults.ClippedBettiEstimate
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Independent readouts for persistent Betti estimation

[StreamlineTDA22], Corollary 3.1 reconstructs the rank from two independently
estimated amplitudes. The accuracy guarantee is a statement about the actual
joint distribution of the two results.
-/

set_option autoImplicit false

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.StreamlineTDA22 (clipAmplitude clipped_betti_error_le)
open scoped BigOperators

namespace Qatlib.Papers.StreamlineTDA22.MainResults

/-- Reconstruct the rank from the two estimates using the available full
label count `D`. Clipping keeps each reconstructed probability physical. -/
noncomputable def bettiReadout (D x y : ℝ) : ℝ :=
  D * clipAmplitude x ^ 2 * clipAmplitude y ^ 2

/-- The two readouts of [StreamlineTDA22], Corollary 3.1 produce an estimate
of accuracy `Δ` with probability at least `1-η`, given marginal accuracy
failures at most `η/2` at the conservative tolerances for a known bound `B`. -/
theorem betti_pair {I J : Type*} [Fintype I] [Fintype J]
    (p : FinDist I) (q : FinDist J) (x : I → ℝ) (y : J → ℝ)
    (D s β B Δ η : ℝ) (hs : 0 < s) (hsD : s ≤ D) (hβs : β ≤ s)
    (hβB : β ≤ B) (hΔ : 0 < Δ) (hΔβ : Δ ≤ β) (hη : η ≤ 1)
    (hp : 1 - η / 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i => |x i - Real.sqrt (s / D)| ≤
        (Δ / (8 * B)) * Real.sqrt (s / D)), p.prob i)
    (hq : 1 - η / 2 ≤
      ∑ j ∈ Finset.univ.filter (fun j => |y j - Real.sqrt (β / s)| ≤
        Δ / (8 * Real.sqrt (s * B))), q.prob j) :
    1 - η ≤
      ∑ z ∈ Finset.univ.filter (fun z : I × J => |bettiReadout D (x z.1) (y z.2) - β| ≤ Δ),
        (p.independentPair q).prob z := by
  classical
  let F := Finset.univ.filter (fun i => |x i - Real.sqrt (s / D)| ≤
    (Δ / (8 * B)) * Real.sqrt (s / D))
  let G := Finset.univ.filter (fun j => |y j - Real.sqrt (β / s)| ≤
    Δ / (8 * Real.sqrt (s * B)))
  let good := Finset.univ.filter (fun z : I × J => |bettiReadout D (x z.1) (y z.2) - β| ≤ Δ)
  have hsub : F ×ˢ G ⊆ good := by
    intro z hz
    rcases Finset.mem_product.mp hz with ⟨hF, hG⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact clipped_betti_error_le D s β B Δ hs hsD hβs hβB hΔ hΔβ (x z.1) (y z.2)
      (Finset.mem_filter.mp hF).2 (Finset.mem_filter.mp hG).2
  have hmul : (∑ z ∈ F ×ˢ G, (p.independentPair q).prob z) =
      (∑ i ∈ F, p.prob i) * ∑ j ∈ G, q.prob j := by
    rw [Finset.sum_product]
    simp only [FinDist.independentPair_prob, ← Finset.mul_sum, Finset.sum_mul]
  calc
    1 - η ≤ (1 - η / 2) * (1 - η / 2) := by nlinarith [sq_nonneg η]
    _ ≤ (∑ i ∈ F, p.prob i) * ∑ j ∈ G, q.prob j :=
      mul_le_mul hp hq (by linarith) (Finset.sum_nonneg fun i _ => p.nonneg i)
    _ = ∑ z ∈ F ×ˢ G, (p.independentPair q).prob z := hmul.symm
    _ ≤ ∑ z ∈ good, (p.independentPair q).prob z :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => (p.independentPair q).nonneg z)

end Qatlib.Papers.StreamlineTDA22.MainResults
