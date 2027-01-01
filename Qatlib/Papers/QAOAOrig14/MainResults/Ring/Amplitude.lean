/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Overlap

@[expose] public section

/-!
# Overlap with any superposition of optimal ring strings

The mass estimate also bounds the inner product with every
unit vector in the optimal subspace. This covers individual
basis labels and normalized superpositions of optimal labels.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open Matrix Graph Optimization
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] [Fintype G.edgeSet]

/-- Squared overlap with any normalized vector supported on optimal
strings has the same exponential bound as their total probability. -/
theorem solution_overlap (hd : G.IsRegularOfDegree 2) (hc : G.Connected)
    (hn : 4 ≤ Fintype.card V) (β γ : Fin 1 → ℝ)
    (hm : (instanceOf G).mean β γ = Fintype.card V * (3/4:ℝ))
    (ψ : (V → Bool) → ℂ) (hu : ∑ x, ‖ψ x‖^2 = 1)
    (hs : ∀ x, cut G.edgeFinset x ≠ best (instanceOf G) → ψ x = 0) :
    ‖star ψ ⬝ᵥ state β γ (cut G.edgeFinset)‖^2 ≤
      2 * (7/8:ℝ)^(Fintype.card V / 4) := by
  let A := Finset.univ.filter fun x => cut G.edgeFinset x = best (instanceOf G)
  let φ := state β γ (cut G.edgeFinset)
  have hz (x) (h : x ∉ A) : ψ x = 0 := hs x (by simpa [A] using h)
  have ha : ∑ x ∈ A, ‖ψ x‖^2 = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ A) (fun x _ hx => by simp [hz x hx]),hu]
  have he : ‖star ψ ⬝ᵥ φ‖ ≤ ∑ x ∈ A, ‖ψ x‖ * ‖φ x‖ := by
    rw [dotProduct,← Finset.sum_subset (Finset.subset_univ A)
      (fun x _ hx => by simp [hz x hx])]
    simpa only [norm_mul,Pi.star_apply,norm_star] using norm_sum_le A (fun x => star (ψ x) * φ x)
  apply (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
  refine (Finset.sum_mul_sq_le_sq_mul_sq A (fun x => ‖ψ x‖) (fun x => ‖φ x‖)).trans ?_
  rw [ha,one_mul]
  exact optimal_overlap hd hc hn β γ hm

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
