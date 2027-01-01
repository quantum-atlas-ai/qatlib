/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Existence of physical examples for every prescribed separation factor

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Comparison

/-- Every sufficiently large order realizes a pair, including actual
nonbridge and simplex marks. The time separation applies to all
competitors with the given number of pieces or with capped hopping
rate as well as to the displayed two-stage program. -/
theorem examples (k : ℕ) (hb : 0 < b) (hc : 0 ≤ c) :
    ∀ᶠ m : ℕ in atTop, ∃ (i j : Fin (half m)) (u : Simplex.Vertex m),
      i ≠ j ∧ Fintype.card (Joined.Vertex (half m)) = Fintype.card (Simplex.Vertex m) ∧
      ordered m j ∧
      1/4 ≤ Joined.success (Joined.adjacencySearch j i) i ∧
      1/4 ≤ Simplex.score u (Simplex.program m (gammaC1 m)) ∧
      c*Joined.time (half m) < elapsed (Simplex.program m (gammaC1 m)) ∧
      ∀ L : List Pulse, (L.length ≤ k ∨ ∀ p ∈ L, |p.1| ≤ b/(m:ℝ)) →
        1/4 ≤ Simplex.score u L → c*Joined.time (half m) < elapsed L := by
  have ha := (reversal hc).and ((fixed_count k hc).and (scaled_rate hb hc))
  refine (ha.and (eventually_ge_atTop 4)).mono fun m h => ?_
  have hm := h.2
  have hn := hm.trans (bounds m).1
  let i : Fin (half m) := ⟨0,by omega⟩
  let j : Fin (half m) := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have hp : 0 < Fintype.card (Simplex.Vertex m) := by
    rw [Simplex.card]
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hp
  obtain ⟨he,ho,hj,hs,ht⟩ := h.1.1 i j hij u (gammaC1 m) (Or.inl rfl)
  refine ⟨i,j,u,hij,he,ho,hj,hs,ht,?_⟩
  rintro L (hl|hl) hL
  · exact h.1.2.1 u L hl hL
  · exact h.1.2.2 u L hl hL

end Comparison

end Qatlib.Papers.Connectivity14.MainResults.Physical
