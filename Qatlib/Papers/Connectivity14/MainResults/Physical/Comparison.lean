/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Matched
public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedCost
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict search-time separation on equal-size physical graphs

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

/-- The ratio between the N^(3/4) scale and the runtime of the joined
walk becomes arbitrarily large. -/
theorem separation (hc : 0 ≤ c) :
    ∀ᶠ m : ℕ in atTop, c*Joined.time (half m) < nPow34 (Fintype.card (Simplex.Vertex m)) := by
  have hN : Tendsto (fun m : ℕ => (Fintype.card (Simplex.Vertex m):ℝ)) atTop atTop := by
    refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop (R:=ℝ))
    intro m
    rw [Simplex.card]
    exact_mod_cast (show m ≤ m*(m+1) by nlinarith)
  have hs := Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hN)
  refine ((hs.eventually (eventually_gt_atTop (c*(Real.pi/2)))).and
    (eventually_gt_atTop 0)).mono fun m h => ?_
  let N := (Fintype.card (Simplex.Vertex m):ℝ)
  have hp : 0 < N := by
    have hm := h.2
    unfold N
    rw [Simplex.card]
    positivity
  have ht : Real.sqrt (N/2) ≤ Real.sqrt N := Real.sqrt_le_sqrt (by linarith)
  have hl : c*(Real.pi/2) < Real.sqrt (Real.sqrt N) := h.1
  rw [Joined.elapsed,same_size,nPow34]
  change c*(Real.pi/2*Real.sqrt (N/2)) < Real.sqrt N * Real.sqrt (Real.sqrt N)
  rw [← mul_assoc,mul_comm (Real.sqrt N)]
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ c*(Real.pi/2))).trans_lt
    (mul_lt_mul_of_pos_right hl (by positivity))

/-- Success at least one quarter on the actual two-step program, uniformly
over all marks and either first-stage convention. -/
theorem simplex_succeeds :
    ∀ᶠ m : ℕ in atTop, ∀ u : Simplex.Vertex m, ∀ γ, Simplex.chosen m γ →
      1/4 ≤ Simplex.score u (Simplex.program m γ) := by
  have ht := tendsto_natCast_atTop_atTop.const_div_atTop ((7+25*Real.pi)^2)
  refine ((ht.eventually_lt_const (by norm_num : (0:ℝ) < 3/4)).and
    (eventually_ge_atTop 3)).mono fun m h u γ hg => ?_
  have he := (abs_le.mp (Simplex.both h.2 u hg).2).1
  change 1/4 ≤ Simplex.success u γ
  linarith [h.1]

/-- At any fixed number of pieces, achieving success 1/4 on the simplex
eventually takes longer than any fixed multiple of the joined-graph time. -/
theorem fixed_count (k : ℕ) (hc : 0 ≤ c) :
    ∀ᶠ m : ℕ in atTop, ∀ (u : Simplex.Vertex m) (L : List Pulse), L.length ≤ k →
      1/4 ≤ Simplex.score u L → c*Joined.time (half m) < elapsed L := by
  have he := Simplex.few_switches k (by norm_num : (0:ℝ) < 1/2)
  have hl := separation (by positivity : 0 ≤ 96*c)
  refine (he.and hl).mono fun m h u L hk hp => ?_
  linarith [h.1 u L hk (by linarith),h.2]

/-- An arbitrary number of pieces also admits the same comparison at
bounded scaled rate. -/
theorem scaled_rate (hb : 0 < b) (hc : 0 ≤ c) :
    ∀ᶠ m : ℕ in atTop, ∀ (u : Simplex.Vertex m) (L : List Pulse),
      (∀ p ∈ L, |p.1| ≤ b/(m:ℝ)) → 1/4 ≤ Simplex.score u L →
      c*Joined.time (half m) < elapsed L := by
  have he := Simplex.many_switches b (by norm_num : (0:ℝ) < 1/2)
  have hl := separation (by positivity : 0 ≤ 32*b*c)
  refine (he.and hl).mono fun m h u L hk hp => ?_
  apply lt_of_mul_lt_mul_left _ hb.le
  linarith [h.1 u L hk (by linarith),h.2]

/-- Quantitative reversal for the two actual algorithms under all four
measures, with the same number of vertices and the same fixed success
threshold. The factor c can be chosen arbitrarily large. -/
theorem reversal (hc : 0 ≤ c) :
    ∀ᶠ m : ℕ in atTop, ∀ (i j : Fin (half m)), i ≠ j →
      ∀ (u : Simplex.Vertex m) (γ : ℝ), Simplex.chosen m γ →
      Fintype.card (Joined.Vertex (half m)) = Fintype.card (Simplex.Vertex m) ∧
      ordered m j ∧
      1/4 ≤ Joined.success (Joined.adjacencySearch j i) i ∧
      1/4 ≤ Simplex.score u (Simplex.program m γ) ∧
      c*Joined.time (half m) < elapsed (Simplex.program m γ) := by
  have hj := unbounded.eventually Joined.one_shot
  have hb := (eventually_ge_atTop 4).and (hj.and (simplex_succeeds.and (fixed_count 2 hc)))
  refine hb.mono fun m h i j hij u γ hγ => ?_
  have hp := h.2.2.1 u γ hγ
  exact ⟨same_size m,strict h.1 j,(h.2.1 i j hij).1,hp,
    h.2.2.2 u (Simplex.program m γ) (by simp [Simplex.program]) hp⟩

end Comparison

end Qatlib.Papers.Connectivity14.MainResults.Physical
