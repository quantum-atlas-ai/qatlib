/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Confinement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform failure of a common rate on the sparse family

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Sparse

variable {m n k : ℕ} {a b c d t x ε δ η σ : ℝ}
variable {G : Sample m} {v y z : EuclideanSpace ℂ (Site m)} {i j : Site m}


/-- A deterministic bound on the fraction of marks which could ever
beat the nonresonant envelope. The center of the degree window need
not be known. -/
theorem Controls.count (h : Controls G v a t)
    (ht : tally (fun i => ¬ TriangleFreeAt G i) < (ε/2)*order m)
    (hd : Dispersed G (ε/2) (window m)) (γ : ℝ) :
    tally (reachable G γ) < ε*order m := by
  let P := fun i => TriangleFreeAt G i ∧ reachable G γ i
  have he := hd P fun _ _ hi hj => h.confined γ hi.1 hj.1 hi.2 hj.2
  rw [show Fintype.card (Site m) = order m from Fintype.card_fin _] at he
  have hu : tally (reachable G γ) ≤
      tally (fun i => ¬ TriangleFreeAt G i) + tally P := by
    refine le_trans (tally_mono ?_) (tally_or _ _)
    intro i hi
    by_cases hs : TriangleFreeAt G i
    · exact Or.inr ⟨hs,hi⟩
    exact Or.inl hs
  linarith

/-- With high probability, simultaneously for every real jumping
rate, only a vanishing fraction of marks can achieve even the
vanishing probability threshold at some time. -/
theorem few_reachable (he : 0 < ε) :
    Likely (fun m G => ∀ γ : ℝ, tally (reachable G γ) < ε*order m) := by
  have hp := half_pos he
  apply (controls.both ((few_triangles hp).both (dispersed hp))).mono
  refine Eventually.of_forall fun _ _ h => ?_
  obtain ⟨⟨v,a,t,hv⟩,ht,hd⟩ := h
  exact hv.count ht hd

/-- Every marked probability is bounded by one at all times. -/
theorem hit_le (hm : 0 < m) (G : Sample m) (i : Site m) (γ r : ℝ) :
    hit G i γ r ≤ 1 := by
  rw [actual hm]
  have hn : 0 < Fintype.card (Site m) := by simpa only [Site,Fintype.card_fin] using order_pos hm
  have hx := norm_inner_le_norm (𝕜 := ℂ) (ket i)
    (walk (probe G i (degree m*γ)) (-r) (initial (Site m)))
  rw [walk_norm (probe_hermitian _ _ _),initial_norm hn,ket_norm,one_mul] at hx
  exact pow_le_one₀ (norm_nonneg _) hx

/-- A single deterministic inequality for any choice of waiting times. -/
theorem total_hit (hm : 0 < m) (G : Sample m) (γ : ℝ) (r : Site m → ℝ) :
    ∑ i, hit G i γ (r i) ≤ tally (reachable G γ) + order m*envelope m := by
  have hu : ∀ i, hit G i γ (r i) ≤ (if reachable G γ i then (1:ℝ) else 0)+envelope m := by
    intro i
    by_cases he : reachable G γ i
    · rw [ite_eq_left he]
      exact (hit_le hm G i γ _).trans (le_add_of_nonneg_right (sq_nonneg _))
    rw [ite_eq_right he,zero_add]
    exact le_of_not_gt fun ht => he ⟨r i,ht⟩
  refine (Finset.sum_le_sum fun i _ => hu i).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show Fintype.card (Site m) = order m from Fintype.card_fin _,tally]

/-- A rate chosen after seeing the graph, even with a separate stopping
time for each mark, cannot achieve positive limiting average success
on this sequence. This includes the two particular rates printed in
the article. -/
theorem common_failure (he : 0 < ε) :
    Likely (fun m G => ∀ (γ : ℝ) (r : Site m → ℝ),
      (∑ i, hit G i γ (r i))/(order m:ℝ) < ε) := by
  apply (few_reachable (half_pos he)).mono
  filter_upwards [eventually_gt_atTop 0,envelope_limit.eventually_le_const (half_pos he)]
    with m hm hu
  intro G hg γ r
  have hn : (0:ℝ) < order m := by exact_mod_cast order_pos hm
  rw [div_lt_iff₀ hn]
  linarith [total_hit hm G γ r,hg γ,mul_le_mul_of_nonneg_left hu hn.le]

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
