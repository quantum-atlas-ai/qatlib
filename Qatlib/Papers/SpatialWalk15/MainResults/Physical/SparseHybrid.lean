/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.HybridRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Failure of the two printed eigenstates on the sparse family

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


open ProbabilityTheory

/-- The principal overlap is nonzero at every vertex, and the uniform
coordinate is small, on the same events as the sparse transfer bounds. -/
theorem Controls.overlap (h : Controls G v a t) (i : Site m) :
    ⟪v,ket i⟫_ℂ ≠ 0 ∧ ρ (Fintype.card (Site m)) ≤ 1/16 := by
  have hu := h.2.2.2.1.entry i
  have hr := radius_small h.1 h.2.1 h.2.2.1
  have hp := small_pos h.1
  rw [show Fintype.card (Site m) = order m from Fintype.card_fin _,rho_order] at hu ⊢
  constructor
  · have ht : 0 < small m^64 := by positivity
    apply norm_pos_iff.mp
    linarith [(abs_le.mp hu).1,mul_le_mul_of_nonneg_right hr ht.le]
  exact (pow_le_pow_left₀ hp.le h.2.1 64).trans (by norm_num)

/-- A hypothetical pair of printed eigenvectors forces a constant
transition probability for the rate 1/(np). -/
theorem Controls.hybrid_np (h : Controls G v a t)
    (hx : Hybrid (graphWalk G i (1/scale (order m) (density m))) (ket i) (unmarked i)) :
    ∃ r : ℝ, 1/4 ≤ hit G i (1/scale (order m) (density m)) r := by
  have hu := h.aligned
  rw [bulk_eq G h.1] at hu
  rw [scale_eq h.1] at hx ⊢
  exact hu.test_graph (h.overlap i).1 ((radius_small h.1 h.2.1 h.2.2.1).trans
    (by norm_num)) (h.overlap i).2 hx

/-- The companion statement for the reciprocal top rate. -/
theorem Controls.hybrid_top (h : Controls G v a t)
    (hx : Hybrid (graphWalk G i (1/(a*degree m))) (ket i) (unmarked i)) :
    ∃ r : ℝ, 1/4 ≤ hit G i (1/(a*degree m)) r := by
  have hr := radius_small h.1 h.2.1 h.2.2.1
  have hu := h.aligned.reciprocal hr
  rw [bulk_eq G h.1,byTop_scaled] at hu
  exact hu.test_graph (h.overlap i).1 (by linarith) (h.overlap i).2 hx

/-- At each prescribed target the probability of *any* orthonormal
pair resembling the two printed eigenstates vanishes. This applies to
the true search operator, including any degeneracies. -/
theorem equation_three_np (hd : 0 < δ) :
    ∀ᶠ m in atTop, ∀ i : Site m,
      chance (density m) {G : Sample m |
        Hybrid (graphWalk G i (1/scale (order m) (density m))) (ket i) (unmarked i)} ≤ δ := by
  have hu := controls
  unfold Likely at hu
  filter_upwards [hu.eventually_le_const (half_pos hd),reciprocal_np_failure
    (by norm_num : (0:ℝ)<1/4) (half_pos hd)] with m hm hv
  intro i
  let E : Set (Sample m) := {G | ¬ ∃ v a t, Controls G v a t}
  let F : Set (Sample m) := {G | ∃ r : ℝ, 1/4 ≤ hit G i (1/scale (order m) (density m)) r}
  have he : chance (density m) (E ∪ F) ≤ δ := by
    apply le_trans (measureReal_union_le E F (μ := binomialRandom (Site m) (density m)))
    exact (add_le_add hm (hv.2 i)).trans_eq (by ring)
  refine le_trans (measureReal_mono (μ := binomialRandom (Site m) (density m))
    ?_ (measure_ne_top _ _)) he
  intro G hG
  by_cases hx : ∃ v a t, Controls G v a t
  · obtain ⟨v,a,t,h⟩ := hx
    exact Or.inr (h.hybrid_np hG)
  exact Or.inl hx

/-- At the top-normalized rate the obstruction is simultaneous for
all target vertices. -/
theorem equation_three_top :
    Likely (fun _ G => ∃ v l, Principal (G.adjMatrix ℂ) v l ∧ 0 < l ∧
      ∀ i, ¬ Hybrid (graphWalk G i (1/l)) (ket i) (unmarked i)) := by
  apply (controls.both (reciprocal_top_failure (by norm_num : (0:ℝ)<1/4))).mono
  refine Eventually.of_forall fun m G hg => ?_
  obtain ⟨⟨v,a,t,hv⟩,y,l,hy,hl,hg⟩ := hg
  refine ⟨y,l,hy,hl,?_⟩
  rw [hy.unique hv.unscaled] at hg ⊢
  intro i hi
  obtain ⟨r,hr⟩ := hv.hybrid_top hi
  exact (hg i r).not_ge hr

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
