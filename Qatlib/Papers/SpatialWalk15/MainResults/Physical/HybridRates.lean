/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.MixingTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The hybrid-state test at both proposed rates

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
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

variable {G : SimpleGraph V} [DecidableRel G.Adj]

variable {l i j : V} {D : Finset V}

/-- Returning to reciprocal principal normalization preserves the
principal value, overlaps and a uniform approach to the initial ray. -/
theorem Aligned.reciprocal (h : Aligned H s v a t b) (hb : b ≤ 1/40) :
    Aligned (byTop H a) s v 1 t (2*b) := by
  have hg := h.gap hb
  have hp := h.levels.1
  have ha : 0 < a := by linarith [h.levels.2.1]
  have hu : Principal (byTop H a) v 1 := by
    refine ⟨hg.hermitian,hg.unit,by rw [hg.top,Complex.ofReal_one,one_smul],?_⟩
    intro c x hx he
    have ht := hg.contract x
    rw [he,scale_norm,hx,mul_one] at ht
    exact (le_abs_self c).trans ht
  refine ⟨⟨hg.hermitian,h.1.2.1,by positivity,?_⟩,hu,h.2.2.1,
    by rw [sub_self,abs_zero]; positivity,by linarith [h.2.2.2.2.1],h.levels.2.2.2.2,
    by linarith⟩
  intro x
  have he : (a:ℂ) • op (byTop H a) x = op H x := by
    rw [byTop,map_smul,_root_.smul_apply,smul_smul,Complex.ofReal_inv,
      mul_inv_cancel₀ (by exact_mod_cast ha.ne'),one_smul]
  have hv : ‖op (byTop H a) x - op H x‖ ≤ b*‖x‖ := by
    rw [norm_sub_rev,← he]
    have hr : (a:ℂ) • op (byTop H a) x - op (byTop H a) x =
        ((a-1:ℝ):ℂ) • op (byTop H a) x := by
      rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
    rw [hr,scale_norm]
    exact mul_le_mul h.2.2.2.1 (hg.contract x) (norm_nonneg _) hp
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hv (h.1.2.2.2 x)).trans_eq (by ring))

omit [Fintype V] in
/-- At a positive reciprocal scale the actual graph Hamiltonian
has one negative marked projector. -/
theorem marked_graph (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (d : ℝ) :
    graphWalk G i (1/d) = -(scaledGraph G d + target (ket i)) := by
  rw [graphWalk,one_div,neg_smul,target_ket,scaledGraph,neg_add,sub_eq_add_neg]

omit [Fintype V] [DecidableEq V] in
/-- Double scaling of the adjacency combines the two denominators. -/
theorem byTop_scaled (G : SimpleGraph V) [DecidableRel G.Adj] (a d : ℝ) :
    byTop (scaledGraph G d) a = scaledGraph G (a*d) := by
  rw [byTop,scaledGraph,scaledGraph,smul_smul,← Complex.ofReal_mul,mul_inv]

/-- The same test applied directly on graph vertices. -/
theorem Aligned.test_graph (h : Aligned (scaledGraph G d) (initial V) v a t b)
    (hv : ⟪v,ket i⟫_ℂ ≠ 0) (hb : b ≤ 1/16) (he : ρ (Fintype.card V) ≤ 1/16)
    (hm : Hybrid (graphWalk G i (1/d)) (ket i) (unmarked i)) :
    ∃ r : ℝ, 1/4 ≤ hit G i (1/d) r := by
  rw [marked_graph] at hm
  have hu : ‖⟪initial V,ket i⟫_ℂ‖ ≤ 1/16 := by
    rw [initial_overlap,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (rho_pos (Fintype.card_pos_iff.mpr ⟨i⟩))]
    exact he
  have hs : ‖initial V - unmarked i‖ ≤ 1/8 := by
    rw [norm_sub_rev]
    exact (unmarked_close i (by linarith)).trans (by linarith)
  obtain ⟨r,hr⟩ := h.hybrid hv hb (ket_norm i) hu (unmarked_off i) hs hm
  exact ⟨r,by rw [hit,marked_graph,← read_ket]; exact hr⟩

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
