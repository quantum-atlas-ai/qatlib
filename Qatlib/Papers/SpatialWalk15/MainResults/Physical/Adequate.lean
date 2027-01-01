/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.NetworkScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite graph conditions sufficient for both protocols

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

/-- Simultaneous conditions on the unweighted graph after the common scaling.
The same conditions apply to all choices of distinguished sites. -/
def Adequate (G : SimpleGraph V) [DecidableRel G.Adj] (d b : ℝ) :=
  0 < d ∧ ρ (Fintype.card V) ≤ b ∧ NearProjector (scaledGraph G d) (initial V) b ∧
    ‖⟪initial V,op (scaledGraph G d) (initial V)⟫_ℂ-1‖ ≤ b^2 ∧
    ∀ i, |valence G i-d| ≤ b*d ∧ d/2 ≤ valence G i ∧ valence G i ≤ 2*d ∧
      ‖op (scaledGraph G d) (ket i)‖ ≤ b

/-- Component of the scaled adjacency applied to the initial state. -/
theorem uniform_action (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ) (i : V) :
    op (scaledGraph G d) (initial V) i =
      ((valence G i/d*ρ (Fintype.card V):ℝ):ℂ) := by
  rw [scaledGraph,map_smul,_root_.smul_apply,PiLp.smul_apply,smul_eq_mul,
    at_vertex,adjMatrix_mulVec_apply]
  simp_rw [initial_at]
  rw [Finset.sum_const,G.card_neighborFinset_eq_degree,nsmul_eq_mul,valence_eq,
    div_eq_inv_mul,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]

/-- The squared degree scale bounds one column by the width. -/
theorem column_width (hk : 0 < depth n) (hd : 0 < scale n p) :
    2/scale n p ≤ spread n p ^ 2 := by
  have he : (1:ℝ) ≤ depth n := by exact_mod_cast hk
  rw [spread,div_pow,width_sq _ hd.le]
  field_simp
  linarith

/-- All marked columns follow from the same first-moment event,
including the bound needed for changing Charlie's couplings. -/
theorem Tested.vertices (h : Tested p G) (hn : 0 < Fintype.card V)
    (hk : 0 < depth (Fintype.card V)) (hd : 0 < scale (Fintype.card V) p)
    (hu : sizeError (Fintype.card V) p ≤ 1/2) (i : V) :
    let d := scale (Fintype.card V) p
    let b := sizeError (Fintype.card V) p
    |valence G i-d| ≤ b*d ∧ d/2 ≤ valence G i ∧ valence G i ≤ 2*d ∧
      ‖op (scaledGraph G d) (ket i)‖ ≤ b := by
  have he := (h.1.degree_bound hk hd i).trans
    (mul_le_mul_of_nonneg_right (radius_le hn p) hd.le)
  have hw := abs_le.mp (he.trans (mul_le_mul_of_nonneg_right hu hd.le))
  have ht : valence G i ≤ 2*scale (Fintype.card V) p := by linarith
  refine ⟨he,by linarith,ht,?_⟩
  refine le_trans ?_ (show spread (Fintype.card V) p ≤ sizeError (Fintype.card V) p from
    le_add_of_nonneg_right (rho_pos hn).le)
  apply (sq_le_sq₀ (norm_nonneg _) (spread_nonneg _ _)).mp
  rw [outgoing]
  refine le_trans ?_ (column_width hk hd)
  rw [sq,← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hd).mpr ht) hd.le

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
