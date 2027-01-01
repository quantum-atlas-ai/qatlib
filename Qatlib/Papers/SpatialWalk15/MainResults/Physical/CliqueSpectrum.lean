/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CompleteModel
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BulkCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Principal and residual energies of the complete graph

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

/-- The rank-one projector shifted down by d has principal value 1−d. -/
theorem unit_principal (hs : ‖s‖ = 1) (d : ℝ) :
    Principal (shifted (target s) d) s (1-d) := by
  refine ⟨shifted_hermitian (target_hermitian _) _,hs,?_,?_⟩
  · rw [shifted_eval,apply_target,unit_inner hs,one_smul,Complex.ofReal_sub,
      Complex.ofReal_one,sub_smul,one_smul]
  intro b x hx he
  rw [shifted_eval,apply_target,sub_eq_iff_eq_add,← add_smul,← Complex.ofReal_add] at he
  have hu := congrArg norm he
  rw [norm_smul,hs,mul_one,scale_norm,hx,mul_one] at hu
  have ht := norm_inner_le_norm (𝕜 := ℂ) s x
  rw [hs,hx,one_mul] at ht
  linarith [le_abs_self (b+d)]

/-- Actual scaled top value with uniform principal vector. -/
theorem clique_top (V : Type) [Fintype V] [DecidableEq V] (hn : 0 < Fintype.card V) :
    Principal (scaledGraph (⊤ : SimpleGraph V) (Fintype.card V)) (initial V)
      (1-ρ (Fintype.card V)^2) := by
  rw [complete_scaled V hn]
  exact unit_principal (initial_norm hn) _

/-- Actual unscaled maximum eigenvalue. -/
theorem clique_max (V : Type) [Fintype V] [DecidableEq V] (hn : 0 < Fintype.card V) :
    Principal ((⊤ : SimpleGraph V).adjMatrix ℂ) (initial V) ((Fintype.card V:ℝ)-1) := by
  have he := principal_adjacency (⊤ : SimpleGraph V) (by positivity) (clique_top V hn)
  rwa [sub_mul,one_mul,mul_comm (ρ _ ^ 2),rho_square hn] at he

/-- On every direction perpendicular to the top, the raw eigenvalue is −1. -/
theorem clique_off (he : ⟪initial V,x⟫_ℂ = 0) :
    op ((⊤ : SimpleGraph V).adjMatrix ℂ) x = ((-1:ℝ):ℂ) • x := by
  rw [complete_raw,map_sub,_root_.sub_apply,map_smul,_root_.smul_apply,apply_target,
    he,zero_smul,smul_zero,map_one,zero_sub,Complex.ofReal_neg,Complex.ofReal_one,
    neg_one_smul]
  rfl

/-- A nonzero contrast supplies a witness whenever there are two
different sites. Thus the second value is realized. -/
theorem clique_second (hi : i ≠ j) :
    ∃ x : EuclideanSpace ℂ V, x ≠ 0 ∧ ⟪initial V,x⟫_ℂ = 0 ∧
      op ((⊤ : SimpleGraph V).adjMatrix ℂ) x = ((-1:ℝ):ℂ) • x := by
  have he : ⟪initial V,ket i-ket j⟫_ℂ = 0 := by
    rw [inner_sub_right,initial_overlap,initial_overlap,sub_self]
  refine ⟨_,?_,he,clique_off he⟩
  intro hz
  have hu := congrArg (fun x : EuclideanSpace ℂ V => x i) hz
  simp [ket_at,hi] at hu

/-- The primed adjacency retains zero on the removed direction, which
exceeds the second eigenvalue of the original complete graph. -/
theorem clique_removed (V : Type) [Fintype V] [DecidableEq V] (hn : 0 < Fintype.card V) :
    let R := cutTop ((⊤ : SimpleGraph V).adjMatrix ℂ) (initial V) ((Fintype.card V:ℝ)-1)
    Principal R (initial V) 0 := by
  have he : cutTop ((⊤ : SimpleGraph V).adjMatrix ℂ) (initial V) ((Fintype.card V:ℝ)-1) =
      shifted (target (initial V)) 1 := by
    rw [cutTop,complete_raw,Complex.ofReal_sub,Complex.ofReal_natCast,
      Complex.ofReal_one,sub_smul,one_smul,shifted,Complex.ofReal_one,one_smul]
    abel
  dsimp only
  rw [he]
  simpa using unit_principal (initial_norm hn) 1

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
