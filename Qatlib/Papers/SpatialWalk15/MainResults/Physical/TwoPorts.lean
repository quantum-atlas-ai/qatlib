/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.NetworkEvent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Instantiating the two ports at nonadjacent vertices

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

variable {i j : V}

/-- Two distinct computational basis sites are orthogonal. -/
theorem ket_off (h : i ≠ j) : ⟪ket i,ket j⟫_ℂ = 0 := by
  rw [read_ket,ket_at,ite_eq_right h]

/-- Pointwise expression of the two-site potential. -/
theorem ends_action (i j : V) (x : EuclideanSpace ℂ V) :
    op (ends i j) x = x i • ket i + x j • ket j := by
  rw [ends,map_add,_root_.add_apply,mark_value,mark_value]

/-- Reading one normalized ket with the corresponding potential. -/
theorem ends_site (h : i ≠ j) : op (ends i j) (ket i) = ket i := by
  rw [ends_action,ket_at,ket_at,ite_eq_left rfl,ite_eq_right h.symm,one_smul,zero_smul,add_zero]

/-- Nonadjacency suppresses the direct coupling between the two ports. -/
theorem ends_return {G : SimpleGraph V} (hs : Supported G H)
    (he : ¬ G.Adj i j) : op (ends i j) (op H (ket i)) = 0 := by
  rw [ends_action,apply_column,apply_column,hs.diagonal,hs j i (fun h => he h.symm),
    zero_smul,zero_smul,zero_add]

/-- The natural sender is a port in the full physical criterion. -/
theorem Adequate.sender (h : Adequate G d b) (hn : i ≠ j) (he : ¬ G.Adj i j) :
    Port (scaledGraph G d) (ends i j) (initial V) (ket i) (10*b) := by
  have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  refine ⟨ket_norm i,ends_site hn,ends_return (graph_support G d) he,?_⟩
  rw [initial_overlap,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rho_pos hp)]
  linarith [h.2.1,rho_pos hp]

/-- Initial mass in the two ports, measured in norm. -/
theorem ends_initial (i j : V) :
    ‖op (ends i j) (initial V)‖ ≤ 2*ρ (Fintype.card V) := by
  have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [ends_action,initial_at,initial_at]
  refine (norm_add_le _ _).trans ?_
  rw [scale_norm,scale_norm,ket_norm,ket_norm,abs_of_pos (rho_pos hp)]
  linarith

/-- Both couplings to the middle direction have the needed quadratic
precision, with the degree errors already included. -/
theorem Adequate.both_ends (h : Adequate G d b) (i j : V) :
    ‖op (ends i j) (op (scaledGraph G d) (initial V)) -
      (ρ (Fintype.card V):ℂ) • (ket i + ket j)‖ ≤ 2*b^2 := by
  rw [ends_action,smul_add,add_sub_add_comm,← sub_smul,← sub_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,ket_norm,ket_norm,mul_one,mul_one]
  linarith [h.entry i,h.entry j]

/-- Full graph transfer at the actual reciprocal scale for every
nonadjacent sender and receiver pair on the good event. -/
theorem Adequate.transfer (h : Adequate G d b) (hn : i ≠ j) (he : ¬ G.Adj i j) :
    Network (scaledGraph G d) (ends i j) (initial V) (ket i) (ket j)
      (ρ (Fintype.card V)) (10*b) := by
  have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have hb := (rho_pos hp).trans_le h.2.1
  refine ⟨h.2.2.1.weaken (by linarith),ends_hermitian i j,h.sender hn he,?_,ket_off hn,
    ?_,?_,?_,?_⟩
  · rw [ends_comm]
    exact h.sender hn.symm (fun he' => he he'.symm)
  · rw [abs_of_pos (rho_pos hp)]
    linarith [h.2.1]
  · linarith [ends_initial i j,h.2.1]
  · nlinarith [h.2.2.2.1]
  nlinarith [h.both_ends i j]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
