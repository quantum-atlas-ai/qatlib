/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.StarEstimate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The endpoint vectors in the three-site protocol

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

variable {l i j : V}

/-- Three distinct pairwise nonadjacent vertices. -/
def Triple (G : SimpleGraph V) (l i j : V) :=
  l ≠ i ∧ l ≠ j ∧ i ≠ j ∧ ¬ G.Adj l i ∧ ¬ G.Adj l j ∧ ¬ G.Adj i j

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Cyclic relabeling of a nonadjacent triple. -/
theorem Triple.cycle (h : Triple G l i j) : Triple G i j l :=
  ⟨h.2.2.1,h.1.symm,h.2.1.symm,h.2.2.2.2.2,fun he => h.2.2.2.1 he.symm,
    fun he => h.2.2.2.2.1 he.symm⟩

omit [Fintype V] in
/-- Cyclically permuting the marked sites preserves the potential. -/
theorem three_rotate (l i j : V) : threeSites l i j = threeSites i j l := by
  unfold threeSites
  abel

/-- The three-site projection reads three individual coordinates. -/
theorem three_action (l i j : V) (x : EuclideanSpace ℂ V) :
    op (threeSites l i j) x = x l • ket l + x i • ket i + x j • ket j := by
  rw [threeSites,map_add,map_add,_root_.add_apply,_root_.add_apply,mark_value,mark_value,
    mark_value]

omit [DecidableRel G.Adj] in
/-- Each individual endpoint meets the criterion for any supported
free generator. -/
theorem Triple.port (h : Triple G l i j) (hs : Supported G H)
    (hb : ρ (Fintype.card V) ≤ b) :
    Port H (threeSites l i j) (initial V) (ket l) b := by
  refine ⟨ket_norm _,?_,?_,?_⟩
  · rw [three_action,ket_at,ket_at,ket_at,ite_eq_left rfl,ite_eq_right h.1.symm,
      ite_eq_right h.2.1.symm,one_smul,zero_smul,zero_smul,add_zero,add_zero]
  · rw [three_action,apply_column,apply_column,apply_column,hs.diagonal,
      hs i l (fun he => h.2.2.2.1 he.symm),hs j l (fun he => h.2.2.2.2.1 he.symm),
      zero_smul,zero_smul,zero_smul,add_zero,add_zero]
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨l⟩
  rwa [initial_overlap,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rho_pos hn)]

/-- The symmetric Bell vector is also a valid port, even though
individual local degrees may differ. -/
theorem bell_port (he : i ≠ j) (hu : Port H A s (ket i) b) (hv : Port H A s (ket j) b)
    (hb : 0 ≤ b) : Port H A s (bell i j) (10*b) := by
  refine ⟨bell_unit he,?_,?_,?_⟩
  · rw [bell,signedPair,map_smul,map_add,map_smul,hu.2.1,hv.2.1]
  · rw [bell,signedPair,map_smul,map_add,map_smul,map_smul,map_add,map_smul,hu.2.2.1,
      hv.2.2.1,smul_zero,add_zero,smul_zero]
  rw [bell,signedPair,Complex.ofReal_one,one_smul,inner_smul_right,inner_add_right,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rho_pos (by decide : 0 < 2))]
  refine (mul_le_of_le_one_left (norm_nonneg _) (rho_le (by decide : 0 < 2))).trans ?_
  exact (norm_add_le _ _).trans (by linarith [hu.2.2.2,hv.2.2.2])

/-- The initial amplitude at the three sites remains of order 1/√n. -/
theorem three_initial (l i j : V) :
    ‖op (threeSites l i j) (initial V)‖ ≤ 3*ρ (Fintype.card V) := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨l⟩
  change ‖op (ends l i + mark j) (initial V)‖ ≤ _
  rw [map_add,_root_.add_apply,mark_value,initial_at]
  refine (norm_add_le _ _).trans ?_
  rw [scale_norm,ket_norm,mul_one,abs_of_pos (rho_pos hn)]
  linarith [ends_initial l i]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
