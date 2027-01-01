/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.FixedMark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Norm comparison at the true principal eigenvalue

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

/-- The normalized matrix acts by a contraction on the whole space. -/
theorem Gap.contract (h : Gap H s c) (x : EuclideanSpace ℂ V) : ‖op H x‖ ≤ ‖x‖ := by
  let y := ⟪s,x⟫_ℂ • s
  let z := x-y
  have hz : ⟪s,z⟫_ℂ = 0 := by
    unfold z y
    rw [inner_sub_right,inner_smul_right,unit_inner h.unit,mul_one,sub_self]
  have hf : ⟪y,z⟫_ℂ = 0 := by unfold y; rw [inner_smul_left,hz,mul_zero]
  have hu : ⟪y,op H z⟫_ℂ = 0 := by
    unfold y
    rw [inner_smul_left,← test_hermitian h.hermitian,h.top,hz,mul_zero]
  have ht : op H y = y := by unfold y; rw [map_smul,h.top]
  have hv : x = y+z := by unfold z; rw [add_sub_cancel]
  have he := (h.off hz).trans (mul_le_of_le_one_left (norm_nonneg z) h.bounds.2.le)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hv,map_add,ht,norm_add_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ),hu,hf]
  exact add_le_add_right ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr he) _

/-- A positive top value dominates the norm of the full matrix,
including its negative spectrum in the small-error range. -/
theorem Aligned.norm_bound (h : Aligned H s v a t b) (hb : b ≤ 1/40)
    (x : EuclideanSpace ℂ V) : ‖op H x‖ ≤ a*‖x‖ := by
  have ha : 0 < a := by linarith [h.levels.2.1]
  have hu := (h.gap hb).contract x
  rwa [byTop,map_smul,_root_.smul_apply,scale_norm,abs_of_pos (inv_pos.mpr ha),
    inv_mul_le_iff₀ ha] at hu

/-- Undo the scaling by d on the whole principal eigenpair. -/
theorem principal_adjacency (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : 0 < d) (h : Principal (scaledGraph G d) v a) :
    Principal (G.adjMatrix ℂ) v (a*d) := by
  refine ⟨graph_hermitian G,h.2.1,?_,?_⟩
  · have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have he := h.2.2.1
    rw [scaledGraph,map_smul,_root_.smul_apply,Complex.ofReal_inv] at he
    have ht := congrArg (fun z => (d:ℂ) • z) he
    rw [← mul_smul,mul_inv_cancel₀ hn,one_smul,← mul_smul,mul_comm] at ht
    rwa [Complex.ofReal_mul]
  intro b x hx he
  exact (div_le_iff₀ hd).mp (h.2.2.2 _ x hx (normalize_level G he d))

/-- Any two eigenstates satisfying the top condition have the same energy. -/
theorem Principal.unique (h : Principal H x a) (g : Principal H y b) : a = b :=
  le_antisymm (g.2.2.2 _ _ h.2.1 h.2.2.1) (h.2.2.2 _ _ g.2.1 g.2.2.1)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
