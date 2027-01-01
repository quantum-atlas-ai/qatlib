/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ProjectorApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Phase choice and norm convergence for the top state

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

/-- A phase-fixed principal eigenvector with the original generator
and a prescribed error bound on the rank-one approximation. -/
def Aligned (H : Matrix V V ℂ) (s v : EuclideanSpace ℂ V) (a t b : ℝ) :=
  NearProjector H s b ∧ Principal H v a ∧ ⟪s,v⟫_ℂ = (t:ℂ) ∧ |a-1| ≤ b ∧
    1-2*b ≤ t ∧ t ≤ 1 ∧ b ≤ 1/4

/-- The amplitude is positive real, avoiding any arbitrary orientation
of a principal eigenvector supplied by the spectral theorem. -/
theorem NearProjector.choose [Nonempty V] (h : NearProjector H s b) (hb : b ≤ 1/4) :
    ∃ v a t, Aligned H s v a t b := by
  obtain ⟨i,hi⟩ := highest h.1
  obtain ⟨ha,ht,hu⟩ := h.overlap hi
  obtain ⟨q,hq,hv⟩ := align (s := s) (w := h.1.eigenvectorBasis i) rfl (by linarith)
  exact ⟨_,_,_,h,hi.phase hq,hv,ha,ht,hu,hb⟩

/-- Numerical bounds used in the complementary-space calculation. -/
theorem Aligned.levels (h : Aligned H s v a t b) :
    0 ≤ b ∧ 3/4 ≤ a ∧ a ≤ 5/4 ∧ 1/2 ≤ t ∧ t ≤ 1 := by
  rcases h with ⟨hh,_,_,ha,hb,ht,hu⟩
  obtain ⟨hl,hr⟩ := abs_le.mp ha
  exact ⟨hh.2.2.1,by linarith,by linarith,by linarith,ht⟩

/-- Closeness in vector norm on the same linear scale as the operator error. -/
theorem Aligned.close (h : Aligned H s v a t b) : ‖v-s‖ ≤ 4*b := by
  obtain ⟨hb,ha,_,ht,_⟩ := h.levels
  have hp : 0 < a := by linarith
  have hu := h.1.match_level h.2.1
  rw [h.2.2.1,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    abs_of_pos (by linarith : 0 < t)] at hu
  have he := h.1.2.2.2 v
  rw [h.2.1.2.2.1,h.2.2.1,h.2.1.2.1,mul_one] at he
  have hs : ‖(t:ℂ) • s - (a:ℂ) • s‖ ≤ b := by
    rwa [← sub_smul,← Complex.ofReal_sub,scale_norm,h.1.2.1,mul_one,abs_sub_comm]
  have hx := norm_sub_le_norm_sub_add_norm_sub ((a:ℂ) • v) ((t:ℂ) • s) ((a:ℂ) • s)
  rw [← smul_sub,scale_norm,abs_of_pos hp] at hx
  nlinarith [norm_nonneg (v-s)]

/-- On the orthogonal complement of the top eigenvector the original
matrix has small norm, controlling both signs of the spectrum. -/
theorem Aligned.off (h : Aligned H s v a t b) (hx : ⟪v,x⟫_ℂ = 0) :
    ‖op H x‖ ≤ 5*b*‖x‖ := by
  have hu := norm_inner_le_norm (𝕜 := ℂ) (s-v) x
  rw [inner_sub_left,hx,sub_zero,norm_sub_rev s] at hu
  refine (norm_le_norm_sub_add _ (⟪s,x⟫_ℂ • s)).trans ((add_le_add (h.1.2.2.2 x) ?_).trans_eq
    (show b*‖x‖+4*b*‖x‖ = 5*b*‖x‖ by ring))
  rw [norm_smul,h.1.2.1,mul_one]
  exact hu.trans (mul_le_mul_of_nonneg_right h.close (norm_nonneg _))

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
