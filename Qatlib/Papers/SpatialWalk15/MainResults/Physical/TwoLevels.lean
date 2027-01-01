/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.DenseSpectrum
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BulkCut
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting two low levels without resolving their splitting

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

omit [DecidableEq V] in
/-- Unit vectors close to the same unit line cannot have small overlap. -/
theorem same_line {p q : ℂ} (hs : ‖s‖ = 1) (hx : ‖x‖ = 1)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hu : ‖s-p • x‖ ≤ 1/4) (hv : ‖w-q • x‖ ≤ 1/4) :
    1/2 ≤ ‖⟪w,s⟫_ℂ‖ := by
  have h₁ := norm_inner_le_norm (𝕜 := ℂ) (w-q • x) s
  have h₂ := norm_inner_le_norm (𝕜 := ℂ) (q • x) (s-p • x)
  rw [hs,mul_one,inner_sub_left] at h₁
  rw [norm_smul,hq,hx,mul_one,one_mul,inner_sub_right] at h₂
  have he : ‖⟪q • x,p • x⟫_ℂ‖ = 1 := by
    rw [inner_smul_left,inner_smul_right,unit_inner hx,mul_one,norm_mul,
      RCLike.norm_conj,hq,hp,mul_one]
  have h₃ := abs_norm_sub_norm_le ⟪q • x,s⟫_ℂ ⟪q • x,p • x⟫_ℂ
  have h₄ := abs_norm_sub_norm_le ⟪w,s⟫_ℂ ⟪q • x,s⟫_ℂ
  linarith [(abs_le.mp (h₃.trans h₂)).1,(abs_le.mp (h₄.trans h₁)).1]

/-- An approximate null vector of a Hermitian operator with all but
one level far from zero must be close to the exceptional line. -/
theorem single_low (hh : H.IsHermitian) (i : V)
    (hi : ∀ j, j ≠ i → 1/8 < hh.eigenvalues j)
    (hs : ‖s‖ = 1) (he : ‖op H s‖ ≤ 1/64) :
    ∃ q : ℂ, ‖q‖ = 1 ∧ ‖s-q • hh.eigenvectorBasis i‖ ≤ 1/4 := by
  have hd : ∀ j, j ≠ i → 1/8 ≤ |hh.eigenvalues j-0| := by
    intro j hj
    rw [sub_zero]
    exact (hi j hj).le.trans (le_abs_self _)
  have hu : ‖op (shifted H 0) s‖ ≤ 1/64 := by simpa [shifted_eval] using he
  obtain ⟨q,hq,hv⟩ := isolated_ray hh i (by norm_num : (0:ℝ)<1/8) hd hs
    (show ‖s-s‖ ≤ 0 by simp) hu
  exact ⟨q,hq,hv.trans (by norm_num)⟩

/-- Two almost orthogonal approximate null directions require at least
two low levels, counting multiplicity. -/
theorem two_low [Nonempty V] (hh : H.IsHermitian) (hs : ‖s‖ = 1) (hw : ‖w‖ = 1)
    (ho : ‖⟪w,s⟫_ℂ‖ ≤ 1/4) (hu : ‖op H s‖ ≤ 1/64) (hv : ‖op H w‖ ≤ 1/64) :
    ∃ i j, i ≠ j ∧ hh.eigenvalues i ≤ 1/8 ∧ hh.eigenvalues j ≤ 1/8 := by
  have he : ‖op (shifted H 0) s‖ ≤ 1/64 := by simpa [shifted_eval] using hu
  obtain ⟨i,hi⟩ := nearest hh hs he
  by_contra! hf
  have hk : hh.eigenvalues i ≤ 1/8 := by linarith [(abs_le.mp hi).2]
  have hd : ∀ j, j ≠ i → 1/8 < hh.eigenvalues j := fun j hj => hf i j hj.symm hk
  obtain ⟨p,hp,hx⟩ := single_low hh i hd hs hu
  obtain ⟨q,hq,hy⟩ := single_low hh i hd hw hv
  linarith [same_line hs (hh.eigenvectorBasis.orthonormal.norm_eq_one i) hp hq hx hy]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
