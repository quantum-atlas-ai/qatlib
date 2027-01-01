/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.HighSimplicity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Testing the printed low-energy eigenstates without a splitting hypothesis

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

/-- Existence of orthonormal eigenvectors matching the two signed
states in equation 3 within a fixed tolerance. Their phases, eigenvalues
and indices are unconstrained. -/
def Hybrid (H : Matrix V V ℂ) (w u : EuclideanSpace ℂ V) :=
  ∃ (x y : EuclideanSpace ℂ V) (d c : ℝ), ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x,y⟫_ℂ = 0 ∧
    op H x = (d:ℂ) • x ∧ op H y = (c:ℂ) • y ∧
    ‖x-signedPair w u 1‖ ≤ 1/16 ∧ ‖y-signedPair w u (-1)‖ ≤ 1/16

omit [DecidableEq V] in
/-- The symmetric candidate reads a fixed fraction of the marked ray. -/
theorem signed_read (hw : ‖w‖ = 1) (hu : ⟪w,u⟫_ℂ = 0)
    (hx : ‖x-signedPair w u 1‖ ≤ 1/16) :
    1/2 ≤ ‖⟪w,x⟫_ℂ‖ := by
  have ht := norm_inner_le_norm (𝕜 := ℂ) w (x-signedPair w u 1)
  rw [hw,one_mul,inner_sub_right] at ht
  have he := abs_le.mp ((abs_norm_sub_norm_le _ _).trans (ht.trans hx))
  have hp := rho_pos (by decide : 0 < 2)
  have hs : ρ 2 ^ 2 = 1/2 := by rw [rho_sq]; norm_num
  rw [signedPair,inner_smul_right,inner_add_right,inner_smul_right,hu,
    unit_inner hw,mul_zero,add_zero,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp] at he
  nlinarith [he.1,norm_nonneg ⟪w,x⟫_ℂ]

/-- The marked component forces any such eigenvalue away from zero. -/
theorem marked_energy (hh : H.IsHermitian) (hx : ‖x‖ = 1) (hw : ‖w‖ = 1)
    (he : op (-(H+target w)) x = (d:ℂ) • x) (hf : 1/2 ≤ ‖⟪w,x⟫_ℂ‖)
    (hs : ‖op H w‖ ≤ 1/8) : 3/4 ≤ |d| := by
  have hu := congrArg (fun z => ⟪w,z⟫_ℂ) he
  simp only [map_neg,map_add,_root_.neg_apply,_root_.add_apply,apply_target,inner_neg_right,
    inner_add_right,inner_smul_right,unit_inner hw,mul_one] at hu
  have ht : ((d+1:ℝ):ℂ)*⟪w,x⟫_ℂ = -⟪op H w,x⟫_ℂ := by
    rw [test_hermitian hh,Complex.ofReal_add,Complex.ofReal_one]
    linear_combination -hu
  have hm := congrArg norm ht
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_neg] at hm
  have hq := norm_inner_le_norm (𝕜 := ℂ) (op H w) x
  rw [hx,mul_one] at hq
  have hv := mul_le_mul_of_nonneg_left hf (abs_nonneg (d+1))
  linarith [le_abs_self (d+1),neg_le_abs d]

/-- Uniform control of a marked column from the near-projector hypothesis. -/
theorem NearProjector.at_mark (h : NearProjector H s b) (hw : ‖w‖ = 1)
    (he : ‖⟪s,w⟫_ℂ‖ ≤ ε) : ‖op H w‖ ≤ b+ε := by
  refine (norm_le_norm_sub_add _ (⟪s,w⟫_ℂ • s)).trans ?_
  have hu := h.2.2.2 w
  rw [hw,mul_one] at hu
  rw [norm_smul,h.2.1,mul_one]
  exact add_le_add hu he

/-- Any orthonormal pair approximating the two signed combinations
must produce a large transition, without assuming distinct energies. -/
theorem Aligned.hybrid (h : Aligned H s v a t b) (hv : ⟪v,w⟫_ℂ ≠ 0)
    (hb : b ≤ 1/16) (hw : ‖w‖ = 1) (he : ‖⟪s,w⟫_ℂ‖ ≤ 1/16)
    (ho : ⟪w,u⟫_ℂ = 0) (hs : ‖s-u‖ ≤ 1/8) (hm : Hybrid (-(H+target w)) w u) :
    ∃ r : ℝ, 1/4 ≤ ‖⟪w,walk (-(H+target w)) r s⟫_ℂ‖^2 := by
  obtain ⟨x,y,d,c,hx,hy,hxy,hd,hc,hl,hr⟩ := hm
  have hu := signed_read hw ho hl
  have hh := marked_energy h.1.1 hx hw hd hu ((h.1.at_mark hw he).trans (by linarith))
  have hk := h.simple hv (norm_pos_iff.mp (by linarith : 0 < ‖⟪w,x⟫_ℂ‖))
    hy hxy hd hc (by linarith)
  exact pair_implies_success (h.1.1.add (target_hermitian w)).neg hs hw hd hc hk hl hr

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
