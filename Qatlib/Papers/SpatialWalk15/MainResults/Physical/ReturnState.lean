/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.LocalPauli
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.HybridRates
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A reverse-time estimate uniform over all normalized initial states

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

/-- Unitary duality in the time convention of the search model. -/
theorem backwards (hh : H.IsHermitian) (x y : EuclideanSpace ℂ V) (t : ℝ) :
    ⟪x,walk H t y⟫_ℂ = ⟪walk H (-t) x,y⟫_ℂ := by
  have hu := unitary_pair (hamiltonianEvolution_unitary hh (-t)) x (walk H t y)
  have he : op (HamiltonianEvolution H (-t)) (walk H t y) = y := by
    change (op (HamiltonianEvolution H (-t)) * op (HamiltonianEvolution H t)) y = y
    rw [← map_mul,hamiltonianEvolution_neg,map_one]
    rfl
  rw [he] at hu
  exact hu.symm

omit [DecidableEq V] in
/-- A unit vector near the span of two rays has bounded overlap with
every possible initialization. The coefficient on the first ray
is estimated by testing the very same residual against that ray. -/
theorem controlled_span {p q : ℂ} (hs : ‖s‖ = 1) (hx : ‖x‖ = 1) (hq : ‖q‖ ≤ 1)
    (he : ‖z - (p • s + q • w)‖ ≤ b) :
    ‖⟪z,x⟫_ℂ‖ ≤ ‖⟪z,s⟫_ℂ‖ + ‖⟪w,x⟫_ℂ‖ + ‖⟪s,w⟫_ℂ‖ + 2*b := by
  let u := z - (p • s + q • w)
  have hu : p • s = z-(q • w + u) := by unfold u; abel
  have hp : ‖p‖ ≤ ‖⟪z,s⟫_ℂ‖ + (‖⟪s,w⟫_ℂ‖ + b) := by
    have hr : ‖⟪p • s,s⟫_ℂ‖ = ‖p‖ := by
      rw [inner_smul_left,unit_inner hs,mul_one,RCLike.norm_conj]
    rw [← hr,hu,inner_sub_left,inner_add_left]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans ?_))
    rw [inner_smul_left,norm_mul,RCLike.norm_conj,← inner_conj_symm w s,Complex.norm_conj]
    refine add_le_add (mul_le_of_le_one_left (norm_nonneg _) hq) ?_
    exact (norm_inner_le_norm (𝕜 := ℂ) u s).trans (by rw [hs,mul_one]; exact he)
  have hf := (norm_inner_le_norm (𝕜 := ℂ) u x).trans
    (show ‖u‖*‖x‖ ≤ b by rw [hx,mul_one]; exact he)
  have hv := norm_inner_le_norm (𝕜 := ℂ) s x
  rw [hs,hx,mul_one] at hv
  have ht : ⟪z,x⟫_ℂ = ⟪p • s,x⟫_ℂ + ⟪q • w,x⟫_ℂ + ⟪u,x⟫_ℂ := by
    unfold u
    rw [inner_sub_left,inner_add_left]
    abel
  rw [ht]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hf).trans ?_)
  rw [inner_smul_left,inner_smul_left,norm_mul,norm_mul,RCLike.norm_conj,RCLike.norm_conj]
  linarith [mul_le_of_le_one_right (norm_nonneg p) hv,
    mul_le_of_le_one_left (norm_nonneg ⟪w,x⟫_ℂ) hq]

/-- Reverse evolution of the marked ray has a small residual at
energy one for the positive free-plus-oracle operator. -/
theorem reverse_energy (hh : H.IsHermitian) (hw : ‖w‖ = 1) (a t : ℝ) :
    ‖op (shifted (plusOracle H a w) 1) (walk (plusOracle H a w) t w)‖ =
      |a| * ‖op H w‖ := by
  rw [conserved (oracle_hermitian hh _ _),shifted_eval,apply_plus,unit_inner hw,one_smul,
    Complex.ofReal_one,one_smul,add_sub_cancel_right,scale_norm]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
