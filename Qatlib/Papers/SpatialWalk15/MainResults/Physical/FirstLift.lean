/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.FirstOrder
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Eigenvalue and trajectory control for the compression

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

open Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical (move stay)

/-- Proximity to a genuine level of the physical matrix. The definition
does not impose a separation condition inside the doublet. -/
def LevelWithin (H : Matrix V V ℂ) (d ε : ℝ) :=
  ∃ (x : EuclideanSpace ℂ V) (level : ℝ), ‖x‖ = 1 ∧ op H x = (level:ℂ) • x ∧ |level-d| ≤ ε

/-- Reversing the sign in the residual estimate. -/
theorem FirstOrder.reverse (h : FirstOrder A H c a b) : FirstOrder A H c (-a) b :=
  ⟨h.hermitian,h.nonneg,h.error,h.center,by rw [abs_neg]; exact h.rate⟩

/-- Every normalized compressed eigenvector yields an actual level
within eight times the square of the error bound. -/
theorem FirstOrder.lift [Nonempty V] (h : FirstOrder A H c a b)
    (hu : op A x = x) (hx : ‖x‖ = 1)
    (he : op (compressed A H c) x = (a:ℂ) • x) (hb : b ≤ 1/2) :
    LevelWithin (-(A+H)) (-1+c+a) (8*b^2) := by
  have hv := h.reverse.bound hu
    (show op (compressed A H c) x = -((-a:ℝ):ℂ) • x by rw [Complex.ofReal_neg,neg_neg,he]) hx hx
  have hm : Quasimode (-(A+H)) x (-1+c+a) b (4*b^2) := by
    refine ⟨hx,trial H x,trial_close h.error hx,?_⟩
    rw [shifted_eval,Complex.ofReal_add,add_smul,← sub_sub]
    rw [shifted_eval,Complex.ofReal_neg,neg_smul,← sub_eq_add_neg] at hv
    exact hv
  obtain ⟨i,hi⟩ := hm.detect h.hermitian hb
  exact ⟨_,_,h.hermitian.eigenvectorBasis.orthonormal.norm_eq_one i,
    basis_level h.hermitian i,hi.trans_eq (by ring)⟩

/-- The full trajectory from a nearby input. The quadratic residual
accumulates linearly in elapsed time. -/
theorem FirstOrder.follow (h : FirstOrder A H c a b)
    (hu : op A x = x) (hv : op A y = y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : Swing (compressed A H c) x y a) (hs : ‖s-x‖ ≤ ε) (ht : 0 ≤ t) :
    ‖walk (shifted (-(A+H)) (-1+c)) t s - (stay a t • x + move a t • y)‖ ≤
      ε+3*b+8*t*b^2 := by
  have hh := shifted_hermitian h.hermitian (-1+c)
  have hf := track_exchange hh ht (h.bound hu he.1 hx hy) (h.bound hv he.2 hy hx)
    (trial_close h.error hx) (trial_close h.error hy)
  exact (propagate hh t hs hf).trans_eq (by ring)

/-- Probability at the marked vertex, allowing the exchange partner
to have less than unit overlap with that vertex. -/
theorem FirstOrder.weight (h : FirstOrder A H c a b)
    (hu : op A x = x) (hv : op A y = y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : Swing (compressed A H c) x y a) (hs : ‖s-x‖ ≤ ε) (ht : 0 ≤ t)
    (hn : ‖s‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪w,x⟫_ℂ = 0) (hd : ⟪w,y⟫_ℂ = (d:ℂ)) :
    |‖⟪w,walk (-(A+H)) t s⟫_ℂ‖^2 - d^2*Real.sin (a*t)^2| ≤
      2*(ε+3*b+8*t*b^2) := by
  let v := walk (shifted (-(A+H)) (-1+c)) t s
  let z := stay a t • x + move a t • y
  have hc : ‖⟪w,v⟫_ℂ-⟪w,z⟫_ℂ‖ ≤ ε+3*b+8*t*b^2 := by
    rw [← inner_sub_right]
    refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
    rw [hw,one_mul]
    exact h.follow hu hv hx hy he hs ht
  have hv' : ‖⟪w,v⟫_ℂ‖ ≤ 1 := (norm_inner_le_norm (𝕜 := ℂ) w v).trans_eq (by
    rw [hw,one_mul,show ‖v‖ = 1 from (walk_norm (shifted_hermitian h.hermitian _) _ _).trans hn])
  have hz' : ‖⟪w,z⟫_ℂ‖ ≤ 1 := by
    unfold z
    rw [inner_add_right,inner_smul_right,inner_smul_right,ho,mul_zero,zero_add,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (move_bound a t)).trans
      ((norm_inner_le_norm (𝕜 := ℂ) w y).trans_eq (by rw [hw,hy,mul_one]))
  rw [phase_read _ _ _ _ (-1+c),← he.transition ho hd,he.exact]
  change |‖⟪w,v⟫_ℂ‖^2-‖⟪w,z⟫_ℂ‖^2| ≤ _
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith) ((abs_norm_sub_norm_le _ _).trans hc)
    (abs_nonneg _) (by norm_num)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
