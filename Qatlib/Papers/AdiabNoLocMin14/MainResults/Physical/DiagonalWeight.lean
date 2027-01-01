/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Observable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Site probabilities, real diagonal expectations, and their population speed

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


namespace Runtime

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
open scoped Matrix.Norms.L2Operator
variable {T ε g M : ℝ}

namespace Escape

open Qatlib.Papers.SwitchAdiab12.MainResults.Interpolation
open scoped InnerProductSpace
variable {A B : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}
variable {v z : EuclideanSpace ℂ V} {q : ℝ → EuclideanSpace ℂ V} {F : ℝ → ℝ}

/-- Diagonal energies are classical weighted averages of the actual Born probabilities. -/
theorem weighted (W : V → ℝ) (v : EuclideanSpace ℂ V) :
    value (lift (diagonal W)) v = ∑ i, W i*‖v i‖^2 := by
  rw [value,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((lift (diagonal W) v i)*star (v i)).re = _
  rw [diagonal_action,mul_assoc]
  have he : v i * star (v i) = ((‖v i‖:ℝ):ℂ)^2 := RCLike.mul_conj _
  rw [he,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

/-- Diagonal observables commute and therefore have no instantaneous response to
the diagonal part of the Schrödinger generator. -/
theorem diagonal_cancels (W f : V → ℝ) (v : EuclideanSpace ℂ V) (T : ℝ) :
    rate (lift (diagonal f)) v
      ((-Complex.I*(T:ℂ)) • lift (diagonal W) v) = 0 := by
  let A := lift (diagonal f)
  let B := lift (diagonal W)
  have he : B (A v) = A (B v) := by
    apply WithLp.ofLp_injective
    funext i
    change B (A v) i = A (B v) i
    simp only [A,B,diagonal_action,mul_left_comm]
  have ha : inner ℂ (A v) (B v) = inner ℂ v (A (B v)) :=
    (lift_self (diagonal_real f)).isSymmetric _ _
  have hb : inner ℂ (B v) (A v) = inner ℂ v (B (A v)) :=
    (lift_self (diagonal_real W)).isSymmetric _ _
  have hr : (inner ℂ (A v) (B v)).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [inner_conj_symm,hb,ha,he]
  change rate A v ((-Complex.I*(T:ℂ)) • B v) = 0
  rw [rate,inner_smul_right]
  simp [hr]

/-- A diagonal mask with weights between zero and one contracts the Hilbert norm. -/
theorem mask_norm (hf : ∀ i, f i ∈ Icc (0:ℝ) 1) (v : EuclideanSpace ℂ V) :
    ‖lift (diagonal f) v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  change ‖lift (diagonal f) v i‖ ≤ ‖v i‖
  rw [diagonal_action,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf i).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hf i).2

/-- The potential scale disappears from the probability speed estimate. -/
theorem speed (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ)
    (hf : ∀ i, f i ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (hv : ‖v‖ = 1) (hT : 0 ≤ T) :
    rate (lift (diagonal f)) v ((-Complex.I*(T:ℂ)) • operator G W s v) ≤
      4*G.maxDegree*T := by
  let A := lift (diagonal f)
  let L := lift (G.lapMatrix ℝ)
  let D := lift (diagonal W)
  let r : ℂ := -Complex.I*T
  have he : operator G W s = (1-s) • L + s • D := by
    rw [operator,pathOp,lift_add,lift_scale,lift_scale]
  have hzero : (inner ℂ (A v) (r • D v)).re = 0 := by
    have h : rate A v (r • D v) = 0 := diagonal_cancels W f v T
    rw [rate] at h
    linarith
  have hid : rate A v (r • operator G W s v) =
      2*(1-s)*(inner ℂ (A v) (r • L v)).re := by
    rw [rate,he,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,
      smul_add,smul_comm r (1-s),smul_comm r s,inner_add_right,← Complex.coe_smul,
      ← Complex.coe_smul s,inner_smul_right _ _ (s:ℂ),inner_smul_right _ _ ((1-s:ℝ):ℂ)]
    simp only [Complex.add_re,Complex.re_ofReal_mul,hzero]
    ring
  rw [hid]
  have hb := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (A v) (r • L v))
  have ha : ‖A v‖ ≤ 1 := (mask_norm hf v).trans_eq hv
  have hl : ‖L v‖ ≤ 2*G.maxDegree :=
    (L.le_opNorm v).trans (by rw [hv,mul_one]; exact kinetic_norm G)
  have hr : ‖r‖ = T := by simp [r,Real.norm_eq_abs,abs_of_nonneg hT]
  rw [norm_smul,hr] at hb
  have hk := hb.trans (mul_le_mul ha (mul_le_mul_of_nonneg_left hl hT)
    (mul_nonneg hT (norm_nonneg _)) zero_le_one)
  have hm := mul_le_mul_of_nonneg_left hk (show 0 ≤ 2*(1-s) from by linarith [hs.2])
  linarith [mul_nonneg hs.1 (mul_nonneg hT (Nat.cast_nonneg (α := ℝ) G.maxDegree))]

end Escape

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
