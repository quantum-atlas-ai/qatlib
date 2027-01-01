/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Control of the functional from the earlier side of a duration interval

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace Radial

open Set Filter MeasureTheory
open scoped Topology
variable {P Q R S U V W X Y Z F₁ F₂ G₁ G₂ : Matrix (Fin D) (Fin D) ℂ}
variable {p q w M d c b z ρ τ : ℝ}
variable {f g f₁ f₂ f₃ K K₁ K₂ : ℝ → Matrix (Fin D) (Fin D) ℂ}


/-- The reverse comparisons of the unscaled norms have the same constants. -/
theorem return_change (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hx : 0 < x) (hxy : x < y) (hb : radius F G*y < 1/4) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖slope F G x s‖-‖slope F G y s‖ ≤ 5/4*‖F-G‖*(radius F G*(y-x)) ∧
    ‖secondPath F G x s‖/x-‖secondPath F G y s‖/y ≤ ‖F-G‖/2*gain x y := by
  have hy := hx.trans hxy
  obtain ⟨hU,hu⟩ := regular hf hg hy hb hs
  obtain ⟨hW,hw⟩ := regular hf hg hx (earlier hxy hb) hs
  obtain ⟨h₁,h₂⟩ := norms hf hg hy hb hs
  obtain ⟨h₃,h₄⟩ := norms hf hg hx (earlier hxy hb) hs
  have hp := (path_change hf hg hs hxy.le).2
  rw [norm_sub_rev] at hp
  obtain ⟨he,hc⟩ := directions F G
  have hr := (norm_sub_norm_le _ _).trans (rate_change hW hU hw hu (axis F G))
  have ht := (norm_sub_norm_le _ _).trans
    (turn_change hW hU hw hu (he.trans_le (radius_bounds F G).2.2) hc)
  rw [he] at hr ht
  rw [h₁,h₂,h₃,h₄,mul_div_cancel_left₀ _ hy.ne',mul_div_cancel_left₀ _ hx.ne']
  have hh : 0 ≤ radius F G := (norm_nonneg _).trans (radius_bounds F G).1
  exact ⟨hr.trans (mul_le_mul_of_nonneg_left hp (by positivity)),
    ht.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans
      (second_rise hx hxy hh hb.le (norm_nonneg _)))⟩

/-- Upper bounds on both gains after dividing by the respective durations. -/
theorem return_scalar (hx : 0 < x) (hxy : x < y) (hs : ρ*x ≤ 1/4) (hd : 0 ≤ d)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (h₁ : p ≤ 6/5*d) (h₂ : q ≤ 6/5*d)
    (he : p-q ≤ 5/4*d*(ρ*(y-x))) :
    p/x-q/y ≤ 2*d*gain x y ∧ p^2/x-q^2/y ≤ 3*d^2*gain x y := by
  have hy := hx.trans hxy
  have hn := gain_pos hx hxy
  have hb : (p-q)/y ≤ 5/16*d*gain x y := by
    rw [div_le_iff₀ hy]
    rw [← gain_mul hx hy] at he
    linarith only [he,mul_le_mul_of_nonneg_right hs (mul_nonneg (mul_nonneg hd hn.le) hy.le)]
  have hi : p/x-q/y ≤ 2*d*gain x y := by
    rw [show p/x-q/y = p*gain x y+(p-q)/y by unfold gain;ring]
    linarith only [hb,mul_le_mul_of_nonneg_right h₁ hn.le,mul_nonneg hd hn.le]
  refine ⟨hi,?_⟩
  rw [show p^2/x-q^2/y = p*(p/x-q/y)+q*((p-q)/y) by ring]
  have h₃ := mul_le_mul_of_nonneg_left hi hp
  have h₄ := mul_le_mul_of_nonneg_left hb hq
  have h₅ := mul_nonneg hd hn.le
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_right h₁ h₅,mul_le_mul_of_nonneg_right h₂ h₅,
    mul_nonneg hd h₅]

/-- All three comparisons hold for the same physical endpoints and interpolation value. -/
theorem return_terms (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hx : 0 < x) (hxy : x < y) (hb : radius F G*y < 1/4) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖slope F G x s‖/x-‖slope F G y s‖/y ≤ 2*‖F-G‖*gain x y ∧
    ‖slope F G x s‖^2/x-‖slope F G y s‖^2/y ≤ 3*‖F-G‖^2*gain x y ∧
    ‖secondPath F G x s‖/x-‖secondPath F G y s‖/y ≤ ‖F-G‖/2*gain x y := by
  have hh := earlier hxy hb
  obtain ⟨h₁,h₂⟩ := return_change hf hg hx hxy hb hs
  obtain ⟨hu,hv⟩ := return_scalar hx hxy hh.le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (actual_bounds hf hg hx hh hs).2.1 (actual_bounds hf hg (hx.trans hxy) hb hs).2.1 h₁
  exact ⟨hu,hv,h₂⟩

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
