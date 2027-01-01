/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialScalar
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparing derivatives of two actual principal paths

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


/-- Product in the comparison frame, with its norm controlled at admissible times. -/
theorem regular (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hy : 0 < y) (hb : radius F G*y < 1/4) (hs : s ∈ Icc (0:ℝ) 1) :
    reverse F G y s ∈ unitaryGroup _ ℂ ∧ ‖reverse F G y s-1‖ ≤ 1/4 :=
  ⟨Submonoid.mul_mem _ (hamiltonianEvolution_unitary hg _) (hamiltonianEvolution_unitary hf _),
    (neighbourhood hf hg hs hy hb).2.le⟩

/-- Uniform first and second derivative bounds for all interpolation parameters. -/
theorem actual_bounds (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hy : 0 < y) (hb : radius F G*y < 1/4) (hs : s ∈ Icc (0:ℝ) 1) :
    2/3*‖F-G‖ ≤ ‖slope F G y s‖ ∧ ‖slope F G y s‖ ≤ 6/5*‖F-G‖ ∧
      ‖secondPath F G y s‖ ≤ 5/4*‖F-G‖ := by
  obtain ⟨hu,hw⟩ := regular hf hg hy hb hs
  obtain ⟨he,hc⟩ := directions F G
  obtain ⟨ha,hz⟩ := norms hf hg hy hb hs
  have hr := rate_range hu hw (axis F G)
  have ht := turn_bound hu hw (he.trans_le (radius_bounds F G).2.2) hc
  rw [he] at hr ht
  rw [ha,hz]
  exact ⟨hr.1,hr.2,by linarith only [mul_le_mul_of_nonneg_left ht hy.le,
    mul_le_mul_of_nonneg_right hb.le (norm_nonneg (F-G))]⟩

/-- Every earlier duration obeys the same bound on the scaled radius. -/
theorem earlier (hxy : x < y) (hb : radius F G*y < 1/4) : radius F G*x < 1/4 :=
  (mul_le_mul_of_nonneg_left hxy.le ((norm_nonneg _).trans (radius_bounds F G).1)).trans_lt hb

/-- The first derivative changes slowly enough and the rescaled second derivative
has a duration-independent Lipschitz constant. -/
theorem actual_change (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hx : 0 < x) (hxy : x < y) (hb : radius F G*y < 1/4) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖slope F G y s‖-‖slope F G x s‖ ≤ 5/4*‖F-G‖*(radius F G*(y-x)) ∧
    ‖secondPath F G y s‖/y-‖secondPath F G x s‖/x ≤ 8*radius F G*‖F-G‖*(radius F G*(y-x)) := by
  have hy := hx.trans hxy
  obtain ⟨hU,hu⟩ := regular hf hg hy hb hs
  obtain ⟨hW,hw⟩ := regular hf hg hx (earlier hxy hb) hs
  obtain ⟨h₁,h₂⟩ := norms hf hg hy hb hs
  obtain ⟨h₃,h₄⟩ := norms hf hg hx (earlier hxy hb) hs
  have hp := (path_change hf hg hs hxy.le).2
  obtain ⟨he,hc⟩ := directions F G
  have hr := (norm_sub_norm_le _ _).trans (rate_change hU hW hu hw (axis F G))
  have ht := (norm_sub_norm_le _ _).trans
    (turn_change hU hW hu hw (he.trans_le (radius_bounds F G).2.2) hc)
  rw [he] at hr ht
  rw [h₁,h₂,h₃,h₄,mul_div_cancel_left₀ _ hy.ne',mul_div_cancel_left₀ _ hx.ne']
  have hh : 0 ≤ radius F G := (norm_nonneg _).trans (radius_bounds F G).1
  exact ⟨hr.trans (mul_le_mul_of_nonneg_left hp (by positivity)),
    ht.trans (mul_le_mul_of_nonneg_left hp (by positivity))⟩

/-- Pointwise comparison for each of the three norm terms of (22). -/
theorem pointwise (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hx : 0 < x) (hxy : x < y) (hb : radius F G*y < 1/4) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖F-G‖/3*gain x y ≤ ‖slope F G x s‖/x-‖slope F G y s‖/y ∧
    ‖slope F G y s‖^2/y ≤ ‖slope F G x s‖^2/x ∧
    ‖secondPath F G y s‖/y-‖secondPath F G x s‖/x ≤ ‖F-G‖/2*gain x y := by
  have hh : 0 ≤ radius F G := (norm_nonneg _).trans (radius_bounds F G).1
  have hp := (actual_bounds hf hg hx (earlier hxy hb) hs).1
  obtain ⟨h₁,h₂⟩ := actual_change hf hg hx hxy hb hs
  exact ⟨first_drop hx hxy hh hb.le (norm_nonneg _) hp h₁,
    square_drop hx hxy hh hb.le (norm_nonneg _) hp (norm_nonneg _) h₁,
    h₂.trans (second_rise hx hxy hh hb.le (norm_nonneg _))⟩

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
