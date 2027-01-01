/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialEdge
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The correct subdivision scale and threshold for a common gap bound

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


/-- The lower envelope is comparable to the endpoint scale times the square of the
distance, including at distinct commuting endpoints. -/
theorem coefficient_scale (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hl : 0 < gap) (hd : gap ≤ ‖F-G‖) :
    12*Timing.rate F G*‖F-G‖^2/gap^3 ≤ coefficient F G gap ∧
    coefficient F G gap ≤ 56*Timing.rate F G*‖F-G‖^2/gap^3 := by
  have hd' := hl.trans_le hd
  have h : F ≠ G := sub_ne_zero.mp (norm_pos_iff.mp hd')
  obtain ⟨hy,hb⟩ := edge_radius h
  obtain ⟨hu,hv⟩ := scale hf hg one_pos hy hb hl hd
  have hp := Timing.rate_pos h
  refine ⟨le_trans (le_of_eq ?_) hu,hv.trans_eq ?_⟩ <;> unfold Timing.edge <;> field_simp <;> ring

/-- Positive coefficient in the nontrivial regime. -/
theorem positive (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hl : 0 < gap) (hd : gap ≤ ‖F-G‖) : 0 < coefficient F G gap := by
  have hp := hl.trans_le hd
  have ht := Timing.rate_pos (sub_ne_zero.mp (norm_pos_iff.mp hp))
  exact lt_of_lt_of_le (by positivity) (coefficient_scale hf hg hl hd).1

/-- Convert the small-step constraint without changing its strict endpoint. -/
theorem allowed_iff (F G : Matrix (Fin D) (Fin D) ℂ) (hm : 0 < M) (t : ℝ) :
    t/M ∈ Timing.allowed F G 1 ↔ t ∈ Timing.allowed F G M := by
  simp only [Timing.allowed,mem_ofPred_eq,div_pos_iff_of_pos_right hm,
    ← mul_div_assoc,div_lt_iff₀ hm]
  constructor <;> rintro ⟨ht,hb⟩ <;> exact ⟨ht,by linarith only [hb]⟩

/-- The sharp subdivision threshold is strictly greater than the coefficient
divided by the desired tolerance. -/
theorem feasible (hf : F.IsHermitian) (hg : G.IsHermitian) (h : F ≠ G)
    (hl : 0 < gap) (hm : 0 < M) (he : 0 < ε) :
    (∃ t ∈ Timing.allowed F G M, objective F G M gap (t/M) ≤ ε) ↔
      coefficient F G gap/ε < M := by
  rw [div_lt_iff₀' he,← div_lt_iff₀ hm]
  constructor
  · rintro ⟨t,ht,hb⟩
    exact (not_attained hf hg h hl hm ((allowed_iff F G hm t).mpr ht)).trans_le hb
  intro hu
  obtain ⟨x,hx,hb⟩ := approach hf hg h hl hm hu
  refine ⟨x*M,(allowed_iff F G hm _).mp ?_,?_⟩ <;>
    rw [mul_div_cancel_right₀ _ hm.ne']
  · exact hx
  exact hb.le

/-- Exact integer count minimizing the subdivisions for which (22) is at most ε,
when the same constant gap bound applies on the whole domain. -/
theorem least (hf : F.IsHermitian) (hg : G.IsHermitian) (hl : 0 < gap)
    (hd : gap ≤ ‖F-G‖) (he : 0 < ε) :
    IsLeast {m : ℕ | 0 < m ∧ ∃ t ∈ Timing.allowed F G m, objective F G m gap (t/m) ≤ ε}
      (⌊coefficient F G gap/ε⌋₊+1) := by
  have h := sub_ne_zero.mp (norm_pos_iff.mp (hl.trans_le hd))
  have hp := (div_pos (positive hf hg hl hd) he).le
  refine ⟨⟨Nat.succ_pos _,(feasible hf hg h hl (by positivity) he).mpr ?_⟩,?_⟩
  · exact (Nat.floor_lt hp).mp (Nat.lt_succ_self _)
  rintro m ⟨hm,ht⟩
  exact (Nat.floor_lt hp).mpr ((feasible hf hg h hl (by positivity) he).mp ht)

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
