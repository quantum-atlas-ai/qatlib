/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialModulus
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The true lower envelope for a common gap bound over the entire short-step interval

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


/-- The radius condition has slack at the endpoint excluded by the paper. -/
theorem edge_radius (h : F ≠ G) :
    0 < Timing.edge F G 1 ∧ radius F G * Timing.edge F G 1 < 1/4 := by
  have ht := Timing.rate_pos h
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [Timing.edge]
  refine ⟨by positivity,?_⟩
  field_simp
  unfold radius Timing.rate
  linarith

/-- Unit-depth cost at the excluded endpoint. The expression is defined even if a
hypothetical common gap lower bound only holds on the open interval. -/
def coefficient (F G : Matrix (Fin D) (Fin D) ℂ) (gap : ℝ) :=
  objective F G 1 gap (Timing.edge F G 1)

/-- Exact subdivision scaling at all durations, including at the endpoint. -/
theorem cost_ratio (F G : Matrix (Fin D) (Fin D) ℂ) (hm : 0 < M) (gap y : ℝ) :
    objective F G M gap y = objective F G 1 gap y/M := by
  rw [eq_div_iff hm.ne',mul_comm _ M,scaled F G hm,← scaled F G one_pos,one_mul]

/-- The strict lower bound for every admissible time uses the actual endpoint value. -/
theorem not_attained (hf : F.IsHermitian) (hg : G.IsHermitian) (h : F ≠ G)
    (hl : 0 < gap) (hm : 0 < M) (hx : x ∈ Timing.allowed F G 1) :
    coefficient F G gap/M < objective F G M gap x := by
  rw [Timing.interval h] at hx
  rw [coefficient,← cost_ratio F G hm]
  have hd := decrease hf hg hx.1 hx.2 (edge_radius h).2 hl hm
  have hp := gain_pos hx.1 hx.2
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  exact sub_pos.mp (lt_of_lt_of_le (by positivity) hd)

/-- For each larger tolerance, a positive time within the admissible interval
achieves a strictly smaller value. This formula only uses the upper modulus. -/
theorem approach (hf : F.IsHermitian) (hg : G.IsHermitian) (h : F ≠ G)
    (hl : 0 < gap) (hm : 0 < M) (he : coefficient F G gap/M < ε) :
    ∃ x ∈ Timing.allowed F G 1, objective F G M gap x < ε := by
  let y := Timing.edge F G 1
  have hy : 0 < y := (edge_radius h).1
  have hp : 0 < modulus F G M gap := by
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    unfold modulus allowance
    positivity
  let δ := (ε-coefficient F G gap/M)/(2*modulus F G M gap)
  have hd : 0 < δ := div_pos (sub_pos.mpr he) (by positivity)
  let x := 1/(1/y+δ)
  have hx : 0 < x := by unfold x; positivity
  have hxy : x < y := by
    rw [show x=1/(1/y+δ) by rfl,div_lt_iff₀ (by positivity),mul_add,mul_one_div,
      div_self hy.ne']
    linarith only [mul_pos hy hd]
  have hh : gain x y = δ := by rw [gain,show x=1/(1/y+δ) by rfl,one_div_one_div,add_sub_cancel_left]
  have hb := increase hf hg hx hxy (edge_radius h).2 hl hm
  have ht : modulus F G M gap * δ = (ε-coefficient F G gap/M)/2 := by
    unfold δ
    field_simp
  have hv : objective F G M gap y = coefficient F G gap/M := cost_ratio F G hm gap _
  rw [hh,ht,hv] at hb
  rw [Timing.interval h]
  exact ⟨x,⟨hx,hxy⟩,by linarith only [hb,he]⟩

/-- This common-gap version of (41) has a finite exact infimum and no argmin
over the strict time interval in Proposition 1. -/
theorem infimum (hf : F.IsHermitian) (hg : G.IsHermitian) (h : F ≠ G)
    (hl : 0 < gap) (hm : 0 < M) :
    IsGLB (objective F G M gap '' Timing.allowed F G 1) (coefficient F G gap/M) ∧
    coefficient F G gap/M ∉ objective F G M gap '' Timing.allowed F G 1 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (not_attained hf hg h hl hm hx).le
  · intro z hz
    by_contra! he
    obtain ⟨x,hx,hb⟩ := approach hf hg h hl hm he
    exact hb.not_ge (hz (mem_image_of_mem _ hx))
  rintro ⟨x,hx,he⟩
  exact (not_attained hf hg h hl hm hx).ne he.symm

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
