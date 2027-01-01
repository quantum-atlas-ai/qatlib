/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.LocalPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All-time bounds for transfer between detuned trial vectors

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

/-- Transfer the generator through the propagator and across the inner
product. This identity is exact at every real time. -/
theorem energy_difference (hh : H.IsHermitian) (x y : EuclideanSpace ℂ V) (a b t : ℝ) :
    ((a-b:ℝ):ℂ)*⟪x,walk H t y⟫_ℂ =
      ⟪x,walk H t (op (shifted H b) y)⟫_ℂ -
        ⟪op (shifted H a) x,walk H t y⟫_ℂ := by
  rw [shifted_eval,shifted_eval,map_sub,map_smul,inner_sub_right,inner_sub_left,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,test_hermitian hh,commute_walk,
    Complex.ofReal_sub]
  ring

/-- Detuning times the matrix element is at most the two weighted
energy errors. No time factor is lost in this estimate. -/
theorem detuned_weight (hh : H.IsHermitian)
    (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2)
    (he : ‖op (shifted H a) x‖ ≤ η) (hf : ‖op (shifted H b) y‖ ≤ η) (t : ℝ) :
    |a-b| * ‖⟪x,walk H t y⟫_ℂ‖ ≤ 4*η := by
  have hu : 0 ≤ η := (norm_nonneg _).trans he
  have h₀ := norm_inner_le_norm (𝕜 := ℂ) x (walk H t (op (shifted H b) y))
  have h₁ := norm_inner_le_norm (𝕜 := ℂ) (op (shifted H a) x) (walk H t y)
  rw [walk_norm hh] at h₀ h₁
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,energy_difference hh]
  refine (norm_sub_le _ _).trans ?_
  have hs := h₀.trans (mul_le_mul hx hf (norm_nonneg _) (by norm_num))
  have ht := h₁.trans (mul_le_mul he hy (norm_nonneg _) hu)
  linarith

/-- Restore the intended input and output states with no growth in time. -/
theorem restore_amplitude (hh : H.IsHermitian) (hv : ‖v‖ = 1)
    (hx : ‖x‖ ≤ 2) (hu : ‖x-u‖ ≤ ε) (hy : ‖y-v‖ ≤ ε) (t : ℝ) :
    ‖⟪u,walk H t v⟫_ℂ‖ ≤ 3*ε+‖⟪x,walk H t y⟫_ℂ‖ := by
  have hr := norm_inner_le_norm (𝕜 := ℂ) (u-x) (walk H t v)
  rw [inner_sub_left,walk_norm hh,hv,mul_one,norm_sub_rev u x] at hr
  have hs := norm_inner_le_norm (𝕜 := ℂ) x (walk H t (v-y))
  rw [walk_norm hh,norm_sub_rev v y,map_sub,inner_sub_right] at hs
  have ht := norm_le_norm_sub_add ⟪u,walk H t v⟫_ℂ ⟪x,walk H t v⟫_ℂ
  have hw := norm_le_norm_sub_add ⟪x,walk H t v⟫_ℂ ⟪x,walk H t y⟫_ℂ
  linarith [mul_le_mul hx hy (norm_nonneg _) (by norm_num)]

/-- All-time physical transmission between two approximate eigenstates,
including the errors in preparing and detecting the states. -/
theorem Quasimode.detuned (hu : Quasimode H u a ε η) (hv : Quasimode H v b ε η)
    (hh : H.IsHermitian) (he : ε ≤ 1) (hd : 0 < δ) (ha : δ ≤ |a-b|) (t : ℝ) :
    ‖⟪u,walk H t v⟫_ℂ‖ ≤ 3*ε+4*η/δ := by
  obtain ⟨h₀,x,hx,hs⟩ := hu
  obtain ⟨h₁,y,hy,hr⟩ := hv
  have hx' : ‖x‖ ≤ 2 := by linarith [norm_le_norm_sub_add x u]
  have hy' : ‖y‖ ≤ 2 := by linarith [norm_le_norm_sub_add y v]
  refine (restore_amplitude hh h₁ hx' hx hy t).trans (add_le_add_right ?_ _)
  rw [le_div_iff₀ hd,mul_comm]
  exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
    (detuned_weight hh hx' hy' hs hr t)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
