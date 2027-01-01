/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.HammingSearch
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Energy
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A necessary resonance window from the complementary equation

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

namespace Decoration

variable {δ₀ D : ℝ} {i j : V}

/-- Norm and response of the unique complementary solution at a
fixed reference gap. -/
theorem solution_bounds (h : Prepared H s w z (17/18) ε) :
    ‖z‖ ≤ 18 ∧ |form H z| ≤ 18 := by
  have hl := (h.gap.inverse_bound h.normal).1
  have hu : ‖loss H z‖ ≤ 1 := by nlinarith [h.mass,sq_nonneg ε]
  have hb : ‖z‖ ≤ 18 := by linarith
  have ha := norm_inner_le_norm (𝕜 := ℂ) w z
  rw [h.energy_inner,Complex.norm_real,Real.norm_eq_abs,h.unit,one_mul] at ha
  exact ⟨hb,ha.trans hb⟩

/-- Action of the shifted search operator on the complementary solution. -/
theorem response (h : Prepared H s w z c ε) (a : ℝ) :
    op (shifted (plusOracle H a w) a) z =
      ((form H z-a:ℝ):ℂ) • w + ((a*ε:ℝ):ℂ) • s := by
  rw [shifted_eval,subtract_top,h.image,h.energy_inner,rest,
    Complex.ofReal_sub,Complex.ofReal_mul]
  module

/-- The shifted energy residual of the evolved initial state does not
depend on either the jumping rate or the time. -/
theorem residual (h : Prepared H s w z c ε) (a t : ℝ) :
    ‖op (shifted (plusOracle H a w) a) (walk (plusOracle H a w) t s)‖ = ε := by
  have hs : ⟪w,s⟫_ℂ = (ε:ℂ) := by rw [← inner_conj_symm,h.overlap,Complex.conj_ofReal]
  rw [conserved (oracle_hermitian h.gap.hermitian _ _),shifted_eval,
    subtract_top,loss,h.gap.top,sub_self,smul_zero,sub_zero,hs,scale_norm,h.unit,mul_one,
    abs_of_pos h.small.1]

/-- Test energy conservation against the complementary solution. The
bound holds at arbitrary signed rates and with no time restriction. -/
theorem detuning (h : Prepared H s w z c ε) (a t : ℝ) :
    |form H z-a| * ‖⟪w,walk (plusOracle H a w) t s⟫_ℂ‖ ≤ (‖z‖+|a|)*ε := by
  let v := walk (plusOracle H a w) t s
  let A := shifted (plusOracle H a w) a
  have hh := oracle_hermitian h.gap.hermitian a w
  have hv : ‖v‖ = 1 := (walk_norm hh t s).trans h.gap.unit
  have hi : ((form H z-a:ℝ):ℂ)*⟪w,v⟫_ℂ = ⟪z,op A v⟫_ℂ - ((a*ε:ℝ):ℂ)*⟪s,v⟫_ℂ := by
    rw [← test_hermitian (shifted_hermitian hh a),response h,inner_add_left,
      inner_smul_left,inner_smul_left,Complex.conj_ofReal,Complex.conj_ofReal,add_sub_cancel_right]
  have he := norm_inner_le_norm (𝕜 := ℂ) z (op A v)
  rw [show ‖op A v‖ = ε from residual h a t] at he
  have hs := norm_inner_le_norm (𝕜 := ℂ) s v
  rw [hv,h.gap.unit,mul_one] at hs
  change |form H z-a| * ‖⟪w,v⟫_ℂ‖ ≤ _
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,hi,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add he ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos h.small.1]
  exact mul_le_of_le_one_right (by have := h.small.1; positivity) hs

/-- Positive amplitude forces the multiplier into an interval
of order the initial overlap, uniformly even over unbounded rates. -/
theorem resonance_window (h : Prepared H s w z (17/18) ε) (he : ε ≤ δ/2)
    (ha : δ ≤ ‖⟪w,walk (plusOracle H a w) t s⟫_ℂ‖) :
    |form H z-a| * δ ≤ 72*ε := by
  have hp := h.small.1
  have ht := (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans (detuning h a t)
  obtain ⟨hz,hf⟩ := solution_bounds h
  have hu : |a| ≤ |form H z|+|form H z-a| := by
    simpa only [sub_sub_cancel] using abs_sub (form H z) (form H z-a)
  linarith [mul_le_mul_of_nonneg_right (show ‖z‖+|a| ≤ 36+|form H z-a| by linarith) hp.le,
    mul_le_mul_of_nonneg_left he (abs_nonneg (form H z-a))]

end Decoration

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
