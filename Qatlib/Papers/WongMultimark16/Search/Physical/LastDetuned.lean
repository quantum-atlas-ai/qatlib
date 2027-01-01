/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Readout
public import Qatlib.Papers.WongMultimark16.Search.Physical.FinalPulse
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Resolving the final-stage detuning before taking the limit

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- Relative detuning at the second resonance. -/
def lastRatio (m k : ℕ) (γ : ℝ) :=
  Real.sqrt m * ((m:ℝ)*γ-1) * ρ k / 2

/-- Residual left after retaining the diagonal energy difference. -/
def lastResidual (m k : ℕ) (γ : ℝ) := 2*|γ| + |(m:ℝ)*γ-1| * lastCoupling m k

/-- The diagonal difference in the normalized model is exactly Mγ−1. -/
theorem last_diag (hm : 0 < m) (hk : 0 < k) (γ : ℝ) :
    2 * lastCoupling m k * lastRatio m k γ = (m:ℝ)*γ-1 := by
  unfold lastRatio lastCoupling
  calc
    _ = (Real.sqrt m * ρ m)*(Real.sqrt k * ρ k)*((m:ℝ)*γ-1) := by ring
    _ = _ := by rw [sqrt_rho hm,sqrt_rho hk,one_mul,one_mul]

/-- Marked projection of the input to the final pulse. -/
theorem Layout.projection (h : Layout R F k) (hk : 0 < k) :
    op (oracle F) (uniform (rows R)) = (lastCoupling m k:ℂ) • uniform F := by
  rw [uniform,map_smul,included h.subset,uniform,← mul_smul,← Complex.ofReal_mul,
    h.last_ratio hk]

/-- All layouts with k marks per active row obey the same detuned
two-mode estimates. -/
theorem Layout.detuned_last (h : Layout R F k) (hm : 0 < m) (hp : 0 < R.card)
    (hk : 0 < k) (γ : ℝ) :
    Detuned (generator F γ) (-(m*γ)) (lastCoupling m k) (lastRatio m k γ)
      (lastResidual m k γ) (uniform (rows R)) (uniform F) := by
  have hc : 0 ≤ lastCoupling m k := mul_nonneg (Real.sqrt_nonneg _) (rho_pos hm).le
  obtain ⟨hr,hb⟩ := row_norms hm hp
  obtain ⟨hf,hf'⟩ := h.mark_norms hk hp
  unfold Detuned lastResidual
  rw [← shifted_eq,← shifted_eq,h.last_rows hk,h.last_marks hm,last_diag hm hk]
  constructor
  · exact (scaled_difference hr.le hb.le _).trans (le_add_of_nonneg_right (by positivity))
  · rw [smul_sub (((m:ℝ)*γ-1:ℝ):ℂ),← add_sub_assoc,add_sub_right_comm,
      add_sub_cancel_right]
    refine (norm_sub_le _ _).trans (add_le_add (scaled_difference hf.le hf'.le _) ?_)
    rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg hc,hr,mul_one]

/-- Time-uniform ceiling for the marked probability near the final resonance. -/
theorem Layout.last_ceiling (h : Layout R F k) (hm : 0 < m) (hp : 0 < R.card)
    (hk : 0 < k) (γ : ℝ) (ht : 0 ≤ t) :
    chance F (walk (generator F γ) t (uniform (rows R))) ≤
      share (lastRatio m k γ) + (2*lastCoupling m k + 3*t*lastResidual m k γ) := by
  have hr := (row_norms hm hp).1
  have hf := (h.mark_norms hk hp).1
  apply (h.detuned_last hm hp hk γ).chance_le_share (generator_hermitian _ _) ht hr hf
  have hc : 0 ≤ lastCoupling m k := mul_nonneg (Real.sqrt_nonneg _) (rho_pos hm).le
  rw [h.projection hk,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,hf,mul_one]

end Qatlib.Papers.WongMultimark16.Search.Physical
