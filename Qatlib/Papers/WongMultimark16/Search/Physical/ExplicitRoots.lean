/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.SearchGap
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The signed root coefficient and the two source clocks

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {F : Finset V} {x y : EuclideanSpace ℂ V}
variable {n k : ℕ} {E γ : ℝ} {H : Matrix V V ℂ}

/-- The table uses the square root of the quotient of counts. -/
theorem last_time_eq (n k : ℕ) :
    lastTime n k = Real.pi/2 * Real.sqrt ((n:ℝ)/k) := by
  rw [lastTime,Real.sqrt_div (by positivity),ρ,div_eq_mul_inv (Real.sqrt _),mul_assoc]

/-- Physical coupling in the eigenvector denominator. -/
theorem coupling_denominator (n k : ℕ) (γ : ℝ) :
    (n:ℝ)*γ*lastCoupling n k = γ * Real.sqrt ((k:ℝ)*n) := by
  rw [lastCoupling,Real.sqrt_mul (by positivity)]
  calc
    _ = γ*Real.sqrt k*((n:ℝ)*ρ n) := by ring
    _ = _ := by rw [size_rho,mul_assoc]

/-- Translate either signed half-gap to the coefficient in front
of the uniform marked state. -/
theorem source_ratio (n k : ℕ) (γ ω : ℝ) :
    component (n*γ) (lastCoupling n k) ω =
      (1-n*γ+2*ω)/(2*γ*Real.sqrt ((k:ℝ)*n)) := by
  rw [component,coupling_denominator,bias]
  rw [show 1-n*γ+2*ω = 2*(ω-((n:ℝ)*γ-1)/2) by ring,
    mul_assoc (2:ℝ) γ,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

/-- Denominator in the normalized s,a basis, valid for either sign. -/
def relative (n k : ℕ) (γ d : ℝ) :=
  (1-(n:ℝ)*γ+d)/(2*γ*Real.sqrt ((k:ℝ)*n))

/-- Both signed eigenstate equations in a common notation. -/
theorem Binary.source_vectors (h : Binary H F x y E (n*γ) (lastCoupling n k))
    (hn : 0 < n) (hk : 0 < k) (hg : 0 < γ) :
    op H (x + (relative n k γ (gap n k γ):ℂ) • y) =
      ((E+bias (n*γ)-gap n k γ/2:ℝ):ℂ) • (x + (relative n k γ (gap n k γ):ℂ) • y) ∧
    op H (x + (relative n k γ (-gap n k γ):ℂ) • y) =
      ((E+bias (n*γ)+gap n k γ/2:ℝ):ℂ) • (x + (relative n k γ (-gap n k γ):ℂ) • y) := by
  have hb : 0 < (n:ℝ)*γ := by positivity
  have hc : 0 < lastCoupling n k := mul_pos (by positivity) (rho_pos hn)
  have hu := h.signed hb hc (frequency_sq hb _)
  have hv := h.signed hb hc (ω := -frequency (n*γ) (lastCoupling n k))
    (by rw [neg_sq,frequency_sq hb])
  rw [source_ratio,← gap_frequency hn k hg] at hu
  rw [source_ratio,mul_neg,← gap_frequency hn k hg,sub_neg_eq_add] at hv
  rw [show gap n k γ/2 = frequency (n*γ) (lastCoupling n k) by
    rw [gap_frequency hn k hg,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]]
  exact ⟨hu,hv⟩

end Qatlib.Papers.WongMultimark16.Search.Physical
