/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Annihilator
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Nonvanishing at the mark and simplicity of the low spectrum

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Spectrum

variable {n : ℕ} {v w : JohnsonVertex n 3} {γ x y a b : ℝ} {ψ φ : Vec n 3}

/-- A shifted adjacency factor may be tested on an arbitrary
eigenstate, including eigenstates outside the marked shells. -/
theorem dual_factor (h : op (links n 3) ψ = (y:ℂ) • ψ) (c : ℝ) (u : Vec n 3) :
    ⟪op (shifted (links n 3) c) u,ψ⟫_ℂ = ((y-c:ℝ):ℂ)*⟪u,ψ⟫_ℂ := by
  rw [test_hermitian (shifted_hermitian (links_hermitian n 3) c),shifted_eval,h,
    ← sub_smul,inner_smul_right,Complex.ofReal_sub]

/-- Above the first nontrivial adjacency level all coordinates agree. -/
theorem constant (hn : 6 ≤ n) (hy : 2*n-9 < y)
    (h : op (links n 3) ψ = (y:ℂ) • ψ) (v w : JohnsonVertex n 3) : ψ v = ψ w := by
  have he := congrArg (fun u => ⟪u,ψ⟫_ℂ) ((product hn v).trans (product hn w).symm)
  simp only [dual_factor h,ket_inner] at he
  have h₁ : ((y-(2*n-9):ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hy.ne')
  have h₂ : ((y-(n-7):ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    have : (6:ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have h₃ : ((y- -3:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    have : (6:ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  exact mul_left_cancel₀ h₃ (mul_left_cancel₀ h₂ (mul_left_cancel₀ h₁ he))

/-- Positive search rates whose unmarked nonuniform spectrum is above
the common cutoff. -/
def admissible (n : ℕ) (γ : ℝ) : Prop := 0 < γ ∧ γ*(2*n-9) < 5/6

/-- Any eigenstate below the cutoff is detected by the oracle. -/
theorem detect (hn : 6 ≤ n) (hr : admissible n γ) (hx : x < -5/6)
    (h : op (search w γ) ψ = (x:ℂ) • ψ) (hz : ψ w = 0) : ψ = 0 := by
  have hy : 2*n-9 < (-x)/γ := by
    rw [lt_div_iff₀ hr.1];nlinarith [hr.2]
  have ha : op (links n 3) ψ = (((-x)/γ:ℝ):ℂ) • ψ := by
    rw [search,map_sub,map_smul] at h
    change -(γ:ℂ) • op (links n 3) ψ - op (mark w) ψ = _ at h
    rw [mark_value,hz,zero_smul,sub_zero] at h
    have hg : (γ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    rw [Complex.ofReal_div,Complex.ofReal_neg,show -(x:ℂ)/(γ:ℂ) =
      (-(γ:ℂ))⁻¹ * (x:ℂ) by ring,mul_smul,← h,inv_smul_smul₀ (neg_ne_zero.mpr hg)]
  ext v
  exact (constant hn hy ha v w).trans hz

/-- The marked coordinate determines the vector within each low-energy
eigenspace, so the eigenvalue is simple. -/
theorem simple (hn : 6 ≤ n) (hr : admissible n γ) (hx : x < -5/6)
    (hψ : op (search w γ) ψ = (x:ℂ) • ψ) (hφ : op (search w γ) φ = (x:ℂ) • φ)
    (hne : φ ≠ 0) : ∃ c : ℂ, ψ = c • φ := by
  have hz : φ w ≠ 0 := fun h => hne (detect hn hr hx hφ h)
  let c := ψ w / φ w
  refine ⟨c,sub_eq_zero.mp (detect (w := w) hn hr hx ?_ ?_)⟩
  · rw [map_sub,map_smul,hψ,hφ,smul_sub,smul_comm]
  · unfold c
    rw [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hz,sub_self]

end Spectrum

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
