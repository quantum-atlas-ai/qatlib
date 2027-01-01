/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Binary
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact roots and eigenvectors of the two-dimensional search plane

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {F : Finset V} {x y u v : EuclideanSpace ℂ V}
variable {a b c d q E t γ δ ε : ℝ} {H : Matrix V V ℂ} {T : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}
variable {β r ω : ℝ}


/-- The relative marked amplitude in the paper's choice of eigenvector. -/
def component (β c ω : ℝ) := (ω-bias β)/(β*c)

/-- The two scalar identities for both choices of the signed half-gap. -/
theorem root_identities (hb : 0 < β) (hc : 0 < c)
    (hw : ω^2 = (bias β)^2 + β*c^2) :
    β*c*component β c ω = ω-bias β ∧ (bias β+ω)*component β c ω = c := by
  rw [component]
  constructor
  · exact mul_div_cancel₀ _ (by positivity)
  rw [← mul_div_assoc,div_eq_iff (by positivity)]
  linear_combination hw

/-- Neither sum can vanish when some vertices are not marked. -/
theorem Binary.nonzero (h : Binary H F x y E β c) (hc : 0 < c) (ht : c < 1) (z : ℂ) :
    x + z • y ≠ 0 := by
  intro he
  obtain ⟨_,_,hi,ho,hx,hy⟩ := h
  have hu : op (oracle F) x = x := by
    rw [eq_neg_of_add_eq_zero_left he,map_neg,map_smul,ho]
  rw [hu] at hi
  have hn := congrArg norm hi
  rw [hx,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,hy,mul_one] at hn
  exact ht.ne hn.symm

/-- An exact eigenvector in the s,a coordinates for either sign. -/
theorem Binary.signed (h : Binary H F x y E β c) (hb : 0 < β) (hc : 0 < c)
    (hw : ω^2 = (bias β)^2 + β*c^2) :
    op H (x + (component β c ω:ℂ) • y) =
      ((E+bias β-ω:ℝ):ℂ) • (x + (component β c ω:ℂ) • y) := by
  obtain ⟨h₁,h₂⟩ := root_identities hb hc hw
  have hx : (E:ℂ)-component β c ω*((β*c:ℝ):ℂ) = ((E+bias β-ω:ℝ):ℂ) := by
    exact_mod_cast (show E-component β c ω*(β*c) = E+bias β-ω by linarith)
  have hy : (component β c ω:ℂ)*((E+β-1:ℝ):ℂ)-c =
      ((E+bias β-ω:ℝ):ℂ)*component β c ω := by
    have hreal : component β c ω*(E+β-1)-c = (E+bias β-ω)*component β c ω := by
      have ht : 2*bias β = β-1 := by unfold bias; ring
      linear_combination h₂ - component β c ω * ht
    exact_mod_cast hreal
  rw [map_add,map_smul,h.1,h.2.1]
  linear_combination (norm := module) (congrArg (fun z : ℂ => z • x) hx) +
    (congrArg (fun z : ℂ => z • y) hy)

/-- A nonzero eigenvector can be normalized without changing the energy. -/
theorem to_level (hx : x ≠ 0) (he : op H x = (E:ℂ) • x) : Level H E := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine ⟨((‖x‖:ℂ)⁻¹) • x,?_,?_⟩
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,
      inv_mul_cancel₀ hn.ne']
  rw [map_smul,he,smul_comm]

/-- Exact distinct energy levels and splitting whenever both classes occur. -/
theorem Binary.levels (h : Binary H F x y E β c) (hb : 0 < β) (hc : 0 < c) (ht : c < 1) :
    Level H (E+bias β-frequency β c) ∧ Level H (E+bias β+frequency β c) ∧
    (E+bias β+frequency β c) - (E+bias β-frequency β c) = 2*frequency β c := by
  refine ⟨to_level (h.nonzero hc ht _) (h.signed hb hc (frequency_sq hb c)),?_,by ring⟩
  rw [← sub_neg_eq_add]
  exact to_level (h.nonzero hc ht _) (h.signed hb hc (by rw [neg_sq,frequency_sq hb]))

end Qatlib.Papers.WongMultimark16.Search.Physical
