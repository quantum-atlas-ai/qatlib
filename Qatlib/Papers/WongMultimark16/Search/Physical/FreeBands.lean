/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.ActiveSpace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Where the unmarked spectrum leaves room for the two search directions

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

variable {e η : ℝ}

/-- Translate the unmarked physical generator to the ordinary
simplex Laplacian of the connectivity analysis. -/
theorem free_to_laplacian (hg : 0 < γ) (hx : op (hopping m γ) x = (e:ℂ) • x) :
    op (laplacian m) x = (((e+m*γ)/γ:ℝ):ℂ) • x := by
  have he : (-(γ:ℂ)) • op (adjacency m) x = (e:ℂ) • x := by
    rw [hopping,map_smul] at hx
    exact hx
  have ht : op (laplacian m) x = (m:ℂ) • x - op (adjacency m) x := by
    rw [laplacian,map_sub,map_smul,map_one]
    rfl
  apply smul_right_injective (Vec m) (by exact_mod_cast hg.ne' : (γ:ℂ) ≠ 0)
  have hz : (γ:ℂ)*(((e+m*γ)/γ:ℝ):ℂ) = ((e+m*γ:ℝ):ℂ) := by
    rw [← Complex.ofReal_mul,mul_div_cancel₀ _ hg.ne']
  dsimp only
  rw [ht,← mul_smul (γ:ℂ) _ x,hz]
  push_cast
  linear_combination (norm := module) he

/-- The only possible free shifts below Mγ are zero and γ. -/
theorem free_levels (hg : 0 < γ) (hx : Level (hopping m γ) e) :
    e + m*γ = 0 ∨ e + m*γ = γ ∨ m*γ ≤ e + m*γ := by
  obtain ⟨v,hv,he⟩ := hx
  have hw : weighted (laplacian m) (fun _ => 1) ((e+m*γ)/γ) v.ofLp := by
    intro i
    rw [← at_vertex,free_to_laplacian hg he,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_one,mul_one]
  have hn : v.ofLp ≠ 0 := by
    intro ho
    have hh : v = 0 := by ext1 i; exact congrFun ho i
    simp [hh] at hv
  by_cases h₀ : e + m*γ = 0
  · exact Or.inl h₀
  right
  rcases classify hw hn (div_ne_zero h₀ hg.ne') with h|h|h|h
  · exact Or.inl ((div_eq_one_iff_eq hg.ne').mp h)
  all_goals right; rw [div_eq_iff hg.ne'] at h; linarith

/-- Both narrow intervals stay away from the free spectrum, whether
the coupling lies below or above the energy of the free slow modes. -/
theorem free_distance (hm : 0 < m) (hg : 0 < γ) (hd : 0 < δ)
    (ht : η ≤ δ/4) (hb : 2*δ ≤ γ ∨ (2*γ ≤ δ ∧ 2*δ ≤ m*γ))
    (he : Level (hopping m γ) e) :
    η < |e-(-(m*γ)-δ)| ∧ η < |e-(-(m*γ)+δ)| := by
  have hs : γ ≤ m*γ := le_mul_of_one_le_left hg.le (by exact_mod_cast hm)
  have hu := free_levels hg he
  constructor
  · refine lt_of_lt_of_le ?_ (le_abs_self _)
    rcases hu with h|h|h <;> linarith
  rcases hb with hb|⟨hb,hc⟩ <;> rcases hu with h|h|h
  all_goals rw [lt_abs]; first | left; linarith | right; linarith

end Qatlib.Papers.WongMultimark16.Search.Physical
