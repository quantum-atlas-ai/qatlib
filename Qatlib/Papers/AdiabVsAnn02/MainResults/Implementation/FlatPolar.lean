/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatHalf
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Coexistence on opposite sides of the middle angle

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Filter Set
open scoped Topology ContDiff
variable {s t x y z r C θ φ : ℝ}

namespace Profiles



/-- Compactness gives a minimizer at every parameter. -/
theorem exists_best (C s : ℝ) : ∃ θ, best C s θ := by
  have he : Continuous (V C s) :=
    (continuity C).comp (continuous_const.prodMk continuous_id)
  obtain ⟨θ,hθ,h⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) π)).exists_isMinOn
    ⟨0,le_rfl,pi_pos.le⟩ he.continuousOn
  exact ⟨θ,hθ,fun _ hy => h hy⟩

/-- Parameters with a global minimum in a designated angular region. -/
def region (C : ℝ) (A : Set ℝ) :=
  {s | s ∈ Icc (start C) 1 ∧ ∃ θ ∈ A, best C s θ}

/-- Project the closed graph of all global minima, without selecting a
continuous branch across a transition. -/
theorem region_closed (C : ℝ) {A : Set ℝ} (hA : IsClosed A) :
    IsClosed (region C A) := by
  let K := Icc (start C) 1 ×ˢ Icc (0:ℝ) π
  let L := {p : ℝ × ℝ | p.2 ∈ A ∧ ∀ y ∈ Icc (0:ℝ) π, V C p.1 p.2 ≤ V C p.1 y}
  have hl : IsClosed L := by
    simp only [L,ofPred_and,ofPred_forall]
    apply (hA.preimage continuous_snd).inter
    exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_le (continuity C)
      ((continuity C).comp (continuous_fst.prodMk continuous_const))
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have eq : region C A = Prod.fst '' (K ∩ L) := by
    ext s
    constructor
    · rintro ⟨hs,θ,hθ,ht,he⟩
      exact ⟨(s,θ),⟨⟨hs,ht⟩,hθ,he⟩,rfl⟩
    · rintro ⟨⟨s,θ⟩,⟨⟨hs,ht⟩,hθ,he⟩,rfl⟩
      exact ⟨hs,θ,hθ,ht,he⟩
  rw [eq]
  exact ((hk.inter_right hl).image continuous_fst).isClosed

/-- Separated minimizing angles are interior, and the central angle has
strictly higher energy. -/
def wells (C s θ φ : ℝ) : Prop :=
  s ∈ Ioo (0:ℝ) 1 ∧ θ ∈ Ioo (0:ℝ) (π/2) ∧ φ ∈ Ioo (π/2) π ∧
  best C s θ ∧ best C s φ ∧ V C s θ < V C s (π/2)

/-- A genuine double well occurs for every positive normalization. -/
theorem coexist (hc : 0 < C) : ∃ s θ φ, wells C s θ φ := by
  let K := Icc (start C) 1
  have ht := (early hc).2.1.le
  have cover : K ⊆ region C (Iic (π/2)) ∪ region C (Ici (π/2)) := by
    intro s hs
    obtain ⟨θ,h⟩ := exists_best C s
    rcases le_total θ (π/2) with hx|hx
    · exact Or.inl ⟨hs,θ,hx,h⟩
    exact Or.inr ⟨hs,θ,hx,h⟩
  have hl : (K ∩ region C (Iic (π/2))).Nonempty := by
    obtain ⟨u,hu⟩ := exists_best C 1
    have he := terminal_angle hc hu
    exact ⟨1,right_mem_Icc.mpr ht,right_mem_Icc.mpr ht,u,show u ≤ π/2 by
      linarith [pi_pos],hu⟩
  have hr : (K ∩ region C (Ici (π/2))).Nonempty := by
    obtain ⟨u,hu⟩ := exists_best C (start C)
    exact ⟨start C,left_mem_Icc.mpr ht,left_mem_Icc.mpr ht,u,(on_right hc hu).le,hu⟩
  obtain ⟨s,hs,⟨_,θ,ha,hθ⟩,_,φ,hb,hφ⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc
    _ _ (region_closed C isClosed_Iic) (region_closed C isClosed_Ici) cover hl hr
  have h₀ := (early hc).1.trans_le hs.1
  change θ ≤ π/2 at ha
  change π/2 ≤ φ at hb
  have h₁ : s < 1 := hs.2.lt_of_ne fun e => by
    subst s
    linarith [terminal_angle hc hφ,pi_pos]
  refine ⟨s,θ,φ,⟨h₀,h₁⟩,⟨(inner h₁ hθ).1,ha.lt_of_ne ?_⟩,
    ⟨hb.lt_of_ne ?_,(inner h₁ hφ).2⟩,hθ,hφ,barrier hc h₀ hθ⟩
  · rintro rfl
    exact centre hc h₀ hθ
  · intro he
    rw [← he] at hφ
    exact centre hc h₀ hφ

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
