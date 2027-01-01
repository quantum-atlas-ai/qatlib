/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Signs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Locating both q=3 wells without assuming that any stationary point is a minimum
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}
variable {p d z α β r : ℝ}

private theorem bracket (hs : 0 < u) (ht : v < 1) (h : u < v)
    (hl : V₁ 3 s u < 0 ∧ 0 < V₁ 3 s v ∨ 0 < V₁ 3 s u ∧ V₁ 3 s v < 0) :
    ∃ p ∈ Set.Ioo u v, p ∈ Set.Ioo (0:ℝ) 1 ∧ V₁ 3 s p = 0 := by
  have he : Set.Icc u v ⊆ Set.Ioo (0:ℝ) 1 :=
    fun _ hu => ⟨hs.trans_le hu.1,hu.2.trans_lt ht⟩
  have hc : ContinuousOn (V₁ 3 s) (Set.Icc u v) :=
    fun _ hp => (V₂_eq 3 s (he hp)).continuousAt.continuousWithinAt
  have hh : ∃ p ∈ Set.Icc u v, V₁ 3 s p = 0 := by
    rcases hl with h'|h'
    · exact intermediate_value_Icc h.le hc ⟨h'.1.le,h'.2.le⟩
    exact intermediate_value_Icc' h.le hc ⟨h'.2.le,h'.1.le⟩
  obtain ⟨p,hp,hz⟩ := hh
  refine ⟨p,⟨hp.1.lt_of_ne ?_,hp.2.lt_of_ne ?_⟩,he hp,hz⟩
  · rintro rfl
    exact hl.elim (fun h => h.1.ne hz) (fun h => h.1.ne' hz)
  rintro rfl
  exact hl.elim (fun h => h.2.ne' hz) (fun h => h.2.ne hz)

/-- The two locations entering Eq. (26) at q=3 belong to these rational intervals. -/
theorem well_bounds (h : Wells 3 s θ φ) :
    weight θ ∈ Set.Ioo (59/1000:ℝ) (6/100) ∧ weight φ ∈ Set.Ioo (7/10:ℝ) (701/1000) := by
  have hs : Window s := rounded h.crossing
  obtain ⟨l,hl,h₁,h₁'⟩ := bracket (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨left_start hs,left_end hs⟩)
  obtain ⟨m,hm,h₂,h₂'⟩ := bracket (by norm_num) (by norm_num) (by norm_num)
    (Or.inr ⟨left_end hs,right_start hs⟩)
  obtain ⟨r,hr,h₃,h₃'⟩ := bracket (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨right_start hs,right_end hs⟩)
  have hlm := hl.2.trans hm.1
  have hmr := hm.2.trans hr.1
  obtain ⟨ha,hb,hab⟩ := locations h
  have h₄ := h.2.2.2.1.scaled
  have h₅ := h.2.2.2.2.scaled
  have hu : V₁ 3 s (weight θ) = 0 := stationary ha h₄
  have hv : V₁ 3 s (weight φ) = 0 := stationary hb h₅
  obtain ⟨c,hc,hc',hz⟩ := between_equal (V₁_eq 3 s) ha hb hab (h₄.value.symm.trans h₅.value)
  have e₁ : weight θ = l := by
    rcases lt_trichotomy (weight θ) l with hu'|hu'|hu'
    · exact (no_four 3 h.1.2 ha h₁ h₂ h₃ hu' hlm hmr hu h₁' h₂' h₃').elim
    · exact hu'
    exact (no_four 3 h.1.2 h₁ ha hc' hb hu' hc.1 hc.2 h₁' hu hz hv).elim
  have e₂ : weight φ = r := by
    rcases lt_trichotomy (weight φ) r with hv'|hv'|hv'
    · exact (no_four 3 h.1.2 ha hc' hb h₃ hc.1 hc.2 hv' hu hz hv h₃').elim
    · exact hv'
    exact (no_four 3 h.1.2 h₁ h₂ h₃ hb hlm hmr hv' h₁' h₂' h₃' hv).elim
  rw [e₁,e₂]
  exact ⟨hl,hr⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
