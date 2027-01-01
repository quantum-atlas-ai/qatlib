/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Spectral
public import Qatlib.Papers.SwitchAdiab12.MainResults.SpectralPoint
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Compactness turns simple upper eigenstates into a uniform gap

Use pairs of orthogonal unit vectors. The compact comparison set may
be empty, for instance when the register is one-dimensional.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Nontrivial E]

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral

variable (H : ℝ → (E →L[ℂ] E)) {K : Set ℝ}

/-- A common energy deficit for every unit ket orthogonal to a
maximizer, uniform on a compact simple part of a continuous path. -/
theorem uniform_drop (hc : Continuous H) (hk : IsCompact K)
    (ht : ∀ t ∈ K, SimpleTop (H t)) :
    ∃ g : ℝ, 0 < g ∧ ∀ t ∈ K, ∀ x y : E,
      ‖x‖ = 1 → ‖y‖ = 1 → energy (H t) x = peak (H t) → ⟪x,y⟫_ℂ = 0 →
        g ≤ peak (H t) - energy (H t) y := by
  have := FiniteDimensional.proper_rclike ℂ E
  let S := sphere (0 : E) 1
  let a := fun z : ℝ × E × E => peak (H z.1)
  let f := fun z : ℝ × E × E => energy (H z.1) z.2.1
  let b := fun z : ℝ × E × E => energy (H z.1) z.2.2
  let Y := (K ×ˢ S ×ˢ S) ∩ {z | f z = a z} ∩
    {z : ℝ × E × E | ⟪z.2.1,z.2.2⟫_ℂ = 0}
  have ha : Continuous a := peak_continuous.comp (hc.comp continuous_fst)
  have hf : Continuous f := energy_continuous.comp
    ((hc.comp continuous_fst).prodMk continuous_snd.fst)
  have hb : Continuous b := energy_continuous.comp
    ((hc.comp continuous_fst).prodMk continuous_snd.snd)
  have hs : IsCompact S := isCompact_sphere _ _
  have hy : IsCompact Y := ((hk.prod (hs.prod hs)).inter_right
    (isClosed_eq hf ha)).inter_right
      (isClosed_eq (continuous_snd.fst.inner continuous_snd.snd) continuous_const)
  obtain ⟨g,hg,hd⟩ : ∃ g : ℝ, 0 < g ∧ ∀ z ∈ Y, g ≤ a z - b z := by
    rcases Y.eq_empty_or_nonempty with h | h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨z,hz,hmin⟩ := hy.exists_isMinOn h (ha.sub hb).continuousOn
    have hx : ‖z.2.1‖ = 1 := by simpa [S] using hz.1.1.2.1
    have hw : ‖z.2.2‖ = 1 := by simpa [S] using hz.1.1.2.2
    have hn : energy (H z.1) z.2.2 ≠ peak (H z.1) :=
      fun he => ht _ hz.1.1.1 _ _ hx hw hz.1.2 he hz.2
    exact ⟨a z - b z,sub_pos.mpr (lt_of_le_of_ne (energy_le _ hw) hn),fun _ hy => hmin hy⟩
  refine ⟨g,hg,?_⟩
  intro t h x y hx hy he ho
  exact hd (t,x,y) ⟨⟨⟨h,by simpa [S] using hx,by simpa [S] using hy⟩,he⟩,ho⟩

/-- No uniform gap hypothesis is needed on a compact interval with
simple maximal eigenvalue at every point. -/
theorem uniform_gap [CompleteSpace E] (hc : Continuous H) (hk : IsCompact K)
    (hh : ∀ t ∈ K, IsSelfAdjoint (H t)) (ht : ∀ t ∈ K, SimpleTop (H t)) :
    ∃ g : ℝ, 0 < g ∧ ∀ t ∈ K, Isolated (H t) (peak (H t)) g := by
  obtain ⟨g,hg,hd⟩ := uniform_drop H hc hk ht
  refine ⟨g,hg,fun t h => ⟨hh t h,(peak_top (hh t h)).1,hg,?_⟩⟩
  intro r hr hn
  obtain ⟨x,hx,he⟩ := peak_witness (H t)
  obtain ⟨y,hy,ha⟩ := spectrum_unit hr
  have ho := orthogonal_of_ne (hh t h) (peak_eigen (hh t h) hx he) ha (Ne.symm hn)
  have hb := hd t h x y hx hy he ho
  rw [energy_eq hy ha] at hb
  exact hb.trans (by rw [abs_sub_comm];exact le_abs_self _)

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
