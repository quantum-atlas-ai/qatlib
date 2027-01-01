/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.UniformGap
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Openness of simplicity for the upper spectral edge

Exclude an orthogonal pair of maximizers by compactness of the two
unit spheres. This will permit extension past the start of a run
even with a diagonal initial Hamiltonian.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Nontrivial E]

variable (H : ℝ → (E →L[ℂ] E))

/-- Simplicity is an open condition along continuous finite-dimensional paths. -/
theorem simple_open (hc : Continuous H) : IsOpen {s | SimpleTop (H s)} := by
  have := FiniteDimensional.proper_rclike ℂ E
  let S := sphere (0 : E) 1
  let hS : CompactSpace (↥S) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let a := fun z : ℝ × (↥S) × (↥S) => peak (H z.1)
  let x := fun z : ℝ × (↥S) × (↥S) => z.2.1.val
  let y := fun z : ℝ × (↥S) × (↥S) => z.2.2.val
  have hx : Continuous x := continuous_subtype_val.comp continuous_snd.fst
  have hy : Continuous y := continuous_subtype_val.comp continuous_snd.snd
  have hf := energy_continuous.comp ((hc.comp continuous_fst).prodMk hx)
  have hg := energy_continuous.comp ((hc.comp continuous_fst).prodMk hy)
  have ha : Continuous a := peak_continuous.comp (hc.comp continuous_fst)
  let bad := {z | energy (H z.1) (x z) = a z} ∩
    {z | energy (H z.1) (y z) = a z} ∩ {z | ⟪x z,y z⟫_ℂ = 0}
  have hd : IsClosed bad := ((isClosed_eq hf ha).inter (isClosed_eq hg ha)).inter
    (isClosed_eq (hx.inner hy) continuous_const)
  have he : {s | SimpleTop (H s)} = (Prod.fst '' bad)ᶜ := by
    ext s
    constructor
    · intro h
      rintro ⟨⟨t,u,v⟩,⟨⟨hu,hv⟩,ho⟩,rfl⟩
      exact h u.val v.val (by simp [S])
        (by simp [S]) hu hv ho
    · intro h u v hu hv eu ev ho
      exact h ⟨(s,⟨u,by simpa [S] using hu⟩,⟨v,by simpa [S] using hv⟩),
        ⟨⟨eu,ev⟩,ho⟩,rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hd).isOpen_compl

/-- A compact simple segment can be enlarged on both ends by a
strictly positive common amount. -/
theorem extend_segment (hc : Continuous H) {a : ℝ} (ha : 0 < a)
    (hs : ∀ t ∈ Icc 0 a, SimpleTop (H t)) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc (-r) (a+r), SimpleTop (H t) := by
  have ho := simple_open H hc
  obtain ⟨b,hb,hl⟩ := Metric.isOpen_iff.mp ho 0 (hs 0 ⟨le_rfl,ha.le⟩)
  obtain ⟨c,hc',hr⟩ := Metric.isOpen_iff.mp ho a (hs a ⟨ha.le,le_rfl⟩)
  refine ⟨min b c / 2,by positivity,?_⟩
  rintro t ⟨ht,hu⟩
  rcases lt_or_ge t 0 with hn|hn
  · apply hl
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_neg hn]
    linarith [min_le_left b c]
  rcases le_or_gt t a with hm|hm
  · exact hs t ⟨hn,hm⟩
  · apply hr
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hm)]
    linarith [min_le_right b c]

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
