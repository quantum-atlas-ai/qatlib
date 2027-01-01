/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.Window
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.LowerPoint
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.UpperPoint
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Certified finite spectral brackets at the two quoted locations

The calculation uses the full 849-dimensional symmetric sector for the
848-bit cost of Eq. (32), with transverse field coefficient d=1.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia

open Set

namespace Numeric

/-- Unshifted ground and first excited energies at the comparison point. -/
theorem left_levels :
    Bracket 848 0.3660 114.2932928 114.2932929 114.3385888 114.3385889 := by
  have h := of_tests (n := 848) (a := 3660000) (b := 10000000) (e := 2285865856)
    (f := 2285865858) (g := 2286771776) (j := 2286771778) (by decide) (by decide)
    ⟨295,by decide⟩ ⟨212,by decide⟩ ⟨212,by decide⟩ ⟨296,by decide⟩ (by decide)
    left_low left_first left_second left_high
  norm_num at h ⊢
  exact h

/-- Unshifted ground and first excited energies at the displayed point. -/
theorem right_levels :
    Bracket 848 0.3675 114.4963500 114.4963501 114.5988341 114.5988342 := by
  have h := of_tests (n := 848) (a := 3675000) (b := 10000000) (e := 2289927000)
    (f := 2289927002) (g := 2291976682) (j := 2291976684) (by decide) (by decide)
    ⟨291,by decide⟩ ⟨210,by decide⟩ ⟨210,by decide⟩ ⟨296,by decide⟩ (by decide)
    right_low right_first right_second right_high
  norm_num at h ⊢
  exact h

/-- Strict bounds on the two ordered gaps in the physical energy scale. -/
theorem pointwise :
    spikeFieldGap 848 1 0.3660 ∈ Ioo (0.0452959:ℝ) 0.0452961 ∧
    spikeFieldGap 848 1 0.3675 ∈ Ioo (0.1024840:ℝ) 0.1024842 := by
  obtain ⟨h₁,h₂⟩ := left_levels.gap (by decide)
  obtain ⟨h₃,h₄⟩ := right_levels.gap (by decide)
  exact ⟨⟨by linarith only [h₁],by linarith only [h₂]⟩,
    ⟨by linarith only [h₃],by linarith only [h₄]⟩⟩

/-- Uniform separation on the closed interval containing every input
that rounds to the reported four-place location. -/
theorem window {s : ℝ} (hs : s ∈ Icc (0.36745:ℝ) 0.36755) :
    0.07 < spikeFieldGap 848 1 s := by
  have h := right_levels.nearby (s := s) (r := 0.99986) (R := 1.00014) (by decide)
    (by norm_num) (by norm_num) (by linarith only [hs.2]) (by linarith only [hs.1])
    (by linarith only [hs.1]) (by linarith only [hs.2])
  linarith only [h]

end Numeric

end Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia
