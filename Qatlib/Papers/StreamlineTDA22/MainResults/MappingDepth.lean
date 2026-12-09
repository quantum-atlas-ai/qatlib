/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StreamlineTDA22.MainResults.DepthCompose
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Persistent Betti estimation depth in the two encodings

[StreamlineTDA22], Appendix D.1 combines the direct membership-oracle depth,
the two boundary filters and their overlap filter. The direct encoding has boundary scale `√N`, while the compact encoding
in Appendix D.2 has boundary scale `√(N k)`.
-/

set_option autoImplicit false

namespace Qatlib.Papers.StreamlineTDA22.MainResults

private theorem scaled_depth (schedule : SerialDepth) (N k : ℕ)
    {s B Δ g₁ g₂ h L M W : ℝ}
    (hs : 0 < s) (hsD : s ≤ (N.choose (k + 1) : ℝ)) (hB : 0 ≤ B) (hΔ : 0 < Δ)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hh : 0 < h) (hL : 0 ≤ L) (hW : 0 ≤ W)
    (hfactor : 1 ≤ (W * L) / (min g₁ g₂ * Real.sqrt h))
    (hi : (schedule.iterations : ℝ) ≤ Real.sqrt (s * B) / (Δ / 8))
    (hp : (schedule.preparation : ℝ) ≤ Real.sqrt ((N.choose (k + 1) : ℝ) / s))
    (hf : (schedule.filtering : ℝ) ≤
      (W * L) / (min g₁ g₂ * Real.sqrt h))
    (hlocal : (schedule.preparationDepth : ℝ) + (schedule.filteringDepth : ℝ) ≤ (N : ℝ) * M) :
    (schedule.total : ℝ) ≤
      8 * (M * L) * ((N : ℝ) * W) *
        Real.sqrt ((N.choose (k + 1) : ℝ) * B) / (Δ * Real.sqrt h * min g₁ g₂) := by
  have hg : 0 < min g₁ g₂ := lt_min hg₁ hg₂
  have hsqrt : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  let α := W * L
  have hα : 0 ≤ α := mul_nonneg hW hL
  have hscale : 0 ≤
      Real.sqrt ((N.choose (k + 1) : ℝ) * B) / (Δ / 8) * (α / (min g₁ g₂ * Real.sqrt h)) :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by positivity)) (zero_le_one.trans hfactor)
  calc
    (schedule.total : ℝ) ≤
        (Real.sqrt ((N.choose (k + 1) : ℝ) * B) / (Δ / 8)) *
          (α / (min g₁ g₂ * Real.sqrt h)) *
          ((schedule.preparationDepth : ℝ) + (schedule.filteringDepth : ℝ)) :=
      dense_depth_bound schedule hs hsD hB (by positivity) hα hg hh hfactor hi hp hf
    _ ≤ (Real.sqrt ((N.choose (k + 1) : ℝ) * B) / (Δ / 8)) *
          (α / (min g₁ g₂ * Real.sqrt h)) * ((N : ℝ) * M) :=
      mul_le_mul_of_nonneg_left hlocal hscale
    _ = _ := by
      dsimp [α]
      field_simp [hΔ.ne', hg.ne', hsqrt.ne']

/-- For the direct encoding, the charged filter ratio combines the boundary
normalization `√N`, the smaller boundary gap, and the square root of the
overlap gap. The explicit `L` carries the filtering logarithms and `M`
carries the local-cost logarithms. The estimate uses an available rank upper
bound `B`, as required to choose circuit precision. -/
theorem direct_depth (schedule : SerialDepth) (N k : ℕ)
    {s B Δ g₁ g₂ h L M : ℝ}
    (hs : 0 < s) (hsD : s ≤ (N.choose (k + 1) : ℝ)) (hB : 0 ≤ B) (hΔ : 0 < Δ)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hh : 0 < h) (hL : 0 ≤ L)
    (hfactor : 1 ≤ (Real.sqrt (N : ℝ) * L) / (min g₁ g₂ * Real.sqrt h))
    (hi : (schedule.iterations : ℝ) ≤ Real.sqrt (s * B) / (Δ / 8))
    (hp : (schedule.preparation : ℝ) ≤ Real.sqrt ((N.choose (k + 1) : ℝ) / s))
    (hf : (schedule.filtering : ℝ) ≤
      (Real.sqrt (N : ℝ) * L) / (min g₁ g₂ * Real.sqrt h))
    (hlocal : (schedule.preparationDepth : ℝ) + (schedule.filteringDepth : ℝ) ≤ (N : ℝ) * M) :
    (schedule.total : ℝ) ≤
      8 * (M * L) * ((N : ℝ) * Real.sqrt (N : ℝ)) *
        Real.sqrt ((N.choose (k + 1) : ℝ) * B) / (Δ * Real.sqrt h * min g₁ g₂) :=
  scaled_depth schedule N k hs hsD hB hΔ hg₁ hg₂ hh hL (Real.sqrt_nonneg _) hfactor hi hp hf hlocal

/-- The finite dense bound with the compact boundary scale from
[StreamlineTDA22], Appendix D.2, Eq. (80). Its local depth budget includes
the slow-load membership operation, with the geometric promises carried in
the explicit bound `hlocal`. -/
theorem compact_depth (schedule : SerialDepth) (N k : ℕ)
    {s B Δ g₁ g₂ h L M : ℝ}
    (hs : 0 < s) (hsD : s ≤ (N.choose (k + 1) : ℝ)) (hB : 0 ≤ B) (hΔ : 0 < Δ)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hh : 0 < h) (hL : 0 ≤ L)
    (hfactor : 1 ≤ (Real.sqrt ((N : ℝ) * (k : ℝ)) * L) / (min g₁ g₂ * Real.sqrt h))
    (hi : (schedule.iterations : ℝ) ≤ Real.sqrt (s * B) / (Δ / 8))
    (hp : (schedule.preparation : ℝ) ≤ Real.sqrt ((N.choose (k + 1) : ℝ) / s))
    (hf : (schedule.filtering : ℝ) ≤
      (Real.sqrt ((N : ℝ) * (k : ℝ)) * L) / (min g₁ g₂ * Real.sqrt h))
    (hlocal : (schedule.preparationDepth : ℝ) + (schedule.filteringDepth : ℝ) ≤ (N : ℝ) * M) :
    (schedule.total : ℝ) ≤
      8 * (M * L) * ((N : ℝ) * Real.sqrt ((N : ℝ) * (k : ℝ))) *
        Real.sqrt ((N.choose (k + 1) : ℝ) * B) / (Δ * Real.sqrt h * min g₁ g₂) :=
  scaled_depth schedule N k hs hsD hB hΔ hg₁ hg₂ hh hL (Real.sqrt_nonneg _) hfactor hi hp hf hlocal

end Qatlib.Papers.StreamlineTDA22.MainResults
