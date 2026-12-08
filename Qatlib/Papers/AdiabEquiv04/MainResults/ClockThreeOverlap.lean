/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeGapTransfer
public import Qatlib.Papers.AdiabEquiv04.MainResults.FinitePerturbationOverlap

@[expose] public section

/-!
# Ground-vector overlap for the physical three-local path

For [AharonovEtAl2007Adiabatic], Lemma 3.17, printed pp. 18–19,
the ground energy and second-energy estimates bound the overlap
between a ground vector of the legal five-local path and a physical
three-local ground vector. Lemma 3.19 uses this bound at s = 1.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Lemma 3.17's overlap bound applies to the actual source three-local Hamiltonian. -/
theorem source_three_ground_overlap {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (J s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hJ : 2 * ((n : ℝ) + 2 * L) < J) :
    let K := (n : ℝ) + 2 * L
    let S := restrict (legalClockEmbed n L) (sourcePath n L hL gates s)
      (legal_clock_embed_isometry n L)
    let hS := legal_clock_card_ge_two n L hL
    ∀ ξ : Vector (LegalClockBasis n L), IsGroundVector S ξ → 0 < spectralGap S hS →
      ∃ χ : Vector (TotalBasis n L), IsGroundVector (sourcePathThree n L hL gates J s) χ ∧
        1 - K ^ 2 / (spectralGap S hS * (J - 2 * K)) ≤
          Complex.normSq (innerVec (legalClockEmbed n L *ᵥ ξ) χ) := by
  intro K S hS ξ hξ hgap
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hJ₀ : 0 ≤ J := by change 2 * K < J at hJ; linarith
  let A := sourcePathThree n L hL gates 0 s
  let B := Jclock n L hL J
  have hA : restrict (legalClockEmbed n L) A (legal_clock_embed_isometry n L) = S :=
    source_three_restrict_eq hL gates s
  have hH : A.add B = sourcePathThree n L hL gates J s := source_three_add_penalty hL gates J s
  have h := perturbation_ground_overlap (legalClockEmbed n L) (legal_clock_embed_isometry n L)
    A B J K hJ hK hS (total_clock_card_ge_two n L hL) (weighted_clock_annihilates_legal hL J)
    (weighted_illegal_clock_energy hL J hJ₀) (source_three_cross_bound hL gates s hs₀ hs₁)
  rw [hA, hH] at h
  exact h ξ hξ hgap

end Qatlib.Papers.AdiabEquiv04.MainResults
