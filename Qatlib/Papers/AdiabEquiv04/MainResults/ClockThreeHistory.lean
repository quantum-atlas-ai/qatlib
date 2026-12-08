/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeOverlap
public import Qatlib.Papers.AdiabEquiv04.MainResults.HistoryGround

@[expose] public section

/-!
# The final three-local ground state and the circuit history

[AharonovEtAl2007Adiabatic], Lemma 3.19, printed pp. 19–20,
applies the perturbation overlap estimate to the actual history state.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Papers.AdiabEquiv04.MainResults.Perturbation

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The full history state is recovered by embedding its legal coordinates. -/
theorem legal_embedding_history {n L : ℕ} (gates : GateSeq n) :
    legalClockEmbed n L *ᵥ ((legalClockEmbed n L)ᴴ *ᵥ historyState gates) =
      historyState gates := by
  funext x
  have hx' (t : Fin (L + 1)) (ht : legalClock L t = x.2) :
      x = legalClockCoord n L (x.1, t) := Prod.ext rfl ht.symm
  by_cases hx : legalClockProp n L x
  · obtain ⟨t, ht⟩ := hx
    unfold Matrix.mulVec dotProduct
    change (∑ j, legalClockEmbed n L x j *
      ((legalClockEmbed n L)ᴴ *ᵥ historyState gates) j) = historyState gates x
    rw [Finset.sum_eq_single (x.1, t)]
    · rw [legal_clock_embed_adjoint, legalClockEmbed, ite_eq_left (hx' t ht.symm), one_mul]
      exact congrArg (historyState gates) (hx' t ht.symm).symm
    · intro j _ hj
      have hjx : x ≠ legalClockCoord n L j := fun he =>
        hj (legal_clock_coord_injective n L (he.symm.trans (hx' t ht.symm)))
      simp [legalClockEmbed, hjx]
    · simp
  · rw [legal_clock_embed_zero _ x hx]
    have hc : ¬ ∃ t : Fin (L + 1), legalClock L t = x.2 :=
      fun ⟨t, ht⟩ => hx ⟨t, ht.symm⟩
    exact (congrFun (history_illegal_clock_zero gates x.2 hc) x.1).symm

/-- The history-state legal coordinates minimize the restricted final Rayleigh form. -/
theorem source_legal_history_ground {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) :
    IsGroundVector (restrict (legalClockEmbed n L) (sourcePath n L hL gates 1)
      (legal_clock_embed_isometry n L)) ((legalClockEmbed n L)ᴴ *ᵥ historyState gates) := by
  let V := legalClockEmbed n L
  let ξ := Vᴴ *ᵥ historyState gates
  have he : V *ᵥ ξ = historyState gates := legal_embedding_history gates
  have hV : Vᴴ * V = 1 := legal_clock_embed_isometry n L
  have hFinal : sourcePath n L hL gates 1 = sourceFinal n L hL gates := by
    unfold sourcePath Hamiltonian.path Hamiltonian.add Hamiltonian.realSmul
    simp
  rw [hFinal]
  have hGround := (source_final_unique_ground hL gates).1
  constructor
  · have h := normSq_isometry V hV ξ
    rw [he, hGround.1] at h
    exact h.symm
  · intro v hv
    rw [rayleigh_isometry V hV, rayleigh_isometry V hV, he]
    exact hGround.2 _ ((normSq_isometry V hV v).trans hv)

/-- The original perturbation bound compares an actual three-local final ground vector with
the normalized circuit history itself. -/
theorem source_three_history_overlap {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (J γ : ℝ) (hJ : 2 * ((n : ℝ) + 2 * L) < J) (hγ : 0 < γ)
    (hlegal : GapAtLeast (restrict (legalClockEmbed n L) (sourcePath n L hL gates 1)
      (legal_clock_embed_isometry n L)) γ) :
    ∃ χ : Vector (TotalBasis n L), IsGroundVector (sourcePathThree n L hL gates J 1) χ ∧
      1 - ((n : ℝ) + 2 * L) ^ 2 / (γ * (J - 2 * ((n : ℝ) + 2 * L))) ≤
        Complex.normSq (innerVec (historyState gates) χ) := by
  let K := (n : ℝ) + 2 * L
  let H := restrict (legalClockEmbed n L) (sourcePath n L hL gates 1)
    (legal_clock_embed_isometry n L)
  let hH := legal_clock_card_ge_two n L hL
  obtain ⟨_, hg⟩ := hlegal
  change γ ≤ spectralGap H hH at hg
  obtain ⟨χ, hχ, hOverlap⟩ := source_three_ground_overlap hL gates J 1 (by norm_num) le_rfl
    hJ _ (source_legal_history_ground hL gates) (lt_of_lt_of_le hγ hg)
  rw [legal_embedding_history gates] at hOverlap
  have hden : γ * (J - 2 * K) ≤ spectralGap H hH * (J - 2 * K) :=
    mul_le_mul_of_nonneg_right hg (sub_pos.mpr hJ).le
  have he := div_le_div_of_nonneg_left (sq_nonneg K)
    (mul_pos hγ (sub_pos.mpr hJ)) hden
  exact ⟨χ, hχ, (sub_le_sub_left he 1).trans hOverlap⟩

end Qatlib.Papers.AdiabEquiv04.MainResults
