/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.Perturbation.SpectralPerturbationSharp
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockIllegalPenalty
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeNorm

@[expose] public section

/-!
# Ground-energy bounds for the actual three-local path

Instantiate both ground-energy inequalities of Lemma 3.17
of [AharonovEtAl2007Adiabatic], printed pp. 18–19, with the
physical clock penalty and the norm bound on the unpenalized path.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Papers.AdiabEquiv04.MainResults.Perturbation

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The legal-clock subspace has at least two coordinates. -/
theorem legal_clock_card_ge_two (n L : ℕ) (hL : 2 ≤ L) : 2 ≤ Fintype.card (LegalClockBasis n L) := by
  let f : Fin (L + 1) → LegalClockBasis n L := fun t => ((fun _ => 0), t)
  have hf : Function.Injective f := fun a b h => congrArg Prod.snd h
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at hc
  exact hL.trans ((Nat.le_succ L).trans hc)

/-- The entire physical register has at least two coordinates. -/
theorem total_clock_card_ge_two (n L : ℕ) (hL : 2 ≤ L) : 2 ≤ Fintype.card (TotalBasis n L) :=
  (legal_clock_card_ge_two n L hL).trans
    (Fintype.card_le_of_injective _ (legal_clock_coord_injective n L))

/-- The weighted penalty still vanishes on the entire legal-clock inclusion. -/
theorem weighted_clock_annihilates_legal {n L : ℕ} (hL : 2 ≤ L) (J : ℝ)
    (v : Vector (LegalClockBasis n L)) :
    (Jclock n L hL J).mat *ᵥ (legalClockEmbed n L *ᵥ v) = 0 := by
  change ((J : ℂ) • Hclock n L hL) *ᵥ (legalClockEmbed n L *ᵥ v) = 0
  rw [smul_mulVec, clock_penalty_annihilates_legal hL, smul_zero]

/-- A uniform bound for all cross terms of the physical unpenalized path. -/
theorem source_three_cross_bound {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (x y : Vector (TotalBasis n L)) :
    |((star x) ⬝ᵥ ((sourcePathThree n L hL gates 0 s).mat *ᵥ y)).re| ≤
      ((n : ℝ) + 2 * L) * Real.sqrt (normSq x) * Real.sqrt (normSq y) := by
  exact (absolute_rayleigh_cross_le _ x y).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (source_three_unpenalized_norm hL gates s hs₀ hs₁)
        (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))

/-- The actual three-local ground energy lies between the legal ground
energy and the lower perturbation bound from Lemma 3.17. -/
theorem source_three_ground_bounds {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (J s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hJ : 2 * ((n : ℝ) + 2 * L) < J) :
    let K := (n : ℝ) + 2 * L
    let H := sourcePathThree n L hL gates J s
    let S := restrict (legalClockEmbed n L) (sourcePathThree n L hL gates 0 s)
      (legal_clock_embed_isometry n L)
    let hS := lt_of_lt_of_le (by decide : 0 < 2) (legal_clock_card_ge_two n L hL)
    let hH := lt_of_lt_of_le (by decide : 0 < 2) (total_clock_card_ge_two n L hL)
    groundEnergy S hS - K ^ 2 / (J - 2 * K) ≤ groundEnergy H hH ∧
      groundEnergy H hH ≤ groundEnergy S hS := by
  intro K H S hS hH
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hJ₀ : 0 ≤ J := by change 2 * K < J at hJ; linarith
  have hvan := weighted_clock_annihilates_legal (n := n) hL J
  have hpos := weighted_illegal_clock_energy (n := n) hL J hJ₀
  have hcross := source_three_cross_bound hL gates s hs₀ hs₁
  let A := sourcePathThree n L hL gates 0 s
  let B := Jclock n L hL J
  have hes : A.add B = H := source_three_add_penalty hL gates J s
  rw [← hes]
  exact ⟨lemma_3_17_ground_lower (legalClockEmbed n L) (legal_clock_embed_isometry n L)
      A B J K hJ hK hS hH hvan hpos hcross,
    lemma_3_17_ground_upper (legalClockEmbed n L) (legal_clock_embed_isometry n L)
      A B J K hJ hK (legal_clock_card_ge_two n L hL) (total_clock_card_ge_two n L hL)
      hvan hpos hcross⟩

end Qatlib.Papers.AdiabEquiv04.MainResults
