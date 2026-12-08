/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockGroundEnergy
public import Qatlib.Papers.AdiabEquiv04.MainResults.GroundBandData
public import Qatlib.Papers.AdiabEquiv04.MainResults.ReducedClockResolvent

@[expose] public section

/-!
# The reduced resolvent along the gapped clock path

The gap in [AharonovEtAl2007Adiabatic], Lemma 3.5, makes the canonical
ground projection and complementary inverse smooth at all gapped
points of the actual clock path. The complementary inverse identities
hold on a neighbourhood of each such point. These properties and the
shifted derivative bound are inputs to the estimate used in Claim 3.9.
-/

set_option autoImplicit false
noncomputable section

open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ContDiff
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The complementary resolvent of the actual affine clock Hamiltonian,
using its ground energy and its canonical ground projection. -/
def clockReducedResolvent (L : ℕ) (h2 : 2 ≤ Fintype.card (Fin (L + 1))) (s : ℝ) :
    Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
  reducedResolventOfProjection
    ((HS0 L s).mat - (groundEnergy (HS0 L s) (by omega) : ℂ) • 1)
    (adjugateGroundProjection (HS0 L s) (by omega))

/-- At each point with gap at least `γ > 0`, the actual clock resolvent is
smooth and its norm is at most `1 / γ`. Its complementary inverse identities
hold on a neighbourhood, and the derivative of the energy-shifted clock
Hamiltonian is bounded by twice the drive norm. -/
theorem reduced_clock_resolvent_data (L : ℕ) (h2 : 2 ≤ Fintype.card (Fin (L + 1)))
    (s γ : ℝ) (hγ : 0 < γ) (hgap : γ ≤ spectralGap (HS0 L s) h2) :
    let E := fun t => groundEnergy (HS0 L t) (by omega)
    let P := fun t => adjugateGroundProjection (HS0 L t) (by omega)
    let A := fun t => (HS0 L t).mat - (E t : ℂ) • 1
    let R := clockReducedResolvent L h2
    ContDiffAt ℝ ∞ R s ∧ ‖R s‖ ≤ 1 / γ ∧
      (∀ᶠ t in 𝓝 s, A t * R t = 1 - P t ∧ R t * A t = 1 - P t ∧
        P t * R t = 0 ∧ R t * P t = 0) ∧
      ∃ Adot, HasDerivAt A Adot s ∧ ‖Adot‖ ≤ 2 * ‖S0Final L - S0Init L‖ := by
  intro E P A R
  have hPoint (t g : ℝ) (hg : 0 < g) (hle : g ≤ spectralGap (HS0 L t) h2) :
      IsUnit (A t + P t) ∧ A t * R t = 1 - P t ∧ R t * A t = 1 - P t ∧
      P t * R t = 0 ∧ R t * P t = 0 ∧ ‖R t‖ ≤ 1 / g := by
    obtain ⟨D, hm, hDg, hrank, hlam⟩ := ground_band_data_of_gap (HS0 L t) h2 g hg hle
    have hP := adjugate_ground_projection_spec (HS0 L t) h2 (hg.trans_le hle)
    have h := reduced_resolvent_of_rank_one_band (HS0 L t).mat (P t) (E t)
      D hm hrank hlam ⟨hP.2.1, hP.2.2.1⟩ hP.2.2.2.1 hP.2.2.2.2.1
    have hR : R t = reducedResolventOfProjection (A t) (P t) := rfl
    rw [hR]
    dsimp only [A]
    simpa only [hDg] using h
  have hpos : 0 < spectralGap (HS0 L s) h2 := hγ.trans_le hgap
  have hnow := hPoint s γ hγ hgap
  have hH : ContDiffAt ℝ ∞ (fun t => (HS0 L t).mat) s := by
    simp_rw [reduced_clock_matrix_eq_affine]
    fun_prop
  have hE : ContDiffAt ℝ ∞ E s := reduced_clock_ground_energy_contDiffAt L s h2 hpos
  have heC : ContDiffAt ℝ ∞ (fun t => (E t : ℂ)) s :=
    Complex.ofRealCLM.contDiff.contDiffAt.fun_comp s hE
  have hA : ContDiffAt ℝ ∞ A s := hH.sub (heC.smul contDiffAt_const)
  have hP : ContDiffAt ℝ ∞ P s := ground_projection_contDiffAt_of_gap (HS0 L) h2 s hH hpos
  have hR : ContDiffAt ℝ ∞ R s := reduced_resolvent_contDiffAt A P s hA hP hnow.1
  have hNear : ∀ᶠ t in 𝓝 s, A t * R t = 1 - P t ∧ R t * A t = 1 - P t ∧
      P t * R t = 0 ∧ R t * P t = 0 := by
    filter_upwards [reduced_clock_gap_eventually_positive L h2 s hpos] with t ht
    have h := hPoint t (spectralGap (HS0 L t) h2) ht le_rfl
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have hEDer : HasDerivAt E (deriv E s) s := (hE.differentiableAt (by simp)).hasDerivAt
  have hShift := reduced_clock_shift_hasDerivAt L h2 s (deriv E s) hEDer
  exact ⟨hR, hnow.2.2.2.2.2, hNear, _, hShift.1, hShift.2⟩

end Qatlib.Papers.AdiabEquiv04.MainResults
