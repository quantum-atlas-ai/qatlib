/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.EightIntervalDecoder
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.MultiscaleBisection
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.HeterogeneousBlockMedian
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.ProbabilityInterfacesDefs

@[expose] public section

/-!
# The record law and joint error for multiscale phase readout

[Kitaev1995], Lemma 10. Every dyadic level uses two Hadamard sample blocks.
The finite product record law and a union bound over all levels supply the
precision and failure bound for the eight-interval decoder.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The record records `s` cosine tests and `s` sine tests at each scale. -/
abbrev MultiscalePhaseRecord (l s : ℕ) := Fin l → Fin (s + s) → Bool

/-- The independent Hadamard record law over all dyadic levels. -/
def multiscalePhaseLaw (φ : ℝ) (l s : ℕ) : FinDist (MultiscalePhaseRecord l s) :=
  independentSampleLaw fun j => eigenphaseSampleLaw ((2 : ℝ)^j.val * φ) s

/-- Applies the two empirical Hadamard means, eight-interval labels, and
dyadic decoder to the finite record of `n+1` levels. -/
def multiscalePhaseDecode (n s : ℕ) (ω : MultiscalePhaseRecord (n + 1) s) : ℚ :=
  decodeDyadicOctants n fun j => octantLabel (eigenphaseDecode s (ω j))

/-- The sample budget for each of the two Hadamard blocks at each level,
using precision one sixteenth and failure probability `ε / l`. -/
def multiscalePhaseSamples (l : ℕ) (ε : ℝ) : ℕ :=
  ⌈36 * Real.log (4 / (ε / (l : ℝ))) / (Real.sin (Real.pi * (1 / 16)))^2⌉₊

/-- A one-coordinate product event has the same probability as a single
event on its distribution. -/
private theorem single_event_probability {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (E : X → Prop) :
    p.probEvent (L := 1) (fun ω => E (ω 0)) = eventMass p E := by
  classical
  unfold FinDist.probEvent FinDist.probOf eventMass
  simp only [Fin.prod_univ_one]
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) X) _ _ fun _ => rfl

/-- Each level's failure mass in the joint record equals its failure mass
under the single-level law. -/
private theorem multiscale_event_marginal (φ : ℝ) (l s : ℕ) (j : Fin l)
    (E : (Fin (s + s) → Bool) → Prop) :
    eventMass (multiscalePhaseLaw φ l s) (fun ω => E (ω j)) =
      eventMass (eigenphaseSampleLaw ((2 : ℝ)^j.val * φ) s) E := by
  classical
  rw [show eventMass (multiscalePhaseLaw φ l s) (fun ω => E (ω j)) =
    ∑ ω ∈ Finset.univ.filter (fun ω => E (ω j)), (multiscalePhaseLaw φ l s).prob ω from rfl]
  rw [← expect_indicator_eq_filter_sum]
  unfold multiscalePhaseLaw
  exact (independentSampleLaw_expect_coord
    (fun k : Fin l => eigenphaseSampleLaw ((2 : ℝ)^k.val * φ) s) j
    (fun x => if E x then 1 else 0)).trans (expect_indicator_eq_filter_sum _ E)

/-- The source common sample budget is positive for positive scale count
and `0 < ε < 1`. -/
theorem multiscale_phase_samples_pos (l : ℕ) (hl : 0 < l) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) : 0 < multiscalePhaseSamples l ε := by
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hεl : 0 < ε / (l : ℝ) := div_pos hε hlR
  have harg : 1 < 4 / (ε / (l : ℝ)) := by
    apply (lt_div_iff₀ hεl).mpr
    have h : ε / (l : ℝ) < 1 := (div_lt_iff₀ hlR).mpr (by linarith)
    linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have hsin : 0 < Real.sin (Real.pi * (1 / 16)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  unfold multiscalePhaseSamples
  exact Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) (Real.log_pos harg)) (pow_pos hsin _))

/-- The probability that any empirical estimator misses its own one-sixteenth
window is at most `ε`. The event is measured before an interval selector or
dyadic decoder is applied. -/
theorem multiscale_empirical_failure_le {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (ψ : QState I) (φ ε : ℝ) (n s : ℕ)
    (hU : U *ᵥ ψ = eigenPhase φ • ψ) (hε : 0 < ε) (hε1 : ε < 1)
    (hs : multiscalePhaseSamples (n + 1) ε ≤ s) :
    eventMass (multiscalePhaseLaw φ (n + 1) s)
      (fun ω => ∃ j : Fin (n + 1),
        ¬ WrappedPhaseWithin (1 / 16) (eigenphaseDecode s (ω j)) ((2 : ℝ)^j.val * φ)) ≤ ε := by
  classical
  let l := n + 1
  let p := multiscalePhaseLaw φ l s
  let E : Fin l → MultiscalePhaseRecord l s → Prop :=
    fun j ω => ¬ WrappedPhaseWithin (1 / 16) (eigenphaseDecode s (ω j)) ((2 : ℝ)^j.val * φ)
  have hl : 0 < l := by dsimp [l]; omega
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlR : (0 : ℝ) < l := by positivity
  have hεl : 0 < ε / (l : ℝ) := div_pos hε hlR
  have hεl1 : ε / (l : ℝ) < 1 := (div_lt_iff₀ hlR).2 (by linarith only [hε1, hl1])
  have hsR : 36 * Real.log (4 / (ε / (l : ℝ))) / (Real.sin (Real.pi * (1 / 16)))^2 ≤ (s : ℝ) := by
    unfold multiscalePhaseSamples at hs
    exact (Nat.le_ceil _).trans (by exact_mod_cast hs)
  have hstep (j : Fin l) : eventMass p (E j) ≤ ε / (l : ℝ) := by
    let D : (Fin (s + s) → Bool) → Prop :=
      fun w => ¬ WrappedPhaseWithin (1 / 16) (eigenphaseDecode s w) ((2 : ℝ)^j.val * φ)
    change eventMass (multiscalePhaseLaw φ l s) (fun ω => D (ω j)) ≤ _
    have h := level_estimate U ψ φ j.val hU (1 / 16) (ε / (l : ℝ)) (by norm_num)
      (by norm_num) hεl hεl1 s hsR
    have hsingle : @FinDist.probEvent (Fin (s + s) → Bool) _ 1
        (eigenphaseSampleLaw ((2 : ℝ)^j.val * φ) s) (fun w => D (w 0))
        (fun w => Classical.propDecidable (D (w 0))) ≤ ε / (l : ℝ) := by
      convert h using 2
      rfl
    have hfull := (multiscale_event_marginal φ l s j D).trans_le
      ((single_event_probability _ D).symm.trans_le hsingle)
    convert hfull using 2
  change eventMass p (fun ω => ∃ j, E j ω) ≤ ε
  calc
    _ ≤ ∑ j, eventMass p (E j) := fintype_union_bound_mass p.prob p.nonneg E
    _ ≤ ∑ _j : Fin l, ε / (l : ℝ) := Finset.sum_le_sum fun j _ => hstep j
    _ = ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact per_coordinate_failure_sum hl ε

/-- If the common sample count satisfies the per-level threshold, the
probability of a wrapped phase error exceeding `2^(-l-2)` is at most `ε`
over the complete `l=n+1` level record. -/
theorem multiscale_phase_readout_failure_le {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (ψ : QState I) (φ ε : ℝ) (n s : ℕ)
    (hU : U *ᵥ ψ = eigenPhase φ • ψ) (hε : 0 < ε) (hε1 : ε < 1)
    (hs : multiscalePhaseSamples (n + 1) ε ≤ s) :
    eventMass (multiscalePhaseLaw φ (n + 1) s)
        (fun ω => ¬ WrappedPhaseWithin ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ) - 2))
          (multiscalePhaseDecode n s ω : ℝ) φ) ≤ ε := by
  classical
  let l := n + 1
  let p := multiscalePhaseLaw φ l s
  let E : Fin l → MultiscalePhaseRecord l s → Prop :=
    fun j ω => ¬ WrappedPhaseWithin (1 / 16) (eigenphaseDecode s (ω j)) ((2 : ℝ)^j.val * φ)
  let B : MultiscalePhaseRecord l s → Prop :=
    fun ω => ¬ WrappedPhaseWithin ((2 : ℝ) ^ (-(l : ℤ) - 2))
      (multiscalePhaseDecode n s ω : ℝ) φ
  have hsub : Finset.univ.filter B ⊆ Finset.univ.filter (fun ω => ∃ j, E j ω) := by
    intro ω hw
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hnone
    apply hw.2
    apply decode_dyadic_octants_source_precision
    intro j
    apply octant_label_localizes
    by_contra hbad
    exact hnone ⟨j, hbad⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => p.nonneg ω).trans
    (multiscale_empirical_failure_le U ψ φ ε n s hU hε hε1 hs)

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
