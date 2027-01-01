/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Count.Kernel
public import Qatlib.Papers.QCounting98.MainResults.Count.Uniform

@[expose] public section

/-!
# Exact symmetry of the two Grover peaks, including endpoints and off-grid labels
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Count

open Matrix
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.InstrumentCore.Measurement
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {P : ℕ}

open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Papers.AmpEstBrass00.MainResults.Readout
open scoped Classical

variable {B : Matrix (Fin P) (Fin P) ℂ} {A : Matrix I I ℂ}

open Qatlib.Foundations.BornMetrics.EventProbability

/-- The two-peak mixture for an interior angle is preserved by negating the label. -/
theorem peaks (hP : 2 ≤ P) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (j : I) (S : Finset I) (θ : ℝ) (hθ : 0 < θ) (hπ : θ < Real.pi / 2)
    (ha : MeasureProb (preparedAAState A j) S = (Real.sin θ) ^ 2) (z : Fin P) :
    (aeLaw P A j S hA hP).prob (mirror z) = (aeLaw P A j S hA hP).prob z := by
  rw [prepared_ae_two_phase_distribution P hP A j S hA θ hθ hπ ha (mirror z),
    prepared_ae_two_phase_distribution P hP A j S hA θ hθ hπ ha z,
    kernel_mirror, kernel_mirror, neg_div, neg_neg, add_comm]

/-- The whole label distribution is invariant even before folding.
At probability zero or one, the degenerate Grover eigenspace needs its own calculation. -/
theorem law_mirror (hP : 0 < P) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (j : I) (S : Finset I) (z : Fin P) :
    (law hP hA j S).prob (mirror z) = (law hP hA j S).prob z := by
  rcases eq_or_ne P 1 with rfl | hn
  · rw [Subsingleton.elim (mirror z) z]
  have hm : 2 ≤ P := by omega
  rw [same hm]
  let a := MeasureProb (preparedAAState A j) S
  have ha : 0 ≤ a := measureProb_nonneg _ _
  have hu : a ≤ 1 := measureProb_le_one ((prepared_aa_reflection_and_access A j S hA).2.1) _
  rcases ha.eq_or_lt with hz | hp
  · rw [aeLaw_zero_mass P hm A j S hA hz.symm, aeLaw_zero_mass P hm A j S hA hz.symm,
      kernel_mirror, neg_zero]
  rcases hu.eq_or_lt with ho | hlt
  · rw [aeLaw_one_mass P hm A j S hA ho, aeLaw_one_mass P hm A j S hA ho, kernel_half_mirror]
  have hs : Real.sqrt a < 1 := by simpa using Real.sqrt_lt_sqrt ha hlt
  apply peaks hm hA j S (Real.arcsin (Real.sqrt a))
    (Real.arcsin_pos.mpr (Real.sqrt_pos_of_pos hp)) (Real.arcsin_lt_pi_div_two.mpr hs)
  rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) hs.le, Real.sq_sqrt ha]

/-- The executed positive-sign word and the inverse-sign analysis have equal raw label laws. -/
theorem clock_law (V : Preparation P) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (j : I) (F : I → Bool) (z : Fin P) :
    (clock V.unitary hA V.index j F).prob z = (law V.pos hA j (sourceMarked F)).prob z := by
  rw [clock_probability V.unitary hA V.index j F V.prepares z V.pos, law_mirror]

/-- With uniform data preparation, the same identity holds against the reusable Count law. -/
theorem sample_law {N : ℕ} (V : Preparation P) (U : Preparation N) (F : Fin N → Bool)
    (z : Fin P) :
    (sample V U F).prob z = (countLaw U.pos (sourceMarked F) V.pos).prob z := by
  rw [sample, clock_law]
  apply Qatlib.Papers.AmpEstBrass00.MainResults.Fourier.same_labels
  unfold preparedAAState
  rw [U.prepares, qftMatrix_ket_zero]
  unfold Uniform
  rw [Fintype.card_fin]

private theorem law_ext {X : Type} [Fintype X] (p q : FinDist X)
    (h : ∀ x, p.prob x = q.prob x) : p = q := by
  cases p
  cases q
  congr 1
  exact funext h

/-- Equality of the distributions permits reuse in adaptive routines and product trials. -/
theorem sample_eq {N : ℕ} (V : Preparation P) (U : Preparation N) (F : Fin N → Bool) :
    sample V U F = countLaw U.pos (sourceMarked F) V.pos :=
  law_ext _ _ (sample_law V U F)

end Qatlib.Papers.QCounting98.MainResults.Count
