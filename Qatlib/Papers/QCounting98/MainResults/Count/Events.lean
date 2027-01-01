/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Count.Law
public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Averages

@[expose] public section

/-!
# All statistics of folded labels agree with the amplitude-estimation law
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

/-- Reindexing the clock sum negates every label. The predicate can involve arbitrary
classical postprocessing, provided it is invariant under this negation. -/
theorem event (hB : B ∈ Matrix.unitaryGroup (Fin P) ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (b : Fin P) (j : I) (F : I → Bool) (hb : ApplyGate B (Ket b) = Uniform (Fin P))
    (hP : 0 < P) (E : Fin P → Prop) (he : ∀ z, E (mirror z) ↔ E z) :
    chance (clock hB hA b j F) E = chance (law hP hA j (sourceMarked F)) E := by
  let e : Fin P ≃ Fin P := ⟨mirror, mirror, mirror_involution P, mirror_involution P⟩
  simp only [chance, sum_filter]
  rw [← e.sum_comp (fun z => if E z then (law hP hA j (sourceMarked F)).prob z else 0)]
  apply sum_congr rfl
  intro z _
  simp only [clock_probability hB hA b j F hb z hP, show e z = mirror z from rfl, he z]

/-- In particular the frequency used in the stop test has the original folded law. -/
theorem frequency_event (hB : B ∈ Matrix.unitaryGroup (Fin P) ℂ)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) (b : Fin P) (j : I) (F : I → Bool)
    (hb : ApplyGate B (Ket b) = Uniform (Fin P)) (hP : 0 < P) (E : ℕ → Prop) :
    chance (clock hB hA b j F) (fun z => E (sourceFold P z)) =
      chance (law hP hA j (sourceMarked F)) (fun z => E (sourceFold P z)) :=
  event hB hA b j F hb hP _ (fun z => by rw [fold_mirror])

/-- Quantities computed from the folded estimate, including rounding, can use any
positive phase grid. -/
theorem estimate_event (hB : B ∈ Matrix.unitaryGroup (Fin P) ℂ)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) (b : Fin P) (j : I) (F : I → Bool)
    (hb : ApplyGate B (Ket b) = Uniform (Fin P)) (hP : 0 < P) (E : ℝ → Prop) :
    chance (clock hB hA b j F) (fun z => E (foldedEstimate P z)) =
      chance (law hP hA j (sourceMarked F)) (fun z => E (aeEstimate P z)) := by
  rw [event hB hA b j F hb hP _ (fun z => by unfold foldedEstimate; rw [fold_mirror])]
  simp_rw [foldedEstimate_eq]

end Qatlib.Papers.QCounting98.MainResults.Count
