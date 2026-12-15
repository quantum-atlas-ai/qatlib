/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.VarTimeAmpAmp10.VTAAAlgorithm.RecordDrivenCascadeAux
public import Qatlib.Papers.VarTimeAmpAmp10.VTAAAlgorithm.RecordDrivenSectorTransport
public import Qatlib.Foundations.Information.Instruments.InstrumentCore.Measurement.Basic
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.Information.Statistics.BornMetrics.EventProbability
import Mathlib.Tactic.Ring

/-!
# Three-flag stopping and success readout

For the coordinate stop histories of [Ambainis2012], §3.1, the final stopped flag and
payload determine the stage of first stopping. A stage's stopped amplitudes survive all
later stage operators. The good flag of a record-driven amplification output, on any
record with positive output success mass, gives the same conditional payload density
matrix as the source. This includes coherence between distinct stopping histories.

The construction uses the growing coordinate histories and the existing finite,
record-driven cascade. The stopping law is for the source run, and the conditional
state equality does not require or establish a bound on the number of estimator rounds.

## References

* [Ambainis, 2012][Ambainis2012]
-/

@[expose] public section

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Papers.VarTimeAmpAmp10.StopModel
open Qatlib.Papers.VarTimeAmpAmp10.VTAAAlgorithm

namespace Qatlib.Papers.VarTimeAmpAmp10.StopModel

variable {C : Type} [Fintype C] [DecidableEq C]

/-- The stopped labels reached for the first time after stage `k`. -/
def firstStopSet (history : ℕ → Finset C) (k : ℕ) : Finset (VtSpace C) :=
  reachedStoppedSet history (k + 1) \ reachedStoppedSet history k

/-- A stopped basis amplitude at prefix `j` is preserved in every later valid prefix. -/
theorem reached_amplitude_frozen (stages : List (Matrix (VtSpace C) (VtSpace C) ℂ))
    (history : ℕ → Finset C) (hl : GrowingVtLegal stages history) (ψ : QState (VtSpace C))
    {j n : ℕ} (hjn : j ≤ n) (hn : n ≤ stages.length) {p : VtSpace C}
    (hp : p ∈ reachedStoppedSet history j) :
    vtState stages n ψ p = vtState stages j ψ p := by
  induction n, hjn using Nat.le_induction with
  | base => rfl
  | succ n hjn ih =>
    have hn' : n < stages.length := by omega
    have hm : ∀ i, j ≤ i → reachedStoppedSet history j ⊆ reachedStoppedSet history i := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ hx => hx
      | succ i _ ih => exact ih.trans (reachedStoppedSet_mono history i (hl.2.1 i))
    have hpn := hm n hjn hp
    have he : vtState stages (n + 1) ψ = ApplyGate stages[n] (vtState stages n ψ) := by
      rw [vtState, vt_prefix_step stages n hn', ← Matrix.mulVec_mulVec]
      rfl
    rw [he]
    have h := congrFun (growing_stage_preserves_reached (hl.2.2.2 n hn')
      (vtState stages n ψ)) p
    simpa only [collapse_apply, ite_eq_left hpn, ih (by omega)] using h

/-- Measuring the terminal source on the newly reached stopped labels gives exactly the
increase in stopped probability at that stage. -/
theorem terminal_first_stop_mass (stages : List (Matrix (VtSpace C) (VtSpace C) ℂ))
    (history : ℕ → Finset C) (hl : GrowingVtLegal stages history) (j₀ : VtSpace C)
    (hs : GrowingVtSupported stages history j₀) (k : ℕ) (hk : k < stages.length) :
    MeasureProb (vtState stages stages.length (Ket j₀)) (firstStopSet history k) =
      pstop stages j₀ k := by
  have hmass {j n : ℕ} (hjn : j ≤ n) (hn : n ≤ stages.length)
      {S : Finset (VtSpace C)} (hS : S ⊆ reachedStoppedSet history j) :
      MeasureProb (vtState stages n (Ket j₀)) S = MeasureProb (vtState stages j (Ket j₀)) S := by
    apply rdvt_prob_congr
    intro p hp
    exact reached_amplitude_frozen stages history hl (Ket j₀) hjn hn (hS hp)
  have hsub := reachedStoppedSet_mono history k (hl.2.1 k)
  have hsplit : firstStopSet history k ∪ reachedStoppedSet history k =
      reachedStoppedSet history (k + 1) := Finset.sdiff_union_of_subset hsub
  have hdis : Disjoint (firstStopSet history k) (reachedStoppedSet history k) :=
    Finset.disjoint_sdiff.symm
  have hpart := measureProb_union (vtState stages (k + 1) (Ket j₀)) hdis
  rw [hsplit, hmass (Nat.le_succ k) (by omega) (Finset.Subset.refl _)] at hpart
  rw [hmass (S := firstStopSet history k) (show k + 1 ≤ stages.length by omega)
      le_rfl Finset.sdiff_subset, pstop,
    ← growing_supported_stopping_mass stages history j₀ hs (k + 1) (by omega),
    ← growing_supported_stopping_mass stages history j₀ hs k hk.le]
  exact (eq_sub_of_add_eq hpart.symm)

/-- The normalized good-flag payload density, with zero returned when success has zero mass. -/
noncomputable def goodPayloadDensity (ψ : QState (VtSpace C)) : Matrix C C ℂ :=
  fun x y =>
    ψ (vtGoodFlag, x) * star (ψ (vtGoodFlag, y)) / (MeasureProb ψ (goodSet C) : ℂ)

/-- The good-flag payload density is the outer product of the post-measurement payload.
At zero success mass, both constructions return zero. -/
theorem good_payload_density_eq_post_measure (ψ : QState (VtSpace C)) :
    goodPayloadDensity ψ =
      outerProduct (fun x => PostMeasure ψ (goodSet C) (vtGoodFlag, x)) := by
  ext x y
  have hx : (vtGoodFlag, x) ∈ goodSet C := by simp [goodSet]
  have hy : (vtGoodFlag, y) ∈ goodSet C := by simp [goodSet]
  have hsq : (Real.sqrt (MeasureProb ψ (goodSet C)) : ℂ) ^ 2 =
      (MeasureProb ψ (goodSet C) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (measureProb_nonneg ψ (goodSet C))
  simp only [goodPayloadDensity, outerProduct_apply, PostMeasure, collapse_apply,
    ite_eq_left hx, ite_eq_left hy, map_mul, map_inv₀, Complex.conj_ofReal, Complex.star_def]
  rw [div_eq_mul_inv, ← hsq, ← inv_pow]
  ring

/-- All entries of the success-conditioned density are invariant under nonzero rescaling of
the unnormalized good component, including relative phase between distinct payloads. -/
theorem good_payload_density_of_collapse_smul {ψ φ : QState (VtSpace C)} {a : ℂ}
    (h : Collapse φ (goodSet C) = a • Collapse ψ (goodSet C))
    (hφ : 0 < MeasureProb φ (goodSet C)) :
    goodPayloadDensity φ = goodPayloadDensity ψ := by
  have hm : MeasureProb φ (goodSet C) = Complex.normSq a * MeasureProb ψ (goodSet C) := by
    rw [← rdvt_collapse_sector φ (goodSet C), h, rdvt_smul_sector, rdvt_collapse_sector]
  have ha : Complex.normSq a ≠ 0 := by
    intro hz
    simp [hz, hφ.ne'] at hm
  have hentry (x : C) : φ (vtGoodFlag, x) = a * ψ (vtGoodFlag, x) := by
    have hx : (vtGoodFlag, x) ∈ goodSet C := by simp [goodSet]
    simpa only [collapse_apply, ite_eq_left hx, Pi.smul_apply, smul_eq_mul] using
      congrFun h (vtGoodFlag, x)
  ext x y
  have hnorm : (Complex.normSq a : ℂ) = a * star a := Complex.mul_conj a |>.symm
  simp only [goodPayloadDensity, hentry, star_mul, hm, Complex.ofReal_mul]
  rw [hnorm]
  have ha' : a * star a ≠ 0 := by rw [← hnorm]; exact_mod_cast ha
  rw [show a * ψ (vtGoodFlag, x) * (star (ψ (vtGoodFlag, y)) * star a) =
    (a * star a) * (ψ (vtGoodFlag, x) * star (ψ (vtGoodFlag, y))) by ring]
  exact mul_div_mul_left _ _ ha'

/-- On every record with positive success mass, the actual record-driven output has the source
run's conditional payload density. The equality is independent of the selected round counts. -/
theorem record_driven_good_payload_density
    (stages : List (Matrix (VtSpace C) (VtSpace C) ℂ)) (history : ℕ → Finset C)
    (j₀ : VtSpace C) (hl : GrowingVtLegal stages history) (hj : j₀.1 = vtRunningFlag)
    (hs : GrowingVtSupported stages history j₀) (ω : RecordDrivenRecord stages.length)
    (hpos : 0 < MeasureProb
      (dataVtWordState stages history j₀ (recordDrivenOutputWord stages.length ω)) (goodSet C)) :
    goodPayloadDensity (dataVtWordState stages history j₀ (recordDrivenOutputWord stages.length ω)) =
      goodPayloadDensity (vtState stages stages.length (Ket j₀)) := by
  obtain ⟨a, ha⟩ := recordDriven_good_ray stages history j₀ hl hj hs ω
  exact good_payload_density_of_collapse_smul ha hpos

end Qatlib.Papers.VarTimeAmpAmp10.StopModel
