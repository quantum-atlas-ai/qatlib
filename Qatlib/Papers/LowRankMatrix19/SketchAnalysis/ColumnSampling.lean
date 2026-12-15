/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Probability.Distributions.FairRandomBits.FiniteCoinExecution
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.ProbabilityInterfacesDefs
public import Qatlib.Concepts.Linear.Sketches.SketchArith.TransposeAccess.SketchTransposeAccess

@[expose] public section

/-!
# Fair-bit sampling of columns of a compact row sketch

[ChiaEtAl2022], Lemma 4.3, samples a compact-sketch column by drawing a uniform
sketch slot and invoking the corresponding source row sampler. The bounded bit
decoder either returns that slot or reports exhaustion. The continuation records
one native sampling call when the selector returns and zero when it exhausts.

## References

* [Chia et al., 2022][ChiaEtAl2022]
-/

namespace Qatlib.Papers.LowRankMatrix19

open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.SketchArith.SketchBuild
open Qatlib.Concepts.SketchArith.TransposeAccess
open scoped ENNReal

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw
  (event_bind_general event_charge_general event_eq event_map event_ret event_zero
    expectation_congr expectation_const_mul expectation_sum)

/-- Invoke the source row sampler at the selected slot, recording its call separately from
the number of selector bits. An exhausted selector returns no sample. -/
noncomputable def columnSampleContinuation {K C : Type} [Fintype C] {r : ℕ}
    (q : K → FinDist C) (rows : Fin r → K) :
    Fin r ⊕ Unit → CostedLaw (Option C × ℕ)
  | .inl t => (toPMF (q (rows t))).map (fun j => ((some j, 1), 0))
  | .inr _ => CostedLaw.ret (none, 0)

/-- A finite fair-bit selector followed by the native source sampler from Lemma 4.3.
An outcome records its optional column, its native sampling calls, and the number of bits. -/
noncomputable def sampleSketchColumn {K C : Type} [Fintype C] {r : ℕ}
    (q : K → FinDist C) (rows : Fin r → K) (fuel : ℕ) : CostedLaw (Option C × ℕ) :=
  CostedLaw.bind (finiteCoinRun (Nat.clog 2 r) r fuel) (columnSampleContinuation q rows)

/-- The singleton mass of a source row sampler is its declared sampling probability. -/
private theorem source_row_sample_mass {C : Type} [Fintype C] (p : FinDist C) (j : C) :
    CostedLaw.event (toPMF p) (fun x => x = j) = ENNReal.ofReal (p.prob j) := by
  classical
  simp [CostedLaw.event, CostedLaw.expectation, mul_ite, tsum_fintype, toPMF]

/-- The finite column sampler gives each returned column its mixture probability times the
probability that the fair-bit selector returns. -/
theorem sample_sketch_column_mass {K C : Type} [Fintype C] {r : ℕ}
    (q : K → FinDist C) (rows : Fin r → K) (fuel : ℕ) (hr : 0 < r) (j : C) :
    CostedLaw.event (sampleSketchColumn q rows fuel) (fun z => z.1.1 = some j) =
      (1 - coinRejectMass (Nat.clog 2 r) r ^ fuel) *
        ENNReal.ofReal (compactTransposeRowMass q rows j) := by
  classical
  let run := finiteCoinRun (Nat.clog 2 r) r fuel
  let weight := fun t : Fin r => ENNReal.ofReal ((q (rows t)).prob j)
  let returns := 1 - coinRejectMass (Nat.clog 2 r) r ^ fuel
  let indicator (t : Fin r) (z : (Fin r ⊕ Unit) × ℕ) : ℝ≥0∞ :=
    @ite _ (z.1 = Sum.inl t) (Classical.propDecidable _) 1 0
  have hreturn := (finite_coin_return_and_pending (Nat.clog 2 r) r fuel hr
    (finite_coin_effective_cutoff r fuel hr).1).2
  unfold sampleSketchColumn CostedLaw.bind
  rw [event_bind_general]
  have hevent (z : (Fin r ⊕ Unit) × ℕ) :
      CostedLaw.event (CostedLaw.charge z.2 (columnSampleContinuation q rows z.1))
        (fun y => y.1.1 = some j) =
        ∑ t : Fin r, weight t * indicator t z := by
    rw [event_charge_general]
    obtain ⟨s, n⟩ := z
    cases s with
    | inl t =>
      simp [columnSampleContinuation, event_map, source_row_sample_mass, weight, indicator, mul_ite]
    | inr u =>
      simp [columnSampleContinuation, event_ret, indicator]
  rw [expectation_congr hevent, expectation_sum]
  have hterm (t : Fin r) :
      CostedLaw.expectation run (fun z => weight t * indicator t z) =
        weight t * (returns / (r : ℝ≥0∞)) := by
    rw [expectation_const_mul]
    change weight t * CostedLaw.event run (fun z => z.1 = Sum.inl t) = _
    rw [hreturn]
  change (∑ t : Fin r, CostedLaw.expectation run (fun z => weight t * indicator t z)) = _
  simp only [hterm]
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  unfold compactTransposeRowMass
  rw [ENNReal.ofReal_div_of_pos hr', ENNReal.ofReal_sum_of_nonneg (fun t _ => (q (rows t)).nonneg j),
    ENNReal.ofReal_natCast]
  change (∑ t : Fin r, weight t * (returns / (r : ℝ≥0∞))) =
    returns * ((∑ t : Fin r, weight t) / (r : ℝ≥0∞))
  rw [← Finset.sum_mul]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- Decoder exhaustion results in no native sampling call and has geometric probability. -/
theorem sample_sketch_column_exhaustion {K C : Type} [Fintype C] {r : ℕ}
    (q : K → FinDist C) (rows : Fin r → K) (fuel : ℕ) (hr : 0 < r) :
    CostedLaw.event (sampleSketchColumn q rows fuel) (fun z => z.1.1 = none) =
      coinRejectMass (Nat.clog 2 r) r ^ fuel := by
  unfold sampleSketchColumn CostedLaw.bind
  rw [event_bind_general]
  rw [← (finite_coin_return_and_pending (Nat.clog 2 r) r fuel hr
    (finite_coin_effective_cutoff r fuel hr).1).1, event_eq]
  apply expectation_congr
  intro z
  rw [event_charge_general]
  cases z.1 with
  | inl t =>
    rw [columnSampleContinuation, event_map]
    simp only [Sum.inl_ne_inr, ↓reduceIte]
    exact event_zero _ _ (fun _ => Option.some_ne_none _)
  | inr u =>
    cases u
    simp [columnSampleContinuation, event_ret]

/-- Each returned column incurs one native source row-sampling call, while an exhausted
selector incurs none. No branch uses more than `fuel * ⌈log₂ r⌉` fair bits. -/
theorem sample_sketch_column_resources {K C : Type} [Fintype C] {r : ℕ}
    (q : K → FinDist C) (rows : Fin r → K) (fuel : ℕ) (hr : 0 < r)
    (z : (Option C × ℕ) × ℕ) (hz : z ∈ (sampleSketchColumn q rows fuel).support) :
    z.1.2 = (if z.1.1.isSome then 1 else 0) ∧ z.2 ≤ fuel * Nat.clog 2 r := by
  have hbit := (finite_coin_actual_bit_cost (Nat.clog 2 r) r fuel
    (finite_coin_effective_cutoff r fuel hr).1).1
  obtain ⟨x, hx, hnext⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hnext
  cases xs : x.1 with
  | inl t =>
    rw [xs, columnSampleContinuation] at hy
    obtain ⟨j, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact ⟨rfl, by simpa using hbit x hx⟩
  | inr u =>
    rw [xs, columnSampleContinuation] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact ⟨rfl, by simpa using hbit x hx⟩

/-- The column sampler exhausts with probability at most `2⁻fuel` and uses at most
`2 * ⌈log₂ r⌉` fair bits in expectation. Native row sampling has its own resource count. -/
theorem sample_sketch_column_budget {K C : Type} [Fintype C] {r : ℕ}
    (q : K → FinDist C) (rows : Fin r → K) (fuel : ℕ) (hr : 0 < r) :
    CostedLaw.event (sampleSketchColumn q rows fuel) (fun z => z.1.1 = none) ≤
      (1 / 2 : ℝ≥0∞) ^ fuel ∧
    CostedLaw.expectedCost (sampleSketchColumn q rows fuel) ≤
      ((2 * Nat.clog 2 r : ℕ) : ℝ≥0∞) := by
  obtain ⟨_, hq, _, hbits⟩ := finite_coin_effective_cutoff r fuel hr
  refine ⟨?_, ?_⟩
  · rw [sample_sketch_column_exhaustion q rows fuel hr]
    gcongr
  · unfold sampleSketchColumn
    rw [CostedLaw.expectedCost_bind]
    have hzero (u : Fin r ⊕ Unit) :
        CostedLaw.expectedCost (columnSampleContinuation q rows u) = 0 := by
      cases u with
      | inl t =>
        simp [columnSampleContinuation, CostedLaw.expectedCost, CostedLaw.expectation_map]
      | inr v => simp [columnSampleContinuation]
    simp only [hzero, CostedLaw.expectation, mul_zero, tsum_zero, add_zero]
    exact hbits

/-- For an exact envelope row law and a supported compact sketch, the fair-bit implementation
has normalized column-energy mass multiplied by its explicit probability of returning. -/
theorem sample_compact_sketch_column_energy {K C : Type}
    [Fintype K] [DecidableEq K] [Fintype C] [DecidableEq C]
    (A : Matrix K C ℂ) (p : FinDist K) (q : K → FinDist C) {r : ℕ}
    (rows : Fin r → K) (t0 : Fin r) (fuel : ℕ) (j : C)
    (hA : 0 < sketchSquared A)
    (hp : ∀ i, p.prob i = sketchRowSquared A i / sketchSquared A)
    (hq : ∀ i, 0 < sketchRowSquared A i → ∀ j,
      (q i).prob j = Complex.normSq (A i j) / sketchRowSquared A i)
    (hsupp : ∀ t, 0 < p.prob (rows t)) :
    CostedLaw.event (sampleSketchColumn q rows fuel) (fun z => z.1.1 = some j) =
      (1 - coinRejectMass (Nat.clog 2 r) r ^ fuel) *
        ENNReal.ofReal ((∑ t : Fin r,
          Complex.normSq (compactSketched (compactSketchData p r rows) A t j)) / sketchSquared A) := by
  obtain ⟨_, _, _, ⟨rowLaw, _, hmixed, _, henergy⟩, _⟩ :=
    compact_sketch_transpose_actual_access K C p q r A A rows t0 hA (fun _ _ => le_rfl) hp hq hsupp
  rw [sample_sketch_column_mass q rows fuel (Nat.zero_lt_of_lt t0.isLt) j, ← hmixed j, henergy j]

end Qatlib.Papers.LowRankMatrix19
