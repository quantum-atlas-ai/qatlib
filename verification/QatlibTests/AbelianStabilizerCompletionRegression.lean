/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.FourierRecovery.ModularFourier.AbelianStabilizer
public import Qatlib.Concepts.FourierRecovery.ModularFourier.HspRecovery
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.SmithIntermediateBitGrowth

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.IntWordFraming.WordFraming
open Qatlib.Concepts.HspRecovery.CfOrder
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.FourierRecovery.ModularFourier
open Qatlib.Concepts.FourierRecovery.ModularFourier.HspRecoveryDefs
open Qatlib.Concepts.StabilizerAlg.NearUniformGen
open Qatlib.Concepts.StabilizerAlg.NearUniformGen.AspBisectionState
open Qatlib.Concepts.StabilizerAlg.NearUniformGen.AspRecordKernel

/-!
# Strict regression for the abelian-stabilizer HSP recovery construction

The consumers below run the **actual constructed objects** on a concrete finite
instance (`G = ZMod 4`, hidden subgroup `H = {0, 2}`, measurement error
`ε = 1/64`), and check

* the **mixture identity** of eq. (18) on the constructed marginal law,
* the **near-uniform transport** on concrete subsets of `H`,
* the **generation guarantee** for the constructed law,
* the **degenerate parameter branches** `ε = 0` (exact readout) and `ε = 1`
  (purely uniform readout),
* a **skewed branch law**, so that the mixture identity is not exercised only
  in the uniform case,
* the **Lemma 10 bisection**: its length, its precision, and the correctness
  theorem on a concrete oracle and phase,
* the **access gate** `U^{[0,r]}` and its exponent range.

No `#check`, no `True`, no empty type, and no externally supplied answer is
used: every statement below is a computation on the constructed objects.
-/

set_option autoImplicit false

namespace Tests.AbelianStabilizerCompletionRegression

open scoped BigOperators Classical

/-! ## The concrete ASP instance -/

/-- The quotient map `ZMod 4 → ZMod 2` used to define the hidden subgroup. -/
def cast2 : ZMod 4 →+* ZMod 2 := ZMod.castHom (n := 4) (m := 2) (by decide) (ZMod 2)

/-- The hidden subgroup `H = {0, 2}` of `G = ZMod 4`: the kernel of the
quotient map to `ZMod 2`, i.e. a *proper* subgroup of the ambient group. -/
noncomputable def H4 : AddSubgroup (ZMod 4) := cast2.toAddMonoidHom.ker

/-- The concrete bounded-error record kernel of the ASP measurement:
the uniform orbit branch law and the explicit bounded-error readout with
`ε = 1/64`. -/
noncomputable def kernel4 : AspRecordKernel (↥H4) (ZMod 4) where
  branchLaw := aspUniformGroupBranchLaw (ZMod 4) H4
  conditional :=
    aspBoundedErrorConditional (fun h : ↥H4 => (h : ZMod 4)) (1 / 64) (by norm_num) (by norm_num)

/-- The same kernel with the **degenerate** error `ε = 0`: the readout is exact. -/
noncomputable def kernel4Exact : AspRecordKernel (↥H4) (ZMod 4) where
  branchLaw := aspUniformGroupBranchLaw (ZMod 4) H4
  conditional :=
    aspBoundedErrorConditional (fun h : ↥H4 => (h : ZMod 4)) 0 (by norm_num) (by norm_num)

/-- The same kernel with the **degenerate** error `ε = 1`: the readout is
purely uniform and carries no information about the branch. -/
noncomputable def kernel4Uniform : AspRecordKernel (↥H4) (ZMod 4) where
  branchLaw := aspUniformGroupBranchLaw (ZMod 4) H4
  conditional :=
    aspBoundedErrorConditional (fun h : ↥H4 => (h : ZMod 4)) 1 (by norm_num) (by norm_num)

/-- A **skewed** branch law (`2/3` and `1/3`), so that the mixture identity is
exercised outside the uniform case.  It is the mixture of the two point masses
with weight `2/3` on the first. -/
noncomputable def skewedBranchLaw : FinDist (Fin 2) :=
  finDistMix (aspPointConditional (fun b : Fin 2 => b) 0)
    (aspPointConditional (fun b : Fin 2 => b) 1) (2 / 3) (by norm_num) (by norm_num)

/-- The skewed kernel: the branch law is *not* uniform, so the marginal law is
a non-trivial mixture of the conditional laws. -/
noncomputable def skewedKernel : AspRecordKernel (Fin 2) (ZMod 4) where
  branchLaw := skewedBranchLaw
  conditional :=
    aspBoundedErrorConditional (fun b : Fin 2 => (b : ZMod 4)) (1 / 64) (by norm_num) (by norm_num)

/-- The hidden subgroup is exactly `{0, 2}`: the kernel of the quotient map
`ZMod 4 → ZMod 2`. -/
theorem hset : (H4 : Set (ZMod 4)) = {0, 2} := by
  ext x
  show (cast2 x : ZMod 2) = 0 ↔ x = 0 ∨ x = 2
  revert x
  decide

/-- The hidden subgroup has at most four elements: it injects into `ZMod 4`. -/
theorem card_H4_le : Fintype.card ↥H4 ≤ 4 := by
  have hinj : Function.Injective (fun x : ↥H4 => (x : ZMod 4)) := by
    intro x y hxy
    exact Subtype.ext hxy
  have h := Fintype.card_le_of_injective (fun x : ↥H4 => (x : ZMod 4)) hinj
  have hc : Fintype.card (ZMod 4) = 4 := by decide
  rw [hc] at h
  exact h

/-! ## The composite probability formula and eq. (18) -/

/-- **Lemma 8.1 on the constructed kernel.**  The marginal law of the record
register is the branch-weighted sum of the conditional laws. -/
example : ∀ g : ZMod 4,
    kernel4.marginal.prob g = ∑ h' : ↥H4, kernel4.joint h' g :=
  fun g => asp_composite_probability_formula kernel4 g

/-- **Eq. (18) on the constructed kernel.**  The branch law of the ASP orbit
measurement is uniform, so the record law is the uniform mixture of the
conditional laws. -/
example : ∀ g : ZMod 4,
    kernel4.marginal.prob g
      = (Fintype.card ↥H4 : ℝ)⁻¹ * ∑ h' : ↥H4, (kernel4.conditional h').prob g := by
  intro g
  refine asp_uniform_mixture_identity kernel4 ?_ g
  intro h'
  simp [kernel4, aspUniformGroupBranchLaw, aspUniformBranchLaw]

/-- **Eq. (18) for a skewed branch law.**  The mixture identity is a structural
fact of the record kernel, not an artefact of the uniform branch law. -/
example : ∀ g : ZMod 4,
    skewedKernel.marginal.prob g
      = ∑ b : Fin 2, skewedKernel.branchLaw.prob b * (skewedKernel.conditional b).prob g := by
  intro g
  rfl

/-- The marginal mass of a set of records is the branch-weighted sum of the
conditional masses. -/
example : ∀ S : Finset (ZMod 4),
    (∑ g ∈ S, kernel4.marginal.prob g)
      = ∑ h' : ↥H4, kernel4.branchLaw.prob h' * ∑ g ∈ S, (kernel4.conditional h').prob g :=
  fun S => asp_composite_probability_formula_set kernel4 S

/-! ## The i.i.d. record law -/

/-- The constructed i.i.d. record law is a distribution on the sample tuples. -/
example : (∑ ω : Fin 5 → ZMod 4, (aspProductRecordLaw kernel4.marginal 5).prob ω) = 1 :=
  asp_product_record_law_is_distribution kernel4.marginal 5

/-- The mass of a sample tuple in the constructed i.i.d. record law is the
product of the sample masses. -/
example : ∀ ω : Fin 5 → ZMod 4,
    (aspProductRecordLaw kernel4.marginal 5).prob ω = kernel4.marginal.probOf ω :=
  fun ω => asp_product_record_mass_eq kernel4.marginal 5 ω

/-- The event probability of the constructed i.i.d. record law is the
product-measure event probability of the single-sample law. -/
example : (∑ ω ∈ Finset.univ.filter (fun ω : Fin 5 → ZMod 4 => ω 0 = 0),
      (aspProductRecordLaw kernel4.marginal 5).prob ω)
      = FinDist.probEvent (L := 5) kernel4.marginal (fun ω : Fin 5 → ZMod 4 => ω 0 = 0) :=
  asp_product_record_event_eq kernel4.marginal 5 (fun ω : Fin 5 → ZMod 4 => ω 0 = 0)

/-! ## The near-uniform transport and the generation guarantee -/

/-- **The near-uniform transport on the constructed kernel.**  Every subset of
the hidden subgroup has mass within `ε = 1/64` of its uniform value. -/
example : ∀ L : Finset ↥H4,
    |(∑ g ∈ L, kernel4.marginal.prob (g : ZMod 4))
      - (L.card : ℝ) / (Fintype.card ↥H4 : ℝ)| ≤ 1 / 64 := by
  have h := asp_bounded_error_near_uniform H4 (1 / 64) (by norm_num) (by norm_num)
  intro L
  exact h L

/-- **The generation guarantee on the constructed kernel.**  With `n = 2`,
`l = n + 4 = 6` samples generate the hidden subgroup with probability `≥ 2/3`. -/
example : Fintype.card ↥H4 ≤ 2 ^ 2 := by
  have h := card_H4_le
  exact h.trans (by norm_num : (4 : ℕ) ≤ 2 ^ 2)

example : FinDist.probEvent (L := 6) kernel4.marginal
    (fun hs => AddSubgroup.closure (Set.range hs) ≠ (H4 : AddSubgroup (ZMod 4))) ≤ 1 / 3 := by
  refine asp_bounded_error_generation 2 (by norm_num) H4 (by
    have h := card_H4_le
    exact h.trans (by norm_num : (4 : ℕ) ≤ 2 ^ 2))
    (1 / 64) (by norm_num) (by norm_num) ?_
  norm_num

/-! ## The degenerate branches of the error model -/

/-- **Degenerate branch `ε = 0`.**  The readout is exact: the conditional law
of a branch is the point mass at that branch. -/
example : ∀ h' : ↥H4, (kernel4Exact.conditional h').prob (h' : ZMod 4) = 1 := by
  intro h'
  simp [kernel4Exact, aspBoundedErrorConditional, finDistMix, aspPointConditional]

/-- **Degenerate branch `ε = 1`.**  The readout is uniform and independent of
the branch. -/
example : ∀ h' : ↥H4, (kernel4Uniform.conditional h').prob (h' : ZMod 4)
    = (Fintype.card (ZMod 4) : ℝ)⁻¹ := by
  intro h'
  have hc : Fintype.card (ZMod 4) = 4 := by decide
  simp [kernel4Uniform, aspBoundedErrorConditional, finDistMix, aspPointConditional,
    aspUniformLaw, hc]

/-- **The accuracy of the explicit bounded-error readout** is proved, not
assumed: the Definition 5.3 condition holds with error `ε`. -/
example : ∀ h' : ↥H4, 1 - 1 / 64 ≤ (kernel4.conditional h').prob (h' : ZMod 4) :=
  asp_bounded_error_accuracy H4 (1 / 64) (by norm_num) (by norm_num)

/-! ## Lemma 10 — the access gate and the adaptive bisection -/

/-- **The access gate.**  `ControlledPowers U (2 ^ l)` is the paper's
`U^{[0,r]}` with `r = 2^l - 1`: the block-diagonal gate whose block `a` is
`U^a`. -/
example {I : Type} [Fintype I] [DecidableEq I] (U : Matrix I I ℂ) (l : ℕ) :
    ControlledPowers U (2 ^ l) = BlockDiag (fun x : Fin (2 ^ l) => U ^ (x.val : ℕ)) :=
  asp_gate_is_paper_U_pow U l

/-- **The exponent range of the gate.**  The paper's `U^{[0,r]}` exposes the
powers `U^0, …, U^r` with `r = 2^l - 1`. -/
example (l : ℕ) (x : Fin (2 ^ l)) : x.val ≤ 2 ^ l - 1 :=
  asp_gate_exponent_range l x

/-- **Lemma 10's localisation powers.**  For `j = 0, …, l-1` the power `U^{2^j}`
is inside the gate's range. -/
example (l j : ℕ) (hj : j < l) : 2 ^ j ≤ 2 ^ l - 1 :=
  asp_gate_provides_localisation_powers l j hj

/-- The concrete measurement oracle of the bisection for the phase
`φ = 1/4 = 0.01000…₂`: the bit of the phase's binary expansion. -/
def oracle4 : ℕ → Bool := fun k => decide (k = 1)

/-- The oracle of the bisection is correct for the phase `φ = 1/4`: at every
level it reports the half of the current interval that contains the phase. -/
theorem oracle4_correct : AspBisectionOracleCorrect oracle4 (1 / 4) 4 := by
  intro k hk
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk' with rfl | rfl | rfl | rfl
  · simp [aspBisectionStateAt, aspBisectionInitial,
      AspBisectionState.lower, AspBisectionState.width, AspBisectionState.mid,
      oracle4]
    norm_num
  · simp [aspBisectionStateAt, aspBisectionInitial,
      AspBisectionState.lower, AspBisectionState.width, AspBisectionState.mid,
      AspBisectionState.step, oracle4]
    norm_num
  · simp [aspBisectionStateAt, aspBisectionInitial,
      AspBisectionState.lower, AspBisectionState.width, AspBisectionState.mid,
      AspBisectionState.step, oracle4]
    norm_num
  · simp [aspBisectionStateAt, aspBisectionInitial,
      AspBisectionState.lower, AspBisectionState.width, AspBisectionState.mid,
      AspBisectionState.step, oracle4]
    norm_num

/-- **The bisection is correct on the concrete oracle.**  The final interval of
the four-step bisection contains the phase `φ = 1/4`. -/
example : (aspBisectionRun 2 oracle4).lower ≤ (1 / 4 : ℝ) ∧
    (1 / 4 : ℝ) < (aspBisectionRun 2 oracle4).lower + (aspBisectionRun 2 oracle4).width :=
  aspBisection_contains 2 oracle4 (1 / 4) (by norm_num) oracle4_correct

/-- **The decoded value of the concrete bisection.**  The four-step bisection
locates `φ = 1/4` exactly: the interval is `[1/4, 5/16)`. -/
example : (aspBisectionRun 2 oracle4).lower = (1 / 4 : ℝ) := by
  simp [aspBisectionRun, aspBisectionStateAt, aspBisectionInitial,
    AspBisectionState.lower, AspBisectionState.step, oracle4]
  norm_num

/-- **The length of the concrete bisection.**  It consumes exactly `l+2`
measurement outcomes. -/
example : (aspBisectionRun 2 oracle4).queries = 4 := by
  simp [aspBisectionRun, aspBisectionStateAt, aspBisectionInitial,
    AspBisectionState.step, oracle4]

/-- **The precision of the concrete bisection.**  Its interval has width
`2^{-(l+2)} = 1/16`. -/
example : (aspBisectionRun 2 oracle4).width = (1 / 16 : ℝ) := by
  simp [aspBisectionRun, aspBisectionStateAt, aspBisectionInitial,
    AspBisectionState.width, AspBisectionState.step, oracle4]
  norm_num

/-- **The general length and precision statements** of Lemma 10. -/
example (l : ℕ) (o : ℕ → Bool) : (aspBisectionRun l o).queries = l + 2 :=
  aspBisectionRun_queries l o

example (l : ℕ) (o : ℕ → Bool) : (aspBisectionRun l o).width = 1 / 2 ^ (l + 2) :=
  aspBisectionRun_width l o

end Tests.AbelianStabilizerCompletionRegression

/-! ## The new package: the precision-cost law, the localisation cost and the
compact index

The consumers below run the *actual* objects of the new package: the
bisection's precision-cost law, the localisation block's closed-form gate
cost and the compact index of a finite type. -/

namespace Tests.AbelianStabilizerCompletionRegression.New

open scoped Classical BigOperators ENNReal

/-- The Lemma 10 bisection buys one bit of precision per measurement
outcome. -/
example (l : ℕ) (o : ℕ → Bool) :
    (aspBisectionRun l o).queries = aspBisectionCost l ∧
      (aspBisectionRun l o).width = aspBisectionPrecision l := by
  refine ⟨aspBisectionRun_queries l o, ?_⟩
  rw [aspBisectionRun_width]
  rfl

/-- The localisation block of `l` levels costs exactly the size of the
paper's exponent range. -/
example (l : ℕ) : aspLocalisationCost l = 2 ^ l - 1 :=
  aspLocalisationCost_eq l

/-- The compact index of a finite type is a bijection onto its own
cardinality. -/
example (a₁ a₂ : Fin 3) (h : aspCompactIndex a₁ = aspCompactIndex a₂) : a₁ = a₂ :=
  aspCompactIndex_injective h

/-- The compact width of a group of order `m` fits `m` into the
minimal-width bit records. -/
example (m : ℕ) (hm : m ≠ 0) : m ≤ 2 ^ aspCompactWidth m :=
  aspCompactWidth_bound m hm

/-- **The re-derived i.i.d. transport.**  The `l`-sample record law is a
distribution, and its mass at a record is the product-measure mass of the
single-sample law. -/
example (G : Type) [Fintype G] [DecidableEq G] (μ : FinDist G) (l : ℕ)
    (ω : Fin l → G) :
    (∑ ω' : Fin l → G, (aqNextProductRecordLaw μ l).prob ω') = 1 ∧
      (aqNextProductRecordLaw μ l).prob ω = μ.probOf ω := by
  exact ⟨aqNext_product_record_law_is_distribution μ l,
    aqNext_product_record_mass_eq μ l ω⟩

/-- **The i.i.d. transport at the level of events.**  The event probability
under the `l`-sample law is exactly the single-sample event probability. -/
example (G : Type) [Fintype G] [DecidableEq G] (μ : FinDist G) (l : ℕ)
    (E : (Fin l → G) → Prop) [DecidablePred E] :
    (∑ ω ∈ Finset.univ.filter E, (aqNextProductRecordLaw μ l).prob ω)
      = FinDist.probEvent (L := l) μ E :=
  aqNext_product_record_event_eq μ l E

/-! The goal endpoints of the new package, and their axiom closures. -/
#print axioms Qatlib.Concepts.FourierRecovery.ModularFourier.clause14_endpoint_holds
#print axioms Qatlib.Concepts.FourierRecovery.ModularFourier.walkGoal_endpoint_holds
#print axioms Qatlib.Concepts.FourierRecovery.ModularFourier.clause16_endpoint_holds
#print axioms Qatlib.Concepts.FourierRecovery.ModularFourier.clause17_endpoint_holds

end Tests.AbelianStabilizerCompletionRegression.New

/-! ## The new package: the Smith intermediate-bit-growth envelopes

The consumers below run the *actual* Smith program components through
the new envelope theorems of
`Qatlib.Concepts.QueryComplexity.DegreeMethod` on concrete
instances: the Bézout coefficients of the actual counted Euclid call on
`(240, 46)`, the entry bound of the actual mix matrices on signed inputs,
and the full column/row sweep envelope towers on concrete matrices, together
with their bit-width corollary.  The concrete tower values `108 → 35643`
and `147 → 65712` exhibit the quadratic-per-step compounding of the recorded
envelope; no polynomial runtime field is filled anywhere. -/

namespace Tests.AbelianStabilizerCompletionRegression.SmithEnvelope


/-- The actual counted Euclid call that `smithEuclidPairCounted` performs on
`(240, 46)` returns the gcd `2`. -/
example : (cyclicDlogEuclid 240 1 0 46 0 1).1.1 = 2 := by
  have h := (cyclicDlogEuclid_entry_call 240 46).1
  rw [h]
  decide

/-- The same actual call returns the Bézout identity `2 = s·240 + t·46`
with coefficients bounded by the opposite inputs (`+1` slack). -/
example :
    (cyclicDlogEuclid 240 1 0 46 0 1).1.2.1 * 240
      + (cyclicDlogEuclid 240 1 0 46 0 1).1.2.2 * 46 = 2 ∧
    ((cyclicDlogEuclid 240 1 0 46 0 1).1.2.1).natAbs ≤ 46 + 1 ∧
    ((cyclicDlogEuclid 240 1 0 46 0 1).1.2.2).natAbs ≤ 240 + 1 := by
  have h := cyclicDlogEuclid_entry_call 240 46
  have hg : Nat.gcd 240 46 = 2 := by decide
  rw [hg] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- Every entry of both actual 2×2 mix matrices on the signed inputs
`(-240, 46)` is bounded by `241`. -/
example (i j : Fin 2) :
    ((smithEuclidPairCounted (-240) 46).1.1 i j).natAbs ≤ 241 ∧
    ((smithEuclidPairCounted (-240) 46).1.2 i j).natAbs ≤ 241 := by
  have h := smithEuclidPairCounted_entry_abs (-240) 46 i j
  exact ⟨h.1.trans (by decide), h.2.trans (by decide)⟩

/-- A concrete `3×2` integer matrix with entries of absolute value `≤ 5`. -/
def smithA32 : Matrix (Fin 3) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then 5
    else if i = 0 ∧ j = 1 then -3
    else if i = 1 ∧ j = 0 then 2
    else if i = 1 ∧ j = 1 then 3
    else if i = 2 ∧ j = 0 then -1
    else 4

theorem smithA32_bound : ∀ i j, (smithA32 i j).natAbs ≤ 5 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- The actual column sweep `smithColumnReduceCounted` on the concrete matrix
returns a value/left/inverse triple uniformly bounded by the two-step tower
`(elimSupStep 3)^[2] (max 5 1)`. -/
example :
    (∀ i j, ((smithColumnReduceCounted (0 : Fin 2) smithA32).1.value i j).natAbs
      ≤ (elimSupStep 3)^[2] (max 5 1)) ∧
    (∀ i j, ((smithColumnReduceCounted (0 : Fin 2) smithA32).1.left i j).natAbs
      ≤ (elimSupStep 3)^[2] (max 5 1)) ∧
    (∀ i j, ((smithColumnReduceCounted (0 : Fin 2) smithA32).1.inverse i j).natAbs
      ≤ (elimSupStep 3)^[2] (max 5 1)) :=
  smithColumnReduceCounted_elimSup (0 : Fin 2) smithA32 5 smithA32_bound

/-- The concrete column-sweep tower: one executed step raises the input
bound `5` to `108`, the second to `35643`. -/
example : elimSupStep 3 5 = 108 := by decide

example : (elimSupStep 3)^[2] (max 5 1) = 35643 := by decide

/-- The bit-width corollary on the concrete second step: `35643` has bit
width at most `2·width 108 + 3 + 2 = 19`. -/
example : (elimSupStep 3 108).size ≤ 19 :=
  (elimSupStep_size 3 108).trans (by decide)

/-- A concrete `2×3` integer matrix with entries of absolute value `≤ 6`. -/
def smithA23 : Matrix (Fin 2) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then -6
    else if i = 0 ∧ j = 1 then 0
    else if i = 0 ∧ j = 2 then 3
    else if i = 1 ∧ j = 0 then 5
    else if i = 1 ∧ j = 1 then -2
    else 6

theorem smithA23_bound : ∀ i j, (smithA23 i j).natAbs ≤ 6 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- The actual transposed row sweep `smithRowReduceCounted` on the concrete
matrix returns a value/right/inverse triple uniformly bounded by the
transposed tower `(elimSupStep 3)^[2] (max 6 1)`. -/
example :
    (∀ i j, ((smithRowReduceCounted (0 : Fin 2) smithA23).1.value i j).natAbs
      ≤ (elimSupStep 3)^[2] (max 6 1)) ∧
    (∀ i j, ((smithRowReduceCounted (0 : Fin 2) smithA23).1.right i j).natAbs
      ≤ (elimSupStep 3)^[2] (max 6 1)) ∧
    (∀ i j, ((smithRowReduceCounted (0 : Fin 2) smithA23).1.inverse i j).natAbs
      ≤ (elimSupStep 3)^[2] (max 6 1)) :=
  smithRowReduceCounted_elimSup (0 : Fin 2) smithA23 6 smithA23_bound

/-- The concrete row-sweep tower: `6 → 147 → 65712`. -/
example : (elimSupStep 3)^[2] (max 6 1) = 65712 := by decide

/-! The axiom closures of the new package's public theorems. -/
#print axioms cyclicDlogEuclid_entry
#print axioms cyclicDlogEuclid_entry_call
#print axioms smithEuclidPairCounted_entry_abs
#print axioms elimSupStep_size
#print axioms smithColumnStepCounted_elimSup
#print axioms smithColumnFoldCounted_elimSup
#print axioms smithColumnReduceCounted_elimSup
#print axioms smithRowReduceCounted_elimSup

end Tests.AbelianStabilizerCompletionRegression.SmithEnvelope
