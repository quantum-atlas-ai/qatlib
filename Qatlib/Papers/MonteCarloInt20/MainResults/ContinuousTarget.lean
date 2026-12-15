/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Qatlib.Foundations.Information.Statistics.BornMetrics.EventProbability
public import Qatlib.Papers.MonteCarloInt20.MainResults.ExecutedAccuracy
public import Qatlib.Papers.MonteCarloInt20.QaeLaw.FiniteCodePrecision

@[expose] public section

/-!
# Continuous expectations and finite PRN targets

The integral in [KanekoEtAl2020], Eqs. (11)–(14), is replaced in the
algorithm by an average over fixed PRN rows. We give an error bound when a
measurable coupling to those rows has equal row masses and controlled term
errors. A separate estimate supplies those errors for Lipschitz inverse-CDF
transforms on the part of their domain used by the coupling.

## References

* [Kaneko et al., 2020][KanekoEtAl2020]
-/

namespace Qatlib.Papers.MonteCarloInt20

open MeasureTheory
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.MonteCarloInt20.MainResults.ActualNested
open Qatlib.Papers.MonteCarloInt20.MainResults.ExecutedAccuracy
open Qatlib.Papers.MonteCarloInt20.MainResults.InnerOracle
open Qatlib.Papers.MonteCarloInt20.MainResults.NestedAccuracy
open Qatlib.Papers.MonteCarloInt20.MainResults.NestedBorn
open Qatlib.Papers.MonteCarloInt20.MainResults.NestedWord
open Qatlib.Papers.MonteCarloInt20.CostModels.NestedReceipts
open Qatlib.Papers.MonteCarloInt20.QaeLaw.CodePrecision
open scoped Classical

/-- A measurable partition of a probability space into equally weighted row cells
integrates any row-valued payoff as its uniform finite average. -/
theorem integral_eq_uniform_row_average {Ω J : Type} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (row : Ω → J) (payoff : J → ℝ)
    (hcell : ∀ j, MeasurableSet {x | row x = j})
    (hmass : ∀ j, μ.real {x | row x = j} = 1 / (Fintype.card J : ℝ)) :
    Integrable (payoff ∘ row) μ ∧
      (∫ x, payoff (row x) ∂μ) = (1 / (Fintype.card J : ℝ)) * ∑ j, payoff j := by
  let cell (j : J) : Ω → ℝ := Set.indicator {x | row x = j} (fun _ => payoff j)
  have hcellInt (j : J) : Integrable (cell j) μ :=
    (integrable_const (payoff j)).indicator (hcell j)
  have hsum : (payoff ∘ row) = fun x => ∑ j, cell j x := by
    funext x
    simp [cell, Set.indicator_apply, eq_comm]
  constructor
  · rw [hsum]
    exact integrable_finsetSum Finset.univ (fun j _ => hcellInt j)
  · change (∫ x, (payoff ∘ row) x ∂μ) = _
    rw [hsum, integral_finsetSum Finset.univ (fun j _ => hcellInt j), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show cell j = Set.indicator {x | row x = j} (fun _ => payoff j) from rfl,
      integral_indicator_const _ (hcell j), hmass j, smul_eq_mul]

/-- The effects of input rounding and inexact quantile evaluation propagate
through a term that is Lipschitz in its common and idiosyncratic arguments. -/
theorem quantile_term_error (term : ℝ → ℝ → ℝ) (Qc Qi : ℝ → ℝ)
    (Sc Si : Set ℝ) (Lc Li Kc Ki : NNReal)
    (hcommon : ∀ y, LipschitzWith Lc (fun x => term x y))
    (hidio : ∀ x, LipschitzWith Li (term x))
    (hQc : LipschitzOnWith Kc Qc Sc) (hQi : LipschitzOnWith Ki Qi Si)
    {u u' v v' zc zi δc δi κc κi : ℝ}
    (hu : u ∈ Sc) (hu' : u' ∈ Sc) (hv : v ∈ Si) (hv' : v' ∈ Si)
    (huc : |u - u'| ≤ δc) (hvi : |v - v'| ≤ δi)
    (hzc : |Qc u' - zc| ≤ κc) (hzi : |Qi v' - zi| ≤ κi) :
    |term (Qc u) (Qi v) - term zc zi| ≤
      (Lc : ℝ) * ((Kc : ℝ) * δc + κc) + (Li : ℝ) * ((Ki : ℝ) * δi + κi) := by
  have hc0 := hQc.dist_le_mul u hu u' hu'
  have hi0 := hQi.dist_le_mul v hv v' hv'
  simp only [Real.dist_eq] at hc0 hi0
  have hc : |Qc u - zc| ≤ (Kc : ℝ) * δc + κc :=
    (abs_sub_le _ (Qc u') _).trans
      (add_le_add (hc0.trans (mul_le_mul_of_nonneg_left huc Kc.coe_nonneg)) hzc)
  have hi : |Qi v - zi| ≤ (Ki : ℝ) * δi + κi :=
    (abs_sub_le _ (Qi v') _).trans
      (add_le_add (hi0.trans (mul_le_mul_of_nonneg_left hvi Ki.coe_nonneg)) hzi)
  have ht0 := (hcommon (Qi v)).dist_le_mul (Qc u) zc
  have ht1 := (hidio zc).dist_le_mul (Qi v) zi
  simp only [Real.dist_eq] at ht0 ht1
  exact (abs_sub_le _ (term zc (Qi v)) _).trans (add_le_add
    (ht0.trans (mul_le_mul_of_nonneg_left hc Lc.coe_nonneg))
    (ht1.trans (mul_le_mul_of_nonneg_left hi Li.coe_nonneg)))

/-- Under an equally weighted coupling, the continuous integral and the encoded
finite PRN target differ by the payoff Lipschitz constant times the sum of term
transport errors and the fixed-point error across the `2^d` coordinates. -/
theorem continuous_finite_target_error {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n s d p : ℕ}
    (row : Ω → Reg s) (hcell : ∀ j, MeasurableSet {x | row x = j})
    (hmass : ∀ j, μ.real {x | row x = j} = 1 / (2 : ℝ) ^ s)
    (a : (ZMod (2 ^ n))ˣ) (c seed : ZMod (2 ^ n))
    (termCode : Reg s → Reg d → ZMod (2 ^ n) → Fin (2 ^ p + 1))
    (actual : Reg s → Reg d → ZMod (2 ^ n) → ℝ)
    (ideal : Ω → Reg d → ℝ) (g : ℝ → ℝ) (L : NNReal) (hg : LipschitzWith L g)
    (hInt : Integrable (fun x => g (∑ i, ideal x i)) μ)
    (δ : Reg d → ℝ) (κ : ℝ)
    (hTransport : ∀ᵐ x ∂μ, ∀ i,
      |ideal x i - actual (row x) i (residue a c seed (row x) i)| ≤ δ i)
    (hCode : ∀ j i,
      |((termCode j i (residue a c seed j i)).val : ℝ) / (2 : ℝ) ^ p -
        actual j i (residue a c seed j i)| ≤ κ) :
    |finiteTarget a c seed termCode ((2 : ℝ) ^ d) g - ∫ x, g (∑ i, ideal x i) ∂μ| ≤
      (L : ℝ) * ∑ i, δ i + (L : ℝ) * (2 : ℝ) ^ d * κ := by
  let pay : Reg s → ℝ := fun j => g (∑ i, actual j i (residue a c seed j i))
  have hcard : (Fintype.card (Reg s) : ℝ) = (2 : ℝ) ^ s := by simp [Reg]
  obtain ⟨hPayInt, hPay⟩ :=
    integral_eq_uniform_row_average μ row pay hcell (by simpa only [hcard] using hmass)
  have hIntegral : (∫ x, pay (row x) ∂μ) = trueTarget a c seed actual g := by
    simpa only [hcard, trueTarget, pay] using hPay
  have hDiff : |(∫ x, g (∑ i, ideal x i) ∂μ) - trueTarget a c seed actual g| ≤
      (L : ℝ) * ∑ i, δ i := by
    have hPayInt' : Integrable (fun x => pay (row x)) μ := hPayInt
    rw [← hIntegral, ← integral_sub hInt hPayInt', ← Real.norm_eq_abs]
    have hlocal : ∀ᵐ x ∂μ, ‖g (∑ i, ideal x i) - pay (row x)‖ ≤ (L : ℝ) * ∑ i, δ i := by
      filter_upwards [hTransport] with x hx
      have h := hg.dist_le_mul (∑ i, ideal x i)
        (∑ i, actual (row x) i (residue a c seed (row x) i))
      simp only [Real.dist_eq, ← Finset.sum_sub_distrib] at h
      rw [Real.norm_eq_abs]
      refine h.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hx i)
    simpa using norm_integral_le_of_norm_le_const hlocal
  have hc := uniform_code_error a c seed termCode actual g L hg κ hCode
  calc
    _ ≤ |finiteTarget a c seed termCode ((2 : ℝ) ^ d) g - trueTarget a c seed actual g| +
        |trueTarget a c seed actual g - ∫ x, g (∑ i, ideal x i) ∂μ| := abs_sub_le _ _ _
    _ ≤ _ := by
      rw [add_comm, abs_sub_comm (trueTarget a c seed actual g)]
      exact add_le_add hDiff hc

/-- A finite-readout event keeps its success guarantee when its error window is
enlarged by a proved bound between the finite target and the continuous target. -/
theorem born_event_transfer_to_integral {I : Type} [Fintype I] [DecidableEq I]
    (ψ : Qatlib.Foundations.PureStateMath.QState I) (readout : I → ℝ)
    (finiteValue integralValue ε error success : ℝ)
    (hGap : |finiteValue - integralValue| ≤ error)
    (hFinite : success ≤ MeasureProb ψ (Finset.univ.filter fun i =>
      |readout i - finiteValue| ≤ ε)) :
    success ≤ MeasureProb ψ (Finset.univ.filter fun i =>
      |readout i - integralValue| ≤ ε + error) := by
  refine hFinite.trans (measureProb_mono ψ ?_)
  intro i hi
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  exact (abs_sub_le _ finiteValue _).trans (add_le_add (Finset.mem_filter.1 hi).2 hGap)

noncomputable local instance bodyDecision (n s d p : ℕ) : DecidableEq (BodyReg n s d p) :=
  instDecidableEqProd

noncomputable local instance dataDecision (n M : ℕ) (I : Type) [DecidableEq I] :
    DecidableEq ((Reg n × Inner M I) × Bool) := instDecidableEqProd

noncomputable local instance fullDecision (n M N : ℕ) (I : Type) [DecidableEq I] :
    DecidableEq (Inner N ((Reg n × Inner M I) × Bool)) := instDecidableEqProd

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The executed nested QAE word retains its `8 / π²` success probability
for an integral whose difference from the finite target has been bounded.
The model error adds directly to the existing finite QAE window. -/
theorem executed_continuous_target_accuracy {n s d p : ℕ} (hd : 0 < d)
    (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) (hEven : 2 ∣ M)
    (a : (ZMod (2 ^ n))ˣ) (c seed : ZMod (2 ^ n))
    (termCode : Reg s → Reg d → ZMod (2 ^ n) → Fin (2 ^ p + 1))
    (g gp : ℝ → ℝ) (K : NNReal)
    (hg : ∀ x, HasDerivAt g (gp x) x) (hgp : LipschitzWith K gp)
    (hrange : ∀ k : Fin M, g ((2 : ℝ) ^ d * aeEstimate M k) ∈ Set.Icc (0 : ℝ) 1)
    (target modelError : ℝ)
    (hGap : |finiteTarget a c seed termCode ((2 : ℝ) ^ d) g - target| ≤ modelError) :
    let ψ : Qatlib.Foundations.PureStateMath.QState (OuterReg s M N (BodyReg n s d p)) :=
      ApplyGate
        (wordEval (G := Matrix (OuterReg s M N (BodyReg n s d p))
          (OuterReg s M N (BodyReg n s d p)) ℂ)
          (nestedWord s M N (by omega) (innerBody a c seed termCode) (bodySeed n s d p seed)
            (fun _ => bodyGood n s d p) ((2 : ℝ) ^ d) g))
        (Qatlib.Foundations.PureStateMath.Ket
          (innerSeed N (by omega) ((ZeroStr s, innerSeed M (by omega) (bodySeed n s d p seed)), false)))
    8 / Real.pi ^ 2 ≤ MeasureProb ψ (Finset.univ.filter fun z =>
      |aeEstimate N z.1 - target| ≤
        (outerWindow N (finiteMean M hM a c seed termCode ((2 : ℝ) ^ d) g) +
          finiteBudget M a c seed termCode ((2 : ℝ) ^ d) gp K) + modelError) := by
  intro ψ
  exact born_event_transfer_to_integral ψ (fun z => aeEstimate N z.1)
    (finiteTarget a c seed termCode ((2 : ℝ) ^ d) g) target
    (outerWindow N (finiteMean M hM a c seed termCode ((2 : ℝ) ^ d) g) +
      finiteBudget M a c seed termCode ((2 : ℝ) ^ d) gp K) modelError (8 / Real.pi ^ 2) hGap
    (executed_finite_accuracy hd M N hM hN hEven a c seed termCode ((2 : ℝ) ^ d) g gp K hg hgp hrange)

end Qatlib.Papers.MonteCarloInt20
