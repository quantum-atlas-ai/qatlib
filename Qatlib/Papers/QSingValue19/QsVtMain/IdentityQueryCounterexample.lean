/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Transforms.QsvtCore.QueryLowerBound.ScalarSignalQueryBounds

@[expose] public section

/-!
# Identity response counterexample to the printed QSVT lower bound

[GilyenSuLowWiebe2019], Theorem 73 in the [full version](https://arxiv.org/pdf/1806.01838v1#page=60)
uses the reversed error endpoints in equations (68) and (75). The same expressions occur in
[Gilyén's thesis, Theorem 3.5.1](https://pure.uva.nl/ws/files/35292358/Thesis.pdf#page=128).
The identity response forwards the input block encoding with one oracle call. The printed
expression already exceeds ten for two nonnegative scalar signals. The corrected expression
uses the nonnegative scalar setting of
`Qatlib.Concepts.QsvtCore.QueryLowerBound.scalar_signal_safe_leakage_query_lower_bound_corrected`.
-/

open Filter Matrix
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open scoped Topology Matrix.Norms.L2Operator

namespace Qatlib.Papers.QSingValue19

/-- The word that calls the unknown oracle once in the forward direction. -/
def identityQueryWord (W : Type) : List (AdjointStep W) := [.forward]

/-- Returning an exact normalized block encoding realizes the identity response uniformly
with one query, for any nonnegative error tolerance. -/
theorem identity_response_one_query {W I : Type} [Fintype W] [DecidableEq W] [Fintype I]
    [DecidableEq I]
    (A : Matrix I I ℂ) (U : Matrix W W ℂ) (L R : Matrix W I ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (h : BlockEncoding A U L R 1 0) :
    WellFormedAdjointCircuit (identityQueryWord W) ∧
      adjointQueryCount (identityQueryWord W) = 1 ∧
      BlockEncoding A (evaluate U (identityQueryWord W)) L R 1 ε := by
  refine ⟨(WellFormedAdjointCircuit.forward_cons_iff _).mpr
    WellFormedAdjointCircuit.nil, rfl, ?_⟩
  simpa [identityQueryWord, evaluate, instructionMatrix] using h.mono hε

/-- The numerator of the printed equation (68) with identity response, first signal
`1/2`, and error tolerance `1/10`. -/
noncomputable def printedIdentityNumerator (y : ℝ) : ℝ :=
  max (1 / 2 - y - 2 * (1 / 10))
    (Real.sqrt (1 - (y - 1 / 10)^2) - Real.sqrt (1 - (1 / 2 + 1 / 10 : ℝ)^2))

/-- The printed equation (68) for the identity response at distinct signals `1/2`
and `y` in the ordered interval `[1/5, 1/2)`. -/
noncomputable def printedIdentityBound (y : ℝ) : ℝ :=
  printedIdentityNumerator y / scalarSignalDistance (1 / 2) y

/-- The corrected nonnegative bound at the same identity response and error tolerance. -/
noncomputable def correctedIdentityBound (y : ℝ) : ℝ :=
  max (max 0 (|(1 / 2 : ℝ) - y| - 2 * (1 / 10)))
    (Real.sqrt (1 - (y + 1 / 10)^2) - Real.sqrt (1 - (1 / 2 - 1 / 10 : ℝ)^2)) /
    scalarSignalDistance (1 / 2) y

/-- The corrected expression bounds the query count of any well-formed scalar-signal word
that encodes the identity at the two specified inputs to tolerance `1/10`. -/
theorem corrected_identity_bound_le_query_count {W I : Type} [Fintype W] [DecidableEq W]
    [Fintype I] [DecidableEq I] [Nonempty I] (L R : Matrix (Bool × W) I ℂ)
    (word : List (AdjointStep (Bool × W))) (hw : WellFormedAdjointCircuit word)
    {y : ℝ} (hy₀ : 1 / 5 ≤ y) (hy₁ : y < 1 / 2)
    (hx : BlockEncoding (((1 / 2 : ℝ) : ℂ) • (1 : Matrix I I ℂ))
      (evaluate (scalarSignalLift W (1 / 2)) word) L R 1 (1 / 10))
    (hy : BlockEncoding ((y : ℂ) • (1 : Matrix I I ℂ))
      (evaluate (scalarSignalLift W y) word) L R 1 (1 / 10)) :
    correctedIdentityBound y ≤ (adjointQueryCount word : ℝ) := by
  have hy' : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine scalar_signal_safe_leakage_query_lower_bound_corrected W I L R word (1 / 2) y
    (1 / 2) y (1 / 10) hx.left_isometry hx.right_isometry hw (by norm_num) hy'
    (ne_of_gt hy₁) (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) ?_ ?_
  · simpa only [one_smul] using hx.error_le
  · simpa only [one_smul] using hy.error_le

/-- On the ordered interval the corrected bound is the signal-gap bound below `3/10`
and is zero from `3/10` onward. -/
theorem corrected_identity_bound_piecewise {y : ℝ} (hy₀ : 1 / 5 ≤ y) (hy₁ : y < 1 / 2) :
    correctedIdentityBound y =
      if y < 3 / 10 then (3 / 10 - y) / scalarSignalDistance (1 / 2) y else 0 := by
  unfold correctedIdentityBound
  rw [abs_of_pos (sub_pos.mpr hy₁)]
  have hgap : (1 / 2 : ℝ) - y - 2 * (1 / 10) = 3 / 10 - y := by ring
  rw [hgap]
  norm_num only [show (1 - (1 / 2 - 1 / 10 : ℝ)^2) = 21 / 25 by norm_num]
  by_cases hy : y < 3 / 10
  · rw [ite_eq_left hy, max_eq_right (sub_nonneg.mpr hy.le), max_eq_left]
    have hrad : 0 ≤ 1 - (y + 1 / 10)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ y + 1 / 10 by linarith)
        (show 0 ≤ 3 / 10 - y by linarith)]
    have hbase : (9 / 10 : ℝ) ≤ Real.sqrt (21 / 25) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    have hs := Real.sq_sqrt hrad
    have ht := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21 / 25)
    have hproduct := mul_nonneg (show 0 ≤ 3 / 10 - y by linarith)
      (show 0 ≤ 2 * Real.sqrt (21 / 25) + (3 / 10 - y) - (y + 1 / 2) by linarith)
    apply sub_le_iff_le_add.mpr
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith : 0 ≤ 3 / 10 - y + Real.sqrt (21 / 25))).1
    nlinarith only [hs, ht, hproduct]
  · have hsig : 3 / 10 - y ≤ 0 := sub_nonpos.mpr (le_of_not_gt hy)
    have hleak : Real.sqrt (1 - (y + 1 / 10)^2) - Real.sqrt (21 / 25) ≤ 0 := by
      apply sub_nonpos.mpr (Real.sqrt_le_sqrt _)
      nlinarith [mul_nonneg (show 0 ≤ y - 3 / 10 by linarith)
        (show 0 ≤ y + 1 / 2 by linarith)]
    rw [ite_eq_right hy, max_eq_left hsig, max_eq_left hleak, zero_div]

/-- The printed formula at `(x,y,ε)=(1/2,49/100,1/10)` exceeds ten, while the
corrected formula gives zero. The same one-query word encodes the identity
uniformly over the entire scalar promise interval. -/
theorem identity_response_refutes_printed_bound :
    adjointQueryCount (identityQueryWord (Bool × Unit)) = 1 ∧
    (∀ z ∈ Set.Icc (0 : ℝ) 1,
      BlockEncoding ((z : ℂ) • (1 : Matrix Unit Unit ℂ))
        (evaluate (scalarSignalLift Unit z) (identityQueryWord (Bool × Unit)))
        (encodingFiber false) (encodingFiber false) 1 (1 / 10)) ∧
    10 < printedIdentityBound (49 / 100) ∧ correctedIdentityBound (49 / 100) = 0 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro z hz
    have h := (scalar_signal_actual_encoding z ⟨by linarith [hz.1], hz.2⟩).2.2.2 Unit
    exact (identity_response_one_query _ _ _ _ (1 / 10) (by norm_num)
      (Qatlib.Concepts.BlockEncoding.ProjectedUnitaryEncoding.toBlockEncoding h)).2.2
  · have hdist := scalar_signal_exact_distance_and_central_lipschitz (1 / 2) (49 / 100)
      (by norm_num) (by norm_num)
    apply (lt_div_iff₀ (hdist.2.2.2.1 (by norm_num))).2
    have hxlow : (866 / 1000 : ℝ) < Real.sqrt (3 / 4) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hxy : Real.sqrt (3 / 4 : ℝ) ≤ Real.sqrt (7599 / 10000) :=
      Real.sqrt_le_sqrt (by norm_num)
    have hyhigh : Real.sqrt (7599 / 10000 : ℝ) < 872 / 1000 :=
      (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
    have hd2 := scalarSignalDistance_sq (1 / 2) (49 / 100)
    rw [show (1 - (1 / 2 : ℝ)^2) = 3 / 4 by norm_num,
      show (1 - (49 / 100 : ℝ)^2) = 7599 / 10000 by norm_num,
      show ((1 / 2 : ℝ) - 49 / 100)^2 = 1 / 10000 by norm_num] at hd2
    have hd : scalarSignalDistance (1 / 2) (49 / 100) < 12 / 1000 := by
      apply (sq_lt_sq₀ (scalarSignalDistance_nonneg _ _) (by norm_num)).1
      nlinarith only [hd2, hxy, hxlow, hyhigh,
        mul_nonneg (sub_nonneg.mpr hxy)
          (show 0 ≤ 6 / 1000 - (Real.sqrt (7599 / 10000 : ℝ) - Real.sqrt (3 / 4)) by linarith)]
    have hroot : (92 / 100 : ℝ) < Real.sqrt (8479 / 10000) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hfour : Real.sqrt (16 / 25 : ℝ) = 4 / 5 := by
      rw [show (16 / 25 : ℝ) = (4 / 5)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    apply lt_of_lt_of_le _ (le_max_right _ _)
    norm_num only [show (1 - (49 / 100 - 1 / 10 : ℝ)^2) = 8479 / 10000 by norm_num,
      show (1 - (1 / 2 + 1 / 10 : ℝ)^2) = 16 / 25 by norm_num, hfour]
    linarith
  · rw [corrected_identity_bound_piecewise (by norm_num) (by norm_num), ite_eq_right (by norm_num)]

/-- The printed lower bound tends to positive infinity as the second signal approaches
the first from below, with the error tolerance held fixed. -/
theorem printed_identity_bound_tendsto_atTop :
    Tendsto printedIdentityBound (𝓝[<] (1 / 2 : ℝ)) atTop := by
  have hn : Continuous printedIdentityNumerator := by
    unfold printedIdentityNumerator
    fun_prop
  have hnpos : 0 < printedIdentityNumerator (1 / 2) := by
    apply lt_of_lt_of_le _ (le_max_right _ _)
    apply sub_pos.mpr
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let c := printedIdentityNumerator (1 / 2) / 2
  have hc : 0 < c := half_pos hnpos
  have hnlim : Tendsto printedIdentityNumerator (𝓝[<] (1 / 2 : ℝ))
      (𝓝 (printedIdentityNumerator (1 / 2))) := hn.continuousAt.continuousWithinAt
  have hnum : ∀ᶠ y in 𝓝[<] (1 / 2 : ℝ), c < printedIdentityNumerator y :=
    hnlim.eventually (lt_mem_nhds (half_lt_self hnpos))
  have hd : Continuous (scalarSignalDistance (1 / 2)) := by
    unfold scalarSignalDistance
    fun_prop
  have hzero : scalarSignalDistance (1 / 2) (1 / 2) = 0 := by simp [scalarSignalDistance]
  have hdlim : Tendsto (scalarSignalDistance (1 / 2)) (𝓝[<] (1 / 2 : ℝ)) (𝓝 0) := by
    rw [← hzero]
    exact hd.continuousAt.continuousWithinAt
  refine tendsto_atTop.2 fun M => ?_
  have hM : 0 < max M 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hsmall : ∀ᶠ y in 𝓝[<] (1 / 2 : ℝ), scalarSignalDistance (1 / 2) y < c / max M 1 :=
    hdlim.eventually (gt_mem_nhds (div_pos hc hM))
  filter_upwards [hnum, hsmall, Ioo_mem_nhdsLT (by norm_num : (1 / 5 : ℝ) < 1 / 2)]
    with y hyn hys hy
  have hy' : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hdist := (scalar_signal_exact_distance_and_central_lipschitz _ _ (by norm_num) hy').2.2.2.1
    (ne_of_gt hy.2)
  refine (le_max_left M 1).trans (le_of_lt ((lt_div_iff₀ hdist).mpr ?_))
  exact lt_of_lt_of_le (by simpa only [mul_comm] using (lt_div_iff₀ hM).mp hys) hyn.le

end Qatlib.Papers.QSingValue19
