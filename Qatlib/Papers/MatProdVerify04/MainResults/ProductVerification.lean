/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.MatProdVerify04.MainResults.MarkedCombine
public import Qatlib.Papers.MatProdVerify04.MainResults.JohnsonUpper
public import Qatlib.Concepts.Search.Walks.WalkSearch.Detection.CorrectedSzegedyDetector
import Qatlib.Concepts.Search.Walks.WalkSearch.WalkDetector.SzegedyTheorem4WalkOracleQuan
import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.CubeQueryDefs

/-!
# Product verification with a Johnson walk

For [BuhrmanSpalek2006], Theorem 6, an ideal marker detects windows containing a wrong entry.
On the nondegenerate Johnson range the gap and a single-entry marked-fraction bound follow
from the input. Independent executions of the random-power detector give one-sided error.
The resource bounds count ideal row preparations, window markers and fixed detector
macros. Implementing the markers via coherent payload updates is outside this model.
-/

@[expose] public section

namespace Qatlib.Papers.MatProdVerify04.MainResults

open Matrix
open scoped BigOperators Classical
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.WalkSearch.TwoLevelLower
open Qatlib.Concepts.WalkSearch.ProjectorCS
open Qatlib.Concepts.WalkSearch.Detection
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Papers.ClawFinding07.MainResults.Spectral
open Qatlib.Papers.MatProdVerify04.MainResults

/-- The walk vertices are pairs of size-`k` row and column subsets. -/
abbrev ProductWindow (n k : ℕ) := JohnsonVertex n k × JohnsonVertex n k

/-- A rectangular window is incorrect when some entry disagrees with the product. -/
def wrongInWindow {n : ℕ} {R : Type*} [Semiring R]
    (A B C : Matrix (Fin n) (Fin n) R) (rs cs : Finset (Fin n)) : Prop :=
  ∃ r ∈ rs, ∃ c ∈ cs, (A * B) r c ≠ C r c

/-- Mark every Johnson vertex pair whose window contains a wrong entry. -/
noncomputable def incorrectWindows {n k : ℕ} {R : Type*} [Semiring R]
    (A B C : Matrix (Fin n) (Fin n) R) : Finset (ProductWindow n k) :=
  @Finset.filter _ (fun w : ProductWindow n k => wrongInWindow A B C w.1.val w.2.val)
    (fun w => Classical.propDecidable (wrongInWindow A B C w.1.val w.2.val)) Finset.univ

/-- A correct product marks no windows. -/
theorem incorrect_windows_eq_empty_of_eq {n k : ℕ} {R : Type*} [Semiring R]
    {A B C : Matrix (Fin n) (Fin n) R} (heq : A * B = C) :
    incorrectWindows (k := k) A B C = ∅ := by
  classical
  ext w
  simp [incorrectWindows, wrongInWindow, heq]

/-- A uniform distribution on pairs of size-`k` subsets is uniform on the Johnson product. -/
private theorem product_window_fraction {n k : ℕ} (hkn : k ≤ n)
    (P : Finset (Fin n) → Finset (Fin n) → Prop) :
    markedFraction (Finset.univ.filter (fun w : ProductWindow n k => P w.1.val w.2.val)) =
      eventMass (uniformWindow k k (by simpa using hkn) (by simpa using hkn))
        (fun w => P w.1 w.2) := by
  classical
  let e : ProductWindow n k ↪ Finset (Fin n) × Finset (Fin n) :=
    ⟨fun w => (w.1.val, w.2.val), fun a b h =>
      Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))⟩
  let T := ((Finset.univ : Finset (Fin n)).powersetCard k).product
    ((Finset.univ : Finset (Fin n)).powersetCard k)
  have hmap : (Finset.univ : Finset (ProductWindow n k)).map e = T := by
    ext w
    have hmem : w ∈ T ↔
        w.1 ∈ (Finset.univ : Finset (Fin n)).powersetCard k ∧
        w.2 ∈ (Finset.univ : Finset (Fin n)).powersetCard k := Finset.mem_product
    rw [Finset.mem_map]
    constructor
    · rintro ⟨a, _, rfl⟩
      exact hmem.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, a.1.property⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, a.2.property⟩⟩
    · intro hw
      obtain ⟨h₁, h₂⟩ := hmem.mp hw
      exact ⟨(⟨w.1, (Finset.mem_powersetCard.mp h₁).2⟩,
        ⟨w.2, (Finset.mem_powersetCard.mp h₂).2⟩), Finset.mem_univ _, rfl⟩
  have hfilter : (Finset.univ.filter (fun w : ProductWindow n k => P w.1.val w.2.val)).map e =
      T.filter (fun w => P w.1 w.2) := by
    rw [← hmap, Finset.filter_map]
    rfl
  have hcard : T.card = Fintype.card (ProductWindow n k) := by
    rw [← hmap, Finset.card_map, Finset.card_univ]
  unfold markedFraction uniformWindow
  rw [uniformOn_eventMass]
  change _ = ((T.filter (fun w => P w.1 w.2)).card : ℝ) / T.card
  rw [← hfilter, Finset.card_map, hcard]

/-- A marked window has probability at least `(k/n)^2` as soon as one product entry is wrong. -/
theorem incorrect_window_fraction_lower {n k : ℕ} {R : Type*} [Semiring R]
    {A B C : Matrix (Fin n) (Fin n) R} (hn : 0 < n) (hkn : k ≤ n) (hne : A * B ≠ C) :
    ((k : ℝ) / n) ^ 2 ≤ markedFraction (incorrectWindows (k := k) A B C) := by
  classical
  have hw : ∃ r c, (A * B) r c ≠ C r c := by
    by_contra! hc
    exact hne (Matrix.ext hc)
  obtain ⟨r, c, hrc⟩ := hw
  have hk' : k ≤ Fintype.card (Fin n) := by simpa using hkn
  have hn' : 0 < Fintype.card (Fin n) := by simpa using hn
  have hs : eventMass (uniformWindow k k hk' hk')
      (fun w => r ∈ w.1 ∧ c ∈ w.2) = ((k : ℝ) / n) ^ 2 := by
    rw [eventMass_window_eq k k hk' hk' (fun rs cs => r ∈ rs ∧ c ∈ cs)]
    have hrow (cs : Finset (Fin n)) :
        eventMass (uniformSubset k hk') (fun rs => r ∈ rs ∧ c ∈ cs) =
          if c ∈ cs then (k : ℝ) / n else 0 := by
      by_cases hc : c ∈ cs
      · simpa [hc] using uniformSubset_mem_mass k hk' hn' r
      · simp [eventMass, hc]
    simp_rw [hrow]
    simp only [mul_ite, mul_zero, ← Finset.sum_filter]
    rw [← Finset.sum_mul]
    change eventMass (uniformSubset k hk') (fun cs => c ∈ cs) * ((k : ℝ) / n) = _
    rw [uniformSubset_mem_mass k hk' hn' c, Fintype.card_fin, pow_two]
  calc
    ((k : ℝ) / n) ^ 2 = _ := hs.symm
    _ ≤ eventMass (uniformWindow k k hk' hk') (fun w => wrongInWindow A B C w.1 w.2) :=
      eventMass_mono _ (fun _ hw => ⟨r, hw.1, c, hw.2, hrc⟩)
    _ = markedFraction (incorrectWindows A B C) :=
      (product_window_fraction hkn (wrongInWindow A B C)).symm

/-- The transition matrix of the independent row and column Johnson moves. -/
noncomputable def productWindowChain (n k : ℕ) : ProductWindow n k → ProductWindow n k → ℝ :=
  chainProduct (johnsonChain n k) (johnsonChain n k)

/-- The Johnson contraction certificate implies the quadratic-form gap used by the detector. -/
theorem product_window_detector_gap {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    SymmetricChainGap (productWindowChain n k) (1 / (2 * (k : ℝ))) := by
  let δ : ℝ := 1 / (2 * (k : ℝ))
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ : δ ≤ 1 := by dsimp [δ]; apply (div_le_iff₀ (by positivity)).2; linarith
  obtain ⟨hP, hsym, hbound⟩ := (product_johnson_gap_order hn hk hkn).1
  refine ⟨hP, hsym, fun v hv => ?_⟩
  let P := productWindowChain n k
  let w : ProductWindow n k → ℝ := fun x => ∑ y, P x y * v y
  let q : ℝ := ∑ x, v x ^ 2
  let s : ℝ := ∑ x, v x * w x
  have hw : ∑ x, w x ^ 2 ≤ (1 - δ) ^ 2 * q := hbound v hv
  have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : s ^ 2 ≤ q * ∑ x, w x ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  have hsq : s ^ 2 ≤ ((1 - δ) * q) ^ 2 := by
    calc
      _ ≤ q * ((1 - δ) ^ 2 * q) := hcs.trans (mul_le_mul_of_nonneg_left hw hq)
      _ = _ := by ring
  have hs : s ≤ (1 - δ) * q := by
    have hright := mul_nonneg (sub_nonneg.mpr hδ) hq
    exact (le_abs_self s).trans (by simpa [abs_of_nonneg hright] using sq_le_sq.mp hsq)
  simpa only [q, s, w, Finset.mul_sum, mul_assoc, P, δ] using hs

/-- The mean rejection probability over uniformly sampled positive detector powers. -/
noncomputable def meanRejection {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix (I × I) (I × I) ℂ) (S : Finset I) (j : I) (L : ℕ) : ℝ :=
  (∑ a : Fin L, detectionProbability U S j (a.val + 1)) / L

/-- The uniform first register and three fixed input registers form a normalized state. -/
private theorem detection_start_normalized {I : Type} [Fintype I] [DecidableEq I] (j : I) :
    Normalized (detectionStart j) := by
  let _ : Nonempty I := ⟨j⟩
  have hpos : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  simp [Normalized, DetectionSpace, Fintype.sum_prod_type, detectionStart, chainUniform]
  simp [apply_ite (fun z : ℂ => ‖z‖ ^ 2), hpos.ne']

/-- Randomizing the power of the unitary detector gives a valid Bernoulli rejection law. -/
theorem mean_rejection_mem_Icc {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix (I × I) (I × I) ℂ) (S : Finset I) (j : I) {L : ℕ}
    (hU : U ∈ unitaryGroup (I × I) ℂ) (hL : 0 < L) :
    meanRejection U S j L ∈ Set.Icc 0 1 := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => measureProb_nonneg _ _) hLR.le, ?_⟩
  apply (div_le_iff₀ hLR).2
  rw [one_mul]
  calc
    _ ≤ ∑ _a : Fin L, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      apply measureProb_le_one
      exact normalized_applyGate (detectionProgram_unitary U S j (a.val + 1) hU)
        (detection_start_normalized j)
    _ = _ := by simp

/-- The distribution of the rejection flag for one matrix verification trial. -/
noncomputable def productRejectionTrial {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix (I × I) (I × I) ℂ) (S : Finset I) (j : I) {L : ℕ}
    (hU : U ∈ unitaryGroup (I × I) ℂ) (hL : 0 < L) : FinDist Bool :=
  Qatlib.Concepts.ProbabilityCore.Concentration.bernoulliLaw (meanRejection U S j L)
    (mean_rejection_mem_Icc U S j hU hL)

/-- The verifier accepts equality exactly when all 128 independently sampled rejection flags
are false. For a valid product its acceptance mass is one. For a wrong product it is at most
one third, with a depth cutoff fixed solely by the dimensions. The last conjunct bounds
the three macro counts in the same executions. -/
theorem product_verification_correct_and_counted {n k : ℕ} {R : Type*} [Semiring R]
    (A B C : Matrix (Fin n) (Fin n) R) (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    ∃ (j : ProductWindow n k)
      (U : Matrix (ProductWindow n k × ProductWindow n k)
        (ProductWindow n k × ProductWindow n k) ℂ)
      (hU : U ∈ unitaryGroup _ ℂ),
      (∀ i, U *ᵥ TensorState (Ket i) (Ket j) = SzegedyIsometry (productWindowChain n k) *ᵥ Ket i) ∧
      let δ : ℝ := 1 / (2 * (k : ℝ))
      let ε : ℝ := ((k : ℝ) / n) ^ 2
      let L := ⌈1000 / Real.sqrt (δ * ε)⌉₊
      ∃ hL : 0 < L,
        let accept := (productRejectionTrial U (incorrectWindows A B C) j hU hL).probEvent
          (L := 128) (fun flags => ∀ i, flags i = false)
        (A * B = C → accept = 1) ∧
        (A * B ≠ C → accept ≤ 1 / 3) ∧
        ∀ powers : Fin 128 → Fin L,
          (∑ a : Fin 128, (detectionCounts (detectionProgram j ((powers a).val + 1))).1)
            ≤ 128 * (4 * L + 1) ∧
          (∑ a : Fin 128, (detectionCounts (detectionProgram j ((powers a).val + 1))).2.1)
            ≤ 128 * (4 * L + 1) ∧
          (∑ a : Fin 128, (detectionCounts (detectionProgram j ((powers a).val + 1))).2.2)
            ≤ 128 * (4 * L + 2) := by
  classical
  let _ : Nonempty (JohnsonVertex n k) := johnsonVertex_nonempty (by omega)
  let j : ProductWindow n k := Classical.choice inferInstance
  let I := ProductWindow n k
  let P := productWindowChain n k
  let δ : ℝ := 1 / (2 * (k : ℝ))
  let ε : ℝ := ((k : ℝ) / n) ^ 2
  let L := ⌈1000 / Real.sqrt (δ * ε)⌉₊
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd0 : 0 < δ := by dsimp [δ]; positivity
  have hd1 : δ ≤ 1 := by dsimp [δ]; apply (div_le_iff₀ (by positivity)).2; linarith
  have he0 : 0 < ε := by dsimp [ε]; positivity
  have hcut : 1000 / Real.sqrt (δ * ε) ≤ (L : ℝ) := Nat.le_ceil _
  have hL : 0 < L := by
    have hpos : (0 : ℝ) < 1000 / Real.sqrt (δ * ε) := by positivity
    exact_mod_cast hpos.trans_le hcut
  have hgap : SymmetricChainGap P δ := product_window_detector_gap hn hk hkn
  obtain ⟨U, hU, hp⟩ :=
    Qatlib.Concepts.WalkSearch.WalkDetector.szegedyTheorem4WalkOracle I P j hgap.1
  refine ⟨j, U, hU, hp, hL, ?_, ?_, ?_⟩
  · intro he
    rw [probEvent_allFail]
    change (1 - meanRejection U (incorrectWindows A B C) j L) ^ 128 = _
    rw [incorrect_windows_eq_empty_of_eq he]
    unfold meanRejection
    simp_rw [corrected_szegedy_empty_mark_one_sided I P j U _ hgap.1 hgap.2.1 hU hp]
    simp
  · intro he
    have hfrac : ε ≤ markedFraction (incorrectWindows A B C : Finset I) :=
      incorrect_window_fraction_lower (by omega) (by omega) he
    have hp32 : 1 / 32 ≤ meanRejection U (incorrectWindows A B C) j L :=
      (corrected_szegedy_actual_random_power_detection I P _ δ ε L j U
        hd0 hd1 hgap he0 hfrac hL hcut hU hp).1
    rw [probEvent_allFail]
    change (1 - meanRejection U (incorrectWindows A B C) j L) ^ 128 ≤ _
    have hp1 := (mean_rejection_mem_Icc U (incorrectWindows A B C) j hU hL).2
    calc
      _ ≤ (31 / 32 : ℝ) ^ 128 :=
        pow_le_pow_left₀ (sub_nonneg.mpr hp1) (by linarith) _
      _ ≤ _ := by norm_num
  · intro powers
    have hsum (b : ℕ) :
        (∑ a : Fin 128, (4 * ((powers a).val + 1) + b)) ≤ 128 * (4 * L + b) := by
      calc
        _ ≤ ∑ _a : Fin 128, (4 * L + b) := by
          apply Finset.sum_le_sum
          intro a _
          have h := (powers a).isLt
          change (powers a).val < L at h
          omega
        _ = _ := by simp
    simp only [detectionProgram_actual_counts]
    exact ⟨hsum 1, hsum 1, hsum 2⟩

end Qatlib.Papers.MatProdVerify04.MainResults
