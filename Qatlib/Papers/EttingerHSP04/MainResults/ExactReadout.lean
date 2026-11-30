/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.EttingerHSP04.MainResults.EttingerHSP04MainResults
public import Qatlib.Papers.EttingerHSP04.MainResults.ExactTest
public import Qatlib.Papers.EttingerHSP04.MainResults.SampleBudget
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# Exact subgroup readout from coherent tests

The readout of [EttingerHoyerKnill2004], Section 2.2, starts with one normalized
test state per hidden subgroup. A diagonally accurate family determines a single
ancilla rotation for each candidate and each decision predicate. The preparation,
its inverse, and the final preparation are counted separately.

The test states and their diagonal accuracy are inputs to this module.
-/

namespace Qatlib.Papers.EttingerHSP04.MainResults

open Qatlib.Papers.EttingerHSP04.MainResults
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

variable {r : ℕ} {Ω : Type*} [Fintype Ω]

/-- Candidate probabilities, indexed by the actual subgroup in each row. -/
noncomputable def testMatrix (ψ : Fin r → QState (Fin r × Ω)) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => outcomeProb (ψ i) j

/-- Measuring the candidate register of a normalized test state gives a stochastic row. -/
theorem testMatrix_row_sum (ψ : Fin r → QState (Fin r × Ω)) (i : Fin r)
    (hψ : Normalized (ψ i)) : ∑ j, testMatrix ψ i j = 1 := by
  classical
  simp only [testMatrix, outcomeProb]
  rw [Finset.sum_comm]
  simpa using (show (∑ p, ‖ψ i p‖ ^ 2) = 1 from hψ)

/-- Diagonal accuracy of the test gives the entrywise bound on the correction matrix. -/
theorem testMatrix_correction_bound (ψ : Fin r → QState (Fin r × Ω))
    (hn : ∀ i, Normalized (ψ i))
    (hd : ∀ i, 1 - ((r : ℝ)⁻¹) ^ 2 ≤ testMatrix ψ i i) :
    ∀ i j, |(1 - testMatrix ψ) i j| ≤ ((r : ℝ)⁻¹) ^ 2 := by
  classical
  have hpos : ∀ i j, 0 ≤ testMatrix ψ i j := by
    intro i j
    unfold testMatrix outcomeProb
    exact Finset.sum_nonneg fun p _ => by split_ifs <;> positivity
  intro i j
  have hdiag := hd i
  have hsum := testMatrix_row_sum ψ i (hn i)
  have hle : testMatrix ψ i i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => hpos i k) (Finset.mem_univ i)
  by_cases hij : i = j
  · subst j
    simpa [Matrix.sub_apply, Matrix.one_apply, abs_of_nonneg (sub_nonneg.mpr hle)] using
      (show 1 - testMatrix ψ i i ≤ ((r : ℝ)⁻¹) ^ 2 by linarith)
  · have hoff : testMatrix ψ i j ≤ ∑ k ∈ Finset.univ.erase i, testMatrix ψ i k :=
      Finset.single_le_sum (fun k _ => hpos i k)
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
    have hsplit := Finset.sum_erase_add (Finset.univ : Finset (Fin r))
      (testMatrix ψ i) (Finset.mem_univ i)
    rw [hsum] at hsplit
    simpa [Matrix.sub_apply, Matrix.one_apply, hij, abs_of_nonneg (hpos i j)] using
      (show testMatrix ψ i j ≤ ((r : ℝ)⁻¹) ^ 2 by linarith)

/-- A correction that contracts the sum of absolute values has an invertible identity complement. -/
theorem correction_surjective (hr : 1 < r) (Δ : Matrix (Fin r) (Fin r) ℝ)
    (hΔ : ∀ i j, |Δ i j| ≤ ((r : ℝ)⁻¹) ^ 2) :
    Function.Surjective (1 - Δ : Matrix (Fin r) (Fin r) ℝ).mulVec := by
  classical
  change Function.Surjective (1 - Δ : Matrix (Fin r) (Fin r) ℝ).mulVecLin
  apply LinearMap.injective_iff_surjective.mp
  apply LinearMap.ker_eq_bot.mp
  rw [Matrix.ker_mulVecLin_eq_bot_iff]
  intro v hv
  have hfix : v = Δ.mulVec v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    exact hv
  let S := ∑ i, |v i|
  have hr' : (1 : ℝ) < r := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hS : S ≤ (r : ℝ)⁻¹ * S := calc
    _ ≤ ∑ i : Fin r, ((r : ℝ)⁻¹) ^ 2 * S := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.mul_sum, congrFun hfix i]
      change |∑ j, Δ i j * v j| ≤ _
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hΔ i j) (abs_nonneg _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
  have hnon : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hzero : S = 0 := by
    have hinv : (r : ℝ)⁻¹ < 1 := (inv_lt_one_iff₀).mpr (Or.inr hr')
    by_contra h
    exact (not_lt_of_ge hS) (by simpa using mul_lt_mul_of_pos_right hinv (lt_of_le_of_ne hnon
      (Ne.symm h)))
  ext i
  have hi : |v i| ≤ S := Finset.single_le_sum (fun j _ => abs_nonneg (v j))
    (Finset.mem_univ i)
  exact abs_eq_zero.mp (le_antisymm (hzero ▸ hi) (abs_nonneg _))

/-- The marked ancilla component after controlled rotations from the zero ancilla state. -/
noncomputable def rotatedOne (x : Fin r → ℝ) (ψ : QState (Fin r × Ω)) :
    QState (Fin r × Ω) :=
  fun p => (Real.sqrt (x p.1) : ℂ) * ψ p

/-- A reflection about the prepared state after flipping the marked ancilla has this
coefficient on the marked component. Its expression uses the marked Born weight. -/
noncomputable def amplifiedOne (x : Fin r → ℝ) (ψ : QState (Fin r × Ω)) :
    QState (Fin r × Ω) :=
  let a := rotatedOne x ψ
  fun p => ((3 - 4 * ∑ q, ‖a q‖ ^ 2 : ℝ) : ℂ) * a p

/-- The Born weight of the controlled rotation is the candidate row applied to the rotation
parameters. -/
theorem rotatedOne_weight (x : Fin r → ℝ) (hx : ∀ j, 0 ≤ x j)
    (ψ : QState (Fin r × Ω)) :
    (∑ p, ‖rotatedOne x ψ p‖ ^ 2) = ∑ j, outcomeProb ψ j * x j := by
  classical
  simp only [rotatedOne, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hx _)]
  simp only [outcomeProb, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact mul_comm _ _

/-- One amplification round has the source cubic probability on the same marked component. -/
theorem amplifiedOne_weight (x : Fin r → ℝ) (ψ : QState (Fin r × Ω)) :
    (∑ p, ‖amplifiedOne x ψ p‖ ^ 2) =
      ampProb (∑ p, ‖rotatedOne x ψ p‖ ^ 2) := by
  simp only [amplifiedOne, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, ← Finset.mul_sum, ampProb]
  ring

/-- All subgroup rows share rotation parameters for a decision predicate, and the resulting
amplified ancilla distinguishes the two parts with certainty. -/
theorem exists_exact_readout (hr : 4 ≤ r) (ψ : Fin r → QState (Fin r × Ω))
    (hn : ∀ i, Normalized (ψ i))
    (hd : ∀ i, 1 - ((r : ℝ)⁻¹) ^ 2 ≤ testMatrix ψ i i) (accept : Fin r → Bool) :
    ∃ x : Fin r → ℝ, (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
      ∀ i, (∑ p, ‖amplifiedOne x (ψ i) p‖ ^ 2) = if accept i then 1 else 0 := by
  classical
  let M := testMatrix ψ
  let Δ := 1 - M
  let y : Fin r → ℝ := fun i => if accept i then 1 / 4 else 3 / 4
  have hM : M = 1 - Δ := by dsimp [Δ]; abel
  have hΔ := testMatrix_correction_bound ψ hn hd
  have hy : ∀ i, y i = 1 / 4 ∨ y i = 3 / 4 := by
    intro i
    cases h : accept i <;> simp [y, h]
  obtain ⟨x, hx⟩ := correction_surjective (by omega) Δ hΔ y
  rw [← hM] at hx
  have hxunit := lemma6_correction_unit hr Δ hΔ x y hy (correction_recurrence M Δ hM x y hx)
  refine ⟨x, hxunit, fun i => ?_⟩
  rw [amplifiedOne_weight, rotatedOne_weight x (fun j => (hxunit j).1)]
  change ampProb (M.mulVec x i) = _
  rw [hx]
  cases h : accept i
  · simpa only [y, h, Bool.false_eq_true, ite_false] using ampProb_three_quarters
  · simpa only [y, h, ite_true] using ampProb_quarter


/-- The sizes of the two ancilla components obtained from a normalized test state. -/
theorem rotatedZero_weight (x : Fin r → ℝ) (hx : ∀ j, x j ≤ 1)
    (ψ : QState (Fin r × Ω)) (hψ : Normalized ψ) :
    (∑ p, ‖(Real.sqrt (1 - x p.1) : ℂ) * ψ p‖ ^ 2) =
      1 - ∑ p, x p.1 * ‖ψ p‖ ^ 2 := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (sub_nonneg.mpr (hx _)), sub_mul, one_mul, Finset.sum_sub_distrib]
  rw [show (∑ p, ‖ψ p‖ ^ 2) = 1 from hψ]

/-- The two ancilla amplitudes after the controlled rotation on an initially zero ancilla. -/
noncomputable def rotatedState (x : Fin r → ℝ) (ψ : QState (Fin r × Ω)) :
    QState (Bool × (Fin r × Ω)) :=
  fun p => if p.1 then rotatedOne x ψ p.2 else (Real.sqrt (1 - x p.2.1) : ℂ) * ψ p.2

/-- The complex overlap of a state with its marked-component phase flip. -/
noncomputable def flippedOverlap (a : QState (Bool × (Fin r × Ω))) : ℂ :=
  ∑ p, star (a p) * (if p.1 then -a p else a p)

/-- Reflect the phase-flipped state about the prepared vector. -/
noncomputable def reflectedState (a : QState (Bool × (Fin r × Ω))) :
    QState (Bool × (Fin r × Ω)) :=
  fun p => 2 * flippedOverlap a * a p - (if p.1 then -a p else a p)

/-- The marked component in one round is the coherent rank-one reflection of the rotated state. -/
theorem reflectedState_marked (x : Fin r → ℝ) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (ψ : QState (Fin r × Ω)) (hψ : Normalized ψ) (p : Fin r × Ω) :
    reflectedState (rotatedState x ψ) (true, p) = amplifiedOne x ψ p := by
  have hw : ∑ q, ‖rotatedOne x ψ q‖ ^ 2 = ∑ q, x q.1 * ‖ψ q‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro q _
    simp [rotatedOne, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hx q.1).1]
  have hoverlap : flippedOverlap (rotatedState x ψ) =
      ((1 - 2 * ∑ q, ‖rotatedOne x ψ q‖ ^ 2 : ℝ) : ℂ) := by
    rw [flippedOverlap, Fintype.sum_prod_type_right]
    have hs (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    simp only [Fintype.sum_bool, rotatedState, Bool.false_eq_true, ite_false, ite_true,
      mul_neg, hs]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_neg, ← Complex.ofReal_add]
    apply congrArg Complex.ofReal
    have hz := rotatedZero_weight x (fun j => (hx j).2) ψ hψ
    rw [← hw] at hz
    linarith
  simp only [reflectedState, rotatedState, ite_true, hoverlap, amplifiedOne]
  push_cast
  ring

/-- Candidate marks among the first `r.log2 + 1` bits identify a unique candidate. -/
theorem candidate_bits_injective (r : ℕ) :
    Function.Injective (fun (i : Fin r) (b : Fin (r.log2 + 1)) => i.val.testBit b) := by
  intro i j hij
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < r.log2 + 1
  · exact congrFun hij ⟨b, hb⟩
  · have hpow : r < 2 ^ b := Nat.lt_log2_self.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    rw [Nat.testBit_eq_false_of_lt (i.isLt.trans hpow),
      Nat.testBit_eq_false_of_lt (j.isLt.trans hpow)]

/-- Simultaneous exact ancilla decisions recover a generating set using one decision per
candidate bit. The rotation parameters are shared by all hidden-subgroup inputs. -/
theorem counted_generator_readout {G : Type*} [Group G] [Fintype G]
    (enum : Fin r ≃ Subgroup G) (hr : 4 ≤ r)
    (ψ : Fin r → QState (Fin r × Ω)) (hn : ∀ i, Normalized (ψ i))
    (hd : ∀ i, 1 - ((r : ℝ)⁻¹) ^ 2 ≤ testMatrix ψ i i) :
    ∃ x : Fin (r.log2 + 1) → Fin r → ℝ,
      (∀ b j, 0 ≤ x b j ∧ x b j ≤ 1) ∧
      ∃ decode : (Fin (r.log2 + 1) → Bool) → Finset G,
        ∀ i, (∀ b, (∑ p, ‖reflectedState (rotatedState (x b) (ψ i)) (true, p)‖ ^ 2) =
          if i.val.testBit b then 1 else 0) ∧
          Subgroup.closure (decode (fun b => i.val.testBit b) : Set G) = enum i ∧
            (decode (fun b => i.val.testBit b)).card ≤ (Fintype.card G).log2 := by
  classical
  let code (i : Fin r) (b : Fin (r.log2 + 1)) := i.val.testBit b
  have hx := fun b : Fin (r.log2 + 1) => exists_exact_readout hr ψ hn hd (fun i => code i b)
  let x := fun b => (hx b).choose
  let gen := fun i : Fin r => (exists_generating_finset_card_le_log2 (enum i)).choose
  let _ : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  let lookup := Function.invFun code
  refine ⟨x, fun b => (hx b).choose_spec.1, fun bits => gen (lookup bits), ?_⟩
  intro i
  refine ⟨fun b => ?_, ?_⟩
  · simp only [reflectedState_marked (x b) (hx b).choose_spec.1 (ψ i) (hn i)]
    exact (hx b).choose_spec.2 i
  · change Subgroup.closure (gen (lookup (code i)) : Set G) = enum i ∧
      (gen (lookup (code i))).card ≤ (Fintype.card G).log2
    rw [show lookup (code i) = i from Function.leftInverse_invFun (candidate_bits_injective r) i]
    exact (exists_generating_finset_card_le_log2 (enum i)).choose_spec

/-- Number of oracle calls for a list of forward and inverse couplet preparations. -/
def readoutQueryCount (r s : ℕ) : ℕ :=
  ((List.replicate (r.log2 + 1) ([s, s, s] : List ℕ)).flatten).sum

/-- Each bit uses two forward preparations and one inverse preparation. -/
theorem readoutQueryCount_eq (r s : ℕ) : readoutQueryCount r s = 3 * s * (r.log2 + 1) := by
  simp [readoutQueryCount, List.sum_flatten, List.sum_replicate]
  ring

/-- The ceiling-log sample budget with the forward and inverse oracle preparations counted. -/
theorem readoutQueryCount_quartic {G : Type*} [Group G] [Fintype G] :
    readoutQueryCount (Fintype.card (Subgroup G))
      ⌈2 * Real.logb 2 (4 * (Fintype.card (Subgroup G) : ℝ) ^ 3)⌉₊ ≤
        144 * ((Fintype.card G).log2 + 1) ^ 4 := by
  let m := (Fintype.card G).log2
  let r := Fintype.card (Subgroup G)
  let B := (m + 1) * (m + 2)
  have hr : r ≤ 2 ^ B := card_subgroups_le_two_pow
  have hp : r < 2 ^ (B + 1) := hr.trans_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
  have hlog : r.log2 < B + 1 :=
    (Nat.log2_lt (Fintype.card_ne_zero (α := Subgroup G))).2 hp
  have hB : r.log2 + 1 ≤ 3 * (m + 1) ^ 2 := by
    have hb : B + 1 ≤ 3 * (m + 1) ^ 2 := by dsimp [B]; nlinarith
    exact (by omega : r.log2 + 1 ≤ B + 1).trans hb
  rw [readoutQueryCount_eq]
  calc
    _ ≤ 3 * (16 * (m + 1) ^ 2) * (3 * (m + 1) ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (exact_decision_sample_count_le (G := G))) hB
    _ = _ := by dsimp [m]; ring

section TestSequence

variable {G β σ : Type*} [Group G] [Fintype G] [Fintype β] [DecidableEq β] [Fintype σ]

/-- The state of the control registers if nonperiodic candidates act trivially. -/
noncomputable def idealControl (f : G → β) (K : ℕ → Subgroup G)
    (Q : ℕ → QState σ →ₗ[ℂ] QState σ) (q : QState σ) : ℕ → QState σ := by
  classical
  exact iteratedState (fun i v => if IsHPeriodic f (K i) then Q i v else v) q

/-- At every stage the true word of candidate tests stays close to the product with the ideal
control state. The error bound follows from one-step test semantics on the ideal state. -/
theorem test_sequence_distance {H : Subgroup G} (f : G → β) (hf : IsStrictlyHPeriodic f H)
    (K : ℕ → Subgroup G) (Q : ℕ → QState σ →ₗ[ℂ] QState σ) (q : QState σ) (s j : ℕ)
    (hq : Normalized q)
    (hQ : ∀ i (v : QState σ), (∑ a, ‖Q i v a‖ ^ 2) = ∑ a, ‖v a‖ ^ 2)
    (hT : ∀ i (v : QState (σ × (Fin s → G × β))),
      stateNorm (testFun (Q i) (projSLM (K i) s) v) = stateNorm v) :
    stateNorm
      (iteratedState (fun i v => testFun (Q i) (projSLM (K i) s) v)
          (prodState q (multisetState (initialCouplet f) s)) j -
        prodState (idealControl f K Q q j) (multisetState (initialCouplet f) s)) ≤
      2 * (j : ℝ) * (1/2 : ℝ) ^ ((s : ℝ) / 2) := by
  classical
  let samples := multisetState (initialCouplet f) s
  let T := fun i => testFun (Q i) (projSLM (β := β) (K i) s)
  let ideal := fun i => prodState (idealControl f K Q q i) samples
  let actual := iteratedState (fun i v => T i v) (prodState q samples)
  have hnorm (i : ℕ) : Normalized (idealControl f K Q q i) := by
    induction i with
    | zero => exact hq
    | succ i hi =>
      by_cases hp : IsHPeriodic f (K i)
      · simpa only [idealControl, iteratedState, ite_eq_left hp, Normalized, hQ] using hi
      · simpa only [idealControl, iteratedState, ite_eq_right hp] using hi
  change stateNorm (actual j - ideal j) ≤ _
  induction j with
  | zero => simp [actual, ideal, idealControl, iteratedState, stateNorm]
  | succ j ih =>
    let ε := (1/2 : ℝ) ^ ((s : ℝ) / 2)
    have hstep : stateNorm (T j (ideal j) - ideal (j+1)) ≤ 2 * ε := by
      by_cases hp : IsHPeriodic f (K j)
      · rw [show ideal (j+1) = T j (ideal j) by
              simpa only [ideal, idealControl, iteratedState, ite_eq_left hp, T, samples] using
                (lemma3_test_transport (Q j) hp s (idealControl f K Q q j) _ rfl).symm]
        simp [stateNorm, ε]; positivity
      · have he : ideal (j+1) = ideal j := by
          simp [ideal, idealControl, iteratedState, hp]
        rw [he]
        exact lemma4_distance_bound hf hp s (Q j) _ (hQ j) (hnorm j)
    have hsplit : actual (j+1) - ideal (j+1) =
        T j (actual j - ideal j) + (T j (ideal j) - ideal (j+1)) := by
      change T j (actual j) - ideal (j+1) = _
      have hlinear (A : QState σ →ₗ[ℂ] QState σ)
          (B : QState (Fin s → G × β) →ₗ[ℂ] QState (Fin s → G × β)) :
          tensorPair A B (actual j - ideal j) =
            tensorPair A B (actual j) - tensorPair A B (ideal j) := by
        funext p
        have hfun :
            (fun a => B (fun x => (actual j - ideal j) (a,x)) p.2) =
              (fun a => B (fun x => actual j (a,x)) p.2) -
              (fun a => B (fun x => ideal j (a,x)) p.2) := by
          funext a
          rw [show (fun x => (actual j - ideal j) (a,x)) =
            (fun x => actual j (a,x)) - (fun x => ideal j (a,x)) from rfl, map_sub]
          rfl
        unfold tensorPair
        rw [hfun, map_sub]; rfl
      simp only [T, testFun, hlinear]
      abel
    calc
      _ = stateNorm (T j (actual j - ideal j) + (T j (ideal j) - ideal (j+1))) := by rw [hsplit]
      _ ≤ stateNorm (T j (actual j - ideal j)) + stateNorm (T j (ideal j) - ideal (j+1)) :=
        stateNorm_add_le _ _
      _ ≤ 2 * (j : ℝ) * ε + 2 * ε := by
        rw [hT j]
        exact add_le_add ih hstep
      _ = _ := by push_cast; simp only [ε]; ring

end TestSequence

/-- The ceiling sample choice makes the candidate-test error at most the correction tolerance. -/
theorem source_sample_error {r : ℕ} (hr : 0 < r) :
    4 * (r : ℝ) * (1/2 : ℝ) ^ ((⌈2 * Real.logb 2 (4 * (r : ℝ) ^ 3)⌉₊ : ℕ) / (2 : ℝ)) ≤
      ((r : ℝ)⁻¹) ^ 2 := by
  let a := 4 * (r : ℝ) ^ 3
  have ha : 0 < a := by positivity
  have hr₀ : (r : ℝ) ≠ 0 := by positivity
  have hc : Real.logb 2 a ≤ (⌈2 * Real.logb 2 a⌉₊ : ℕ) / (2 : ℝ) := by
    linarith [Nat.le_ceil (2 * Real.logb 2 a)]
  change 4 * (r : ℝ) * (1/2 : ℝ) ^ ((⌈2 * Real.logb 2 a⌉₊ : ℕ) / (2 : ℝ)) ≤ _
  calc
    _ ≤ 4 * (r : ℝ) * (1/2 : ℝ) ^ Real.logb 2 a :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hc) (by positivity)
    _ = _ := by
      rw [show (1/2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) ha]
      dsimp [a]
      field_simp

/-- At the paper's sample length, the test error guarantee suffices for exact generator
readout, with a quartic bound on the forward and inverse preparation calls. -/
theorem generator_readout_source_budget {G β : Type*} [Group G] [Fintype G] [Fintype β]
    (enum : Fin r ≃ Subgroup G) (hr : 4 ≤ r)
    (ψ : Fin r → QState (Fin r ×
      (Fin ⌈2 * Real.logb 2 (4 * (r : ℝ) ^ 3)⌉₊ → G × β)))
    (hn : ∀ i, Normalized (ψ i))
    (hd : ∀ i, 1 - 4 * (r : ℝ) *
      (1/2 : ℝ) ^ ((⌈2 * Real.logb 2 (4 * (r : ℝ) ^ 3)⌉₊ : ℕ) / (2 : ℝ)) ≤ testMatrix ψ i i) :
    readoutQueryCount r ⌈2 * Real.logb 2 (4 * (r : ℝ) ^ 3)⌉₊ ≤
      144 * ((Fintype.card G).log2 + 1) ^ 4 ∧
    ∃ x : Fin (r.log2 + 1) → Fin r → ℝ,
      (∀ b j, 0 ≤ x b j ∧ x b j ≤ 1) ∧
      ∃ decode : (Fin (r.log2 + 1) → Bool) → Finset G,
        ∀ i, (∀ b, (∑ p, ‖reflectedState (rotatedState (x b) (ψ i)) (true, p)‖ ^ 2) =
          if i.val.testBit b then 1 else 0) ∧
          Subgroup.closure (decode (fun b => i.val.testBit b) : Set G) = enum i ∧
            (decode (fun b => i.val.testBit b)).card ≤ (Fintype.card G).log2 := by
  constructor
  · have he := Fintype.card_congr enum
    rw [Fintype.card_fin] at he
    rw [he]
    exact readoutQueryCount_quartic
  · have hs := source_sample_error (by omega : 0 < r)
    exact counted_generator_readout enum hr ψ hn fun i => (sub_le_sub_left hs 1).trans (hd i)
end Qatlib.Papers.EttingerHSP04.MainResults
