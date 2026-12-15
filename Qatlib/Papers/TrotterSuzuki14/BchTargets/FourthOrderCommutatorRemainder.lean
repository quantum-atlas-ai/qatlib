/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.GeneralOrder.TrotterCommutatorSegments

/-!
# Commutator-scaled remainder for the actual fourth-order Suzuki word

The higher-order option discussed after Equation (15) of
[BabbushEtAl2015] is instantiated for two finite Hermitian summands.
The fifteen-factor Suzuki word satisfies the order-four identities,
and its fifth-order remainder is controlled by the actual five-letter
nested commutators. The repeated word has the consistent evolution
sign of Equation (10), and its segment budget is an integer.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.TrotterFormula.SuzukiFourth

namespace Qatlib.Papers.TrotterSuzuki14.BchTargets

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The depth-five commutator sum of the fifteen actual Suzuki generators. -/
def fourthOrderCommutatorBudget (A B : Matrix I I ℂ) : ℝ :=
  pfCommAlphaSelf (suzuki4Generators ((-Complex.I) • A) ((-Complex.I) • B)) 5 / 5

/-- The commutator budget consists of nonnegative operator norms. -/
theorem fourth_order_commutator_budget_nonneg (A B : Matrix I I ℂ) :
    0 ≤ fourthOrderCommutatorBudget A B := by
  unfold fourthOrderCommutatorBudget pfCommAlphaSelf
  exact div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by norm_num)

omit [Fintype I] [DecidableEq I] in
private theorem generator_skew {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    ((-Complex.I) • A)ᴴ = -((-Complex.I) • A) := by
  rw [Matrix.conjTranspose_smul, show Aᴴ = A from hA]
  simp

omit [Fintype I] [DecidableEq I] in
private theorem real_weighted_skew {X : Matrix I I ℂ} (hX : Xᴴ = -X) (c : ℝ) :
    (c • X)ᴴ = -(c • X) := by
  simp only [Matrix.conjTranspose_smul, star_trivial, hX, smul_neg]

/-- The actual repeated fourth-order word obeys a global operator error
bound for every real time, with no small-step restriction. -/
theorem suzuki_fourth_commutator_remainder (A B : Matrix I I ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) {r : ℕ} (hr : 0 < r) :
    ‖suzuki4Run A B t r - hamiltonianEvolution (A + B) t‖ ≤
      fourthOrderCommutatorBudget A B * |t| ^ 5 / (r : ℝ) ^ 4 := by
  let X : Matrix I I ℂ := (-Complex.I) • A
  let Y : Matrix I I ℂ := (-Complex.I) • B
  have hX : Xᴴ = -X := generator_skew hA
  have hY : Yᴴ = -Y := generator_skew hB
  have hXY : (X + Y)ᴴ = -(X + Y) := by
    rw [Matrix.conjTranspose_add, hX, hY, neg_add]
  have hwords : ∀ Z ∈ suzuki4Generators X Y, Zᴴ = -Z := by
    intro Z hZ
    have hchoice : Z ∈ [(suzukiP / 2) • X, suzukiP • Y,
        ((1 - 4 * suzukiP) / 2) • X, (1 - 4 * suzukiP) • Y] := by
      simp [suzuki4Generators] at hZ ⊢
      tauto
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hchoice
    rcases hchoice with rfl | rfl | rfl | rfl
    · exact real_weighted_skew hX _
    · exact real_weighted_skew hY _
    · exact real_weighted_skew hX _
    · exact real_weighted_skew hY _
  have htarget : NormedSpace.exp (t • (X + Y)) = hamiltonianEvolution (A + B) t := by
    have he : X + Y = (-Complex.I) • (A + B) := by simp only [X, Y, smul_add]
    rw [he, hamiltonianEvolution]
    congr 1
    ext i j
    simp [Matrix.smul_apply, Complex.real_smul]
    ring
  have h := pf_matched_word_segmented_skew (suzuki4Generators X Y) (X + Y)
    4 r t (by decide) hr
    (fun j hj => suzuki4Generators_first_five_coefficients X Y j (by omega)) hwords hXY
  rw [htarget] at h
  rw [suzuki4Run_eq_power, ← suzuki4Generators_actual_word]
  change ‖suzukiExponentialWord (suzuki4Generators X Y) (t / r) ^ r -
      hamiltonianEvolution (A + B) t‖ ≤ _
  refine h.trans_eq ?_
  norm_num [fourthOrderCommutatorBudget, X, Y, Nat.factorial]
  ring

/-- The least ceiling of a fourth root, with one segment even when the
commutator budget vanishes. -/
def fourthOrderSegments (A B : Matrix I I ℂ) (t ε : ℝ) : ℕ :=
  max 1 ⌈Real.sqrt (Real.sqrt (fourthOrderCommutatorBudget A B * |t| ^ 5 / ε))⌉₊

/-- The certified segment count gives a unitary word with the promised
operator error and exactly fifteen exponentials per segment. -/
theorem suzuki_fourth_commutator_segment_budget (A B : Matrix I I ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let r := fourthOrderSegments A B t ε
    suzuki4Run A B t r ∈ Matrix.unitaryGroup I ℂ ∧
      ((List.replicate r (suzuki4Word A B (t / r))).flatten).length = 15 * r ∧
      ‖suzuki4Run A B t r - hamiltonianEvolution (A + B) t‖ ≤ ε := by
  let r := fourthOrderSegments A B t ε
  let z := fourthOrderCommutatorBudget A B * |t| ^ 5 / ε
  have hz : 0 ≤ z :=
    div_nonneg (mul_nonneg (fourth_order_commutator_budget_nonneg A B) (by positivity)) hε.le
  have hr : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hroot : Real.sqrt (Real.sqrt z) ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hpow : z ≤ (r : ℝ) ^ 4 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 4
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg z),
      Real.sq_sqrt hz] at h
    exact h
  obtain ⟨hunit, hlen⟩ := suzuki4Run_unitary_and_length A B t r hA hB
  refine ⟨hunit, ?_, (suzuki_fourth_commutator_remainder A B hA hB t hr).trans ?_⟩
  · simpa only [Nat.mul_comm] using hlen
  · apply (div_le_iff₀ (pow_pos hr' _)).mpr
    simpa only [mul_comm ε] using (div_le_iff₀ hε).mp hpow

end Qatlib.Papers.TrotterSuzuki14.BchTargets
