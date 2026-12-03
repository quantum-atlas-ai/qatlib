/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ZeroSumGames19.MainResults.SdpDuality.SourceLemma12
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Lattice
import Mathlib.Algebra.BigOperators.Field

/-! # The explicit LP normalization and the two game-value branches

The two normalization inequalities are opposite rows, including the slack column.
They impose `h = 1/2` in the exact lifted strategy and control its deviation otherwise.
-/

@[expose] public section

open scoped BigOperators Matrix Classical

namespace Qatlib.Papers.ZeroSumGames19

open Qatlib.Papers.ZeroSumGames19.MainResults.SdpDuality
open Qatlib.Papers.ZeroSumGames19.MainResults.GameModel

/-- Two normalization rows, the objective row, and one row per LP inequality. -/
abbrev GameRow (n : ℕ) := Bool ⊕ Option (Fin n)

/-- The original coordinates, slack coordinate, and homogenizing coordinate. -/
abbrev GameCol (m : ℕ) := Fin m ⊕ Bool

/-- Eq. (6), with the two rows implementing the opposite normalization inequalities. -/
noncomputable def canonicalGame {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ)
    (α R : ℝ) : Matrix (GameRow n) (GameCol m) ℝ
  | .inl upper, .inl _ => if upper then 1 else -1
  | .inl upper, .inr extra => if upper = extra then -1 else 1
  | .inr none, .inl j => -b j
  | .inr none, .inr extra => if extra then α / R else 0
  | .inr (some i), .inl j => A i j
  | .inr (some i), .inr extra => if extra then -(c i / R) else 0

/-- A valid strategy on the columns of the augmented game. -/
def Strategy {m : ℕ} (w : GameCol m → ℝ) : Prop := (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1

/-- The augmented maximum row payoff of a column strategy. -/
noncomputable def maxRow {n m : ℕ} (B : Matrix (GameRow n) (GameCol m) ℝ)
    (w : GameCol m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (B *ᵥ w)

/-- Compactness of the simplex and continuity of the finite maximum give attainment. -/
theorem exists_game_minimizer {n m : ℕ} (B : Matrix (GameRow n) (GameCol m) ℝ) :
    ∃ w, Strategy w ∧ ∀ y, Strategy y → maxRow B w ≤ maxRow B y := by
  let S : Set (GameCol m → ℝ) := {w | Strategy w}
  have hclosed : IsClosed S := by
    have hS : S = (⋂ j : GameCol m, {w : GameCol m → ℝ | 0 ≤ w j}) ∩ {w | ∑ j, w j = 1} := by
      ext w
      simp [S, Strategy]
    rw [hS]
    exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hbox : S ⊆ Set.Icc 0 1 := by
    intro w hw
    have h : Strategy w := hw
    exact ⟨h.1, fun j => (Finset.single_le_sum (fun i _ => h.1 i) (Finset.mem_univ j)).trans_eq h.2⟩
  have hne : S.Nonempty := by
    refine ⟨Pi.single (Sum.inr true) 1, ?_⟩
    change Strategy _
    simp [Strategy, Pi.single_apply]
  have hf : Continuous (maxRow B) := by
    unfold maxRow
    exact Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _ => by
      unfold Matrix.mulVec dotProduct
      fun_prop)
  obtain ⟨w, hw, hmin⟩ := (IsCompact.of_isClosed_subset isCompact_Icc hclosed hbox).exists_isMinOn
    hne hf.continuousOn
  exact ⟨w, hw, fun y hy => hmin hy⟩

/-- The column player has an attaining strategy for the normalized game. -/
noncomputable def gameMinimizer {n m : ℕ} (B : Matrix (GameRow n) (GameCol m) ℝ) :
    GameCol m → ℝ := Classical.choose (exists_game_minimizer B)

/-- The exact value of the finite minimax problem in the source reduction. -/
noncomputable def gameValue {n m : ℕ} (B : Matrix (GameRow n) (GameCol m) ℝ) : ℝ :=
  maxRow B (gameMinimizer B)

private theorem value_spec {n m : ℕ} (B : Matrix (GameRow n) (GameCol m) ℝ) :
    Strategy (gameMinimizer B) ∧
      (∀ i, (B *ᵥ gameMinimizer B) i ≤ gameValue B) ∧
      ∀ w, Strategy w → gameValue B ≤ maxRow B w := by
  obtain ⟨hs, hmin⟩ := Classical.choose_spec (exists_game_minimizer B)
  exact ⟨hs, fun i => Finset.le_sup' (f := B *ᵥ gameMinimizer B) (Finset.mem_univ i), hmin⟩

/-- The exact feasible strategy lifting in the first branch of Lemma 12. -/
noncomputable def liftPrimal {m : ℕ} (R : ℝ) (y : Fin m → ℝ) : GameCol m → ℝ
  | .inl j => y j / (2 * R)
  | .inr false => 1 / 2 - (∑ j, y j) / (2 * R)
  | .inr true => 1 / 2

private theorem lift_strategy {m : ℕ} (R : ℝ) (hR : 0 < R) (y : Fin m → ℝ)
    (hy : ∀ j, 0 ≤ y j) (hyR : ∑ j, y j ≤ R) : Strategy (liftPrimal R y) := by
  refine ⟨?_, ?_⟩
  · intro j
    cases j with
    | inl j => exact div_nonneg (hy j) (by positivity)
    | inr j =>
      cases j with
      | false =>
        dsimp [liftPrimal]
        apply sub_nonneg.mpr
        apply (div_le_iff₀ (by positivity : 0 < 2 * R)).mpr
        linarith
      | true => norm_num [liftPrimal]
  · rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [liftPrimal, Finset.sum_div]
    ring

private theorem normalization_payoffs {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (α R : ℝ) (w : GameCol m → ℝ) (hw : Strategy w) :
    (canonicalGame A b c α R *ᵥ w) (.inl true) = 1 - 2 * w (.inr true) ∧
      (canonicalGame A b c α R *ᵥ w) (.inl false) = 2 * w (.inr true) - 1 := by
  have hs := hw.2
  rw [Fintype.sum_sum_type, Fintype.sum_bool] at hs
  constructor <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, canonicalGame,
      Finset.sum_neg_distrib] <;> linarith

private theorem objective_payoff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (α R : ℝ) (w : GameCol m → ℝ) :
    (canonicalGame A b c α R *ᵥ w) (.inr none) =
      -(b ⬝ᵥ (fun j => w (.inl j))) + (α / R) * w (.inr true) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, canonicalGame,
    Finset.sum_neg_distrib]

private theorem constraint_payoff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (α R : ℝ) (w : GameCol m → ℝ) (i : Fin n) :
    (canonicalGame A b c α R *ᵥ w) (.inr (some i)) =
      (A *ᵥ (fun j => w (.inl j))) i - (c i / R) * w (.inr true) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, canonicalGame,
    sub_eq_add_neg]

private theorem scaled_dot {m : ℕ} (a y : Fin m → ℝ) (z : ℝ) :
    a ⬝ᵥ (fun j => z * y j) = z * (a ⬝ᵥ y) := by
  simp only [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Feasibility of the original primal at threshold `α` gives a nonpositive game value. -/
theorem value_nonpos_of_primal {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (α R : ℝ) (hR : 0 < R) (y : Fin m → ℝ)
    (hy : ∀ j, 0 ≤ y j) (hyR : ∑ j, y j ≤ R) (hA : ∀ i, (A *ᵥ y) i ≤ c i)
    (hobj : α ≤ b ⬝ᵥ y) : gameValue (canonicalGame A b c α R) ≤ 0 := by
  let w := liftPrimal R y
  have hw : Strategy w := lift_strategy R hR y hy hyR
  have hdot (a : Fin m → ℝ) : a ⬝ᵥ (fun j => w (.inl j)) = (a ⬝ᵥ y) / (2 * R) := by
    simpa only [w, liftPrimal, div_eq_inv_mul] using scaled_dot a y ((2 * R)⁻¹)
  refine ((value_spec (canonicalGame A b c α R)).2.2 w hw).trans ?_
  apply Finset.sup'_le
  intro i _
  rcases i with upper | row
  · cases upper with
    | false => rw [(normalization_payoffs A b c α R w hw).2]; norm_num [w, liftPrimal]
    | true => rw [(normalization_payoffs A b c α R w hw).1]; norm_num [w, liftPrimal]
  · cases row with
    | none =>
      rw [objective_payoff, hdot]
      change -(b ⬝ᵥ y / (2 * R)) + (α / R) * (1 / 2) ≤ 0
      have hd := div_le_div_of_nonneg_right hobj (by positivity : 0 ≤ 2 * R)
      have he : α / R * (1 / 2) = α / (2 * R) := by ring
      rw [he]
      linarith
    | some i =>
      rw [constraint_payoff, Matrix.mulVec, hdot]
      change (A *ᵥ y) i / (2 * R) - (c i / R) * (1 / 2) ≤ 0
      have hd := div_le_div_of_nonneg_right (hA i) (by positivity : 0 ≤ 2 * R)
      have he : c i / R * (1 / 2) = c i / (2 * R) := by ring
      rw [he]
      linarith

/-- A strategy with row payoffs at most `2τ` decodes to the source's relaxed primal inequalities. -/
theorem relaxed_primal_of_strategy {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (α R τ : ℝ) (hR : 0 < R)
    (hα : |α| ≤ R) (hc : ∀ i, |c i| ≤ R)
    (w : GameCol m → ℝ) (hw : Strategy w) (hpay : ∀ i, (canonicalGame A b c α R *ᵥ w) i ≤ 2 * τ) :
    let y := fun j : Fin m => 2 * R * w (.inl j)
    (∀ j, 0 ≤ y j) ∧ α - 6 * R * τ ≤ b ⬝ᵥ y ∧
      ∀ i, (A *ᵥ y) i ≤ c i + 6 * R * τ := by
  let h := w (.inr true)
  have hpos := hpay (.inl true)
  have hneg := hpay (.inl false)
  rw [(normalization_payoffs A b c α R w hw).1] at hpos
  rw [(normalization_payoffs A b c α R w hw).2] at hneg
  have hhalf : |h - 1 / 2| ≤ τ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hshift (z : ℝ) (hz : |z| ≤ R) : |z * (h - 1 / 2)| ≤ R * τ := by
    rw [abs_mul]
    exact mul_le_mul hz hhalf (abs_nonneg _) hR.le
  have hmul (z : ℝ) : 2 * R * ((z / R) * h) = 2 * z * h := by field_simp
  refine ⟨fun j => mul_nonneg (by positivity) (hw.1 (.inl j)), ?_, ?_⟩
  · have hp := hpay (.inr none)
    rw [objective_payoff] at hp
    have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * R by positivity)
    rw [mul_add, hmul α] at hm
    change α - 6 * R * τ ≤ b ⬝ᵥ (fun j => 2 * R * w (.inl j))
    rw [scaled_dot]
    nlinarith only [hm, (abs_le.mp (hshift α hα)).1]
  · intro i
    have hp := hpay (.inr (some i))
    rw [constraint_payoff] at hp
    have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * R by positivity)
    rw [mul_sub, hmul (c i)] at hm
    change (A i) ⬝ᵥ (fun j => 2 * R * w (.inl j)) ≤ c i + 6 * R * τ
    rw [scaled_dot]
    change 2 * R * ((A i) ⬝ᵥ (fun j => w (.inl j))) - 2 * c i * h ≤ _ at hm
    nlinarith only [hm, (abs_le.mp (hshift (c i) (hc i))).2]

/-- The normalized entries satisfy the unit payoff promise of the game algorithms. -/
theorem canonicalGame_entry_bound {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (α R : ℝ) (hR : 0 < R)
    (hA : ∀ i j, |A i j| ≤ 1) (hb : ∀ j, |b j| ≤ 1)
    (hα : |α| ≤ R) (hc : ∀ i, |c i| ≤ R) (i : GameRow n) (j : GameCol m) :
    |canonicalGame A b c α R i j| ≤ 1 := by
  have hs (x : ℝ) (hx : |x| ≤ R) : |x / R| ≤ 1 := by
    rw [abs_div, abs_of_pos hR, div_le_one hR]
    exact hx
  rcases i with p | i <;> rcases j with j | q
  · cases p <;> norm_num [canonicalGame]
  · cases p <;> cases q <;> norm_num [canonicalGame]
  · cases i with
    | none => simpa [canonicalGame] using hb j
    | some i => exact hA i j
  · cases i with
    | none => cases q <;> simp [canonicalGame, hs α hα]
    | some i => cases q <;> simp [canonicalGame, hs (c i) (hc i)]

/-- Enumerate the augmented rows for the repository's finite game interface. -/
noncomputable def gameRowIndex (n : ℕ) : Fin (n + 3) ≃ GameRow n :=
  Fintype.equivOfCardEq (by
    simp only [GameRow, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool, Fintype.card_option]
    omega)

/-- Enumerate the augmented columns for the repository's finite game interface. -/
noncomputable def gameColIndex (m : ℕ) : Fin (m + 2) ≃ GameCol m :=
  Fintype.equivOfCardEq (by simp only [GameCol, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool])

/-- The constructed LP instance is accepted directly by the finite payoff model. -/
noncomputable def canonicalPayoff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (α R : ℝ) (hR : 0 < R)
    (hA : ∀ i j, |A i j| ≤ 1) (hb : ∀ j, |b j| ≤ 1)
    (hα : |α| ≤ R) (hc : ∀ i, |c i| ≤ R) : PayoffMatrix (n + 3) (m + 2) where
  A i j := canonicalGame A b c α R (gameRowIndex n i) (gameColIndex m j)
  hA i j := abs_le.mp (canonicalGame_entry_bound A b c α R hR hA hb hα hc
    (gameRowIndex n i) (gameColIndex m j))

/-- Relabeling the constructed strategy preserves every row payoff. -/
theorem canonicalPayoff_row {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (α R : ℝ) (hR : 0 < R)
    (hA : ∀ i j, |A i j| ≤ 1) (hb : ∀ j, |b j| ≤ 1)
    (hα : |α| ≤ R) (hc : ∀ i, |c i| ≤ R) (w : GameCol m → ℝ) (i : Fin (n + 3)) :
    rowPayoff (canonicalPayoff A b c α R hR hA hb hα hc) (w ∘ gameColIndex m) i =
      (canonicalGame A b c α R *ᵥ w) (gameRowIndex n i) := by
  unfold rowPayoff Matrix.mulVec dotProduct
  exact Fintype.sum_equiv (gameColIndex m) _ _ fun _ => rfl

/-- Relabeling preserves the simplex constraint on every column strategy. -/
theorem canonicalStrategy_iff {m : ℕ} (w : GameCol m → ℝ) :
    IsDistribution (w ∘ gameColIndex m) ↔ Strategy w := by
  have hs : (∑ j, (w ∘ gameColIndex m) j) = ∑ j, w j :=
    Fintype.sum_equiv (gameColIndex m) _ _ fun _ => rfl
  unfold IsDistribution Strategy
  rw [hs]
  constructor
  · rintro ⟨hn, hm⟩
    refine ⟨fun j => ?_, hm⟩
    obtain ⟨i, rfl⟩ := (gameColIndex m).surjective j
    exact hn i
  · exact fun ⟨hn, hm⟩ => ⟨fun j => hn (gameColIndex m j), hm⟩

/-- Feasible primal and dual optima with the stipulated one-norm bounds. -/
structure LPWitness {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (R r OPT : ℝ) where
  primal : Fin m → ℝ
  dual : Fin n → ℝ
  primal_nonneg : ∀ j, 0 ≤ primal j
  dual_nonneg : ∀ i, 0 ≤ dual i
  primal_budget : ∑ j, primal j ≤ R
  dual_budget : ∑ i, dual i ≤ r
  primal_feasible : ∀ i, (A *ᵥ primal) i ≤ c i
  dual_feasible : ∀ j, b j ≤ ∑ i, A i j * dual i
  primal_value : b ⬝ᵥ primal = OPT
  dual_value : c ⬝ᵥ dual = OPT

private theorem weak_duality_relaxed {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (y : Fin m → ℝ) (x : Fin n → ℝ) (slack : ℝ)
    (hy : ∀ j, 0 ≤ y j) (hx : ∀ i, 0 ≤ x i)
    (hA : ∀ i, (A *ᵥ y) i ≤ c i + slack) (hb : ∀ j, b j ≤ ∑ i, A i j * x i) :
    b ⬝ᵥ y ≤ c ⬝ᵥ x + slack * (∑ i, x i) := by
  calc
    _ ≤ ∑ j, (∑ i, A i j * x i) * y j :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hb j) (hy j))
    _ = ∑ i, (A *ᵥ y) i * x i := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ i, (c i + slack) * x i :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hA i) (hx i))
    _ = _ := by simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, dotProduct]

/-- An approximate value of the explicit game decides the LP threshold with the source tolerance. -/
theorem canonicalGame_decision {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (α R r OPT ε estimate : ℝ)
    (hR : 0 < R) (hr : 0 ≤ r) (hε : 0 < ε) (hα : |α| ≤ R) (hc : ∀ i, |c i| ≤ R)
    (cert : LPWitness A b c R r OPT)
    (hacc : |estimate - gameValue (canonicalGame A b c α R)| ≤ ε / (6 * R * (r + 1))) :
    let τ := ε / (6 * R * (r + 1))
    (τ < estimate → OPT < α) ∧ (estimate ≤ τ → α - ε ≤ OPT) := by
  let τ := ε / (6 * R * (r + 1))
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  let B := canonicalGame A b c α R
  change |estimate - gameValue B| ≤ τ at hacc
  constructor
  · intro hh
    have hpos : 0 < gameValue B := by linarith [(abs_le.mp hacc).2]
    apply lt_of_not_ge
    intro hopt
    have hobj : α ≤ b ⬝ᵥ cert.primal := by rw [cert.primal_value]; exact hopt
    exact (not_le_of_gt hpos) (value_nonpos_of_primal A b c α R hR cert.primal
      cert.primal_nonneg cert.primal_budget cert.primal_feasible hobj)
  · intro hh
    have hmax : gameValue B ≤ 2 * τ := by linarith [(abs_le.mp hacc).1]
    let w := gameMinimizer B
    let y : Fin m → ℝ := fun j => 2 * R * w (.inl j)
    obtain ⟨hn, ho, hf⟩ := relaxed_primal_of_strategy A b c α R τ hR hα hc w
      (value_spec B).1 (fun i => ((value_spec B).2.1 i).trans hmax)
    have hweak := weak_duality_relaxed A b c y cert.dual (6 * R * τ) hn cert.dual_nonneg
      hf cert.dual_feasible
    rw [cert.dual_value] at hweak
    have hweak' : b ⬝ᵥ y ≤ OPT + 6 * R * r * τ := by
      have hs := mul_le_mul_of_nonneg_left cert.dual_budget (by positivity : 0 ≤ 6 * R * τ)
      linarith [show 6 * R * r * τ = 6 * R * τ * r by ring]
    exact lemma12_second_case_arithmetic hR hr rfl ho hweak'

end Qatlib.Papers.ZeroSumGames19
