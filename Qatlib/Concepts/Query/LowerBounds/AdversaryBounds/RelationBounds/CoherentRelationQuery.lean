/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.RelationBounds.RelationLoads
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive relation lower bounds for coherent queries

The query register is an orthogonal direct sum. Each oracle applies the unitary for the input
symbol in the corresponding summand. The algorithm starts in a common normalized state,
interleaves input-independent unitaries, and reads a Boolean output by an isometric split.
The real sum of edge overlaps starts at the edge count. Its change per query is controlled
by the changed-coordinate loads. Its final value is controlled by the squared norms of the
wrong-output branches. This gives the positive relation bound of [Ambainis2002], Theorem 6
([arXiv](https://arxiv.org/abs/quant-ph/0002066v1)), for separated binary promises.
-/

@[expose] public section

open scoped InnerProductSpace
open Finset

namespace Qatlib.Concepts.AdversaryBounds.RelationBounds

variable {X Y I A H K : Type*} [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A coherent query schedule. Each symbol acts reversibly on the workspace in the selected
query summand. The answer is the Boolean summand measured after the final readout isometry. -/
structure CoherentQuery (I A H K : Type*) [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  /-- Action on the workspace for the symbol at the selected coordinate. -/
  symbolAction : A → H ≃ₗᵢ[ℂ] H
  /-- Common state immediately before the first query. -/
  initial : PiLp 2 (fun _ : I => H)
  /-- The common initial state has unit Euclidean norm. -/
  initial_norm : ‖initial‖ = 1
  /-- The input-independent unitary applied after each oracle call. -/
  interleave : ℕ → PiLp 2 (fun _ : I => H) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : I => H)
  /-- The final readout splits the state into orthogonal Boolean answer components. -/
  readout : PiLp 2 (fun _ : I => H) →ₗᵢ[ℂ] PiLp 2 (fun _ : Bool => K)

namespace CoherentQuery

variable (P : CoherentQuery I A H K)

/-- The controlled oracle applied to a query-register state for a given input word. -/
def oracle (w : I → A) (u : PiLp 2 (fun _ : I => H)) : PiLp 2 (fun _ : I => H) :=
  WithLp.toLp 2 fun i => P.symbolAction (w i) (u i)

/-- The state after exactly t oracle calls and their input-independent interleavings. -/
def state (w : I → A) : ℕ → PiLp 2 (fun _ : I => H)
  | 0 => P.initial
  | t + 1 => P.interleave t (P.oracle w (state w t))

/-- The controlled oracle preserves the squared Euclidean norm in the direct sum. -/
theorem oracle_norm_sq (w : I → A) (u : PiLp 2 (fun _ : I => H)) :
    ‖P.oracle w u‖ ^ 2 = ‖u‖ ^ 2 := by
  simp [PiLp.norm_sq_eq_of_L2, oracle]

/-- The state after each query remains normalized. -/
theorem state_norm (w : I → A) (t : ℕ) : ‖P.state w t‖ = 1 := by
  induction t with
  | zero => exact P.initial_norm
  | succ t ih =>
    simp only [state, LinearIsometryEquiv.norm_map]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [P.oracle_norm_sq, ih]

/-- Born probability of the Boolean readout outcome after t calls. -/
def outcomeProbability (w : I → A) (t : ℕ) (answer : Bool) : ℝ :=
  ‖P.readout (P.state w t) answer‖ ^ 2

/-- The real sum of the work-state overlaps over the related input pairs after t queries. -/
noncomputable def progress (R : InputRelation X Y I A) (t : ℕ) : ℝ :=
  ∑ e ∈ R.edges, (⟪P.state (R.leftWord e.1) t, P.state (R.rightWord e.2) t⟫_ℂ).re

/-- Initially every edge overlap is one because all inputs have the same normalized state. -/
theorem progress_zero (R : InputRelation X Y I A) : P.progress R 0 = R.edges.card := by
  simp [progress, state, P.initial_norm]

/-- For equal symbols the local overlap is unchanged. For distinct symbols its real part
changes by at most twice the product of the local workspace norms. -/
private theorem local_change_le [DecidableEq A] (a b : A) (u v : H) :
    |(⟪u, v⟫_ℂ).re - (⟪P.symbolAction a u, P.symbolAction b v⟫_ℂ).re| ≤
      if a ≠ b then 2 * (‖u‖ * ‖v‖) else 0 := by
  by_cases h : a = b
  · subst b
    simp [LinearIsometryEquiv.inner_map_map]
  · rw [ite_eq_left h]
    have h₀ := (Complex.abs_re_le_norm (⟪u, v⟫_ℂ)).trans (norm_inner_le_norm _ _)
    have h₁ := (Complex.abs_re_le_norm (⟪P.symbolAction a u, P.symbolAction b v⟫_ℂ)).trans
      (norm_inner_le_norm _ _)
    simp only [LinearIsometryEquiv.norm_map] at h₁
    calc
      _ ≤ |(⟪u, v⟫_ℂ).re| + |(⟪P.symbolAction a u, P.symbolAction b v⟫_ℂ).re| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (⟪u, v⟫_ℂ).re (-(⟪P.symbolAction a u, P.symbolAction b v⟫_ℂ).re)
      _ ≤ _ := by linarith

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [DecidableEq I]
  [DecidableEq A]

/-- One actual query changes the overlap sum by at most twice the geometric mean of the
promise side sizes times the square root of the maximum changed-coordinate load product. -/
theorem progress_step_le (R : InputRelation X Y I A) (t : ℕ) :
    |P.progress R t - P.progress R (t + 1)| ≤
      2 * (Real.sqrt R.maxLoadProduct * Real.sqrt (Fintype.card X) *
        Real.sqrt (Fintype.card Y)) := by
  let u := fun x => P.state (R.leftWord x) t
  let v := fun y => P.state (R.rightWord y) t
  let a := fun (i : I) x => ‖u x i‖
  let b := fun (i : I) y => ‖v y i‖
  have hu (x : X) : ∑ i, a i x ^ 2 = 1 := by
    change (∑ i, ‖u x i‖ ^ 2) = 1
    rw [← PiLp.norm_sq_eq_of_L2]
    simp [u, state_norm]
  have hv (y : Y) : ∑ i, b i y ^ 2 = 1 := by
    change (∑ i, ‖v y i‖ ^ 2) = 1
    rw [← PiLp.norm_sq_eq_of_L2]
    simp [v, state_norm]
  have hsum := R.changed_sum_le a b (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  simp only [hu, hv, sum_const, card_univ, nsmul_eq_mul, mul_one] at hsum
  calc
    _ = |∑ e ∈ R.edges, ∑ i,
        ((⟪u e.1 i, v e.2 i⟫_ℂ).re -
          (⟪P.symbolAction (R.leftWord e.1 i) (u e.1 i),
            P.symbolAction (R.rightWord e.2 i) (v e.2 i)⟫_ℂ).re)| := by
      simp [progress, state, LinearIsometryEquiv.inner_map_map, oracle, PiLp.inner_apply,
        Complex.re_sum, sum_sub_distrib, u, v]
    _ ≤ ∑ e ∈ R.edges, ∑ i,
        if R.leftWord e.1 i ≠ R.rightWord e.2 i then 2 * (a i e.1 * b i e.2) else 0 :=
      (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun e _ =>
        (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun i _ => P.local_change_le _ _ _ _
    _ = 2 * (∑ q ∈ R.changes, a q.1 q.2.1 * b q.1 q.2.2) := by
      rw [InputRelation.changes, sum_filter, sum_product, sum_comm]
      simp only [mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro e _
      split <;> simp_all
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by norm_num)

/-- Two normalized readout states with opposite correct answers and error at most ε have
real overlap at most 2 √(ε(1 - ε)). -/
private theorem readout_overlap_le (u v : PiLp 2 (fun _ : Bool => K)) {ε : ℝ}
    (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1 / 2)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huerr : ‖u true‖ ^ 2 ≤ ε) (hverr : ‖v false‖ ^ 2 ≤ ε) :
    (⟪u, v⟫_ℂ).re ≤ 2 * Real.sqrt (ε * (1 - ε)) := by
  have hU := PiLp.norm_sq_eq_of_L2 _ u
  have hV := PiLp.norm_sq_eq_of_L2 _ v
  simp only [hu, hv, one_pow, Fintype.sum_bool] at hU hV
  have h₀ := (Complex.re_le_norm (⟪u false, v false⟫_ℂ)).trans (norm_inner_le_norm _ _)
  have h₁ := (Complex.re_le_norm (⟪u true, v true⟫_ℂ)).trans (norm_inner_le_norm _ _)
  have hcs :
      (‖u false‖ * ‖v false‖ + ‖u true‖ * ‖v true‖) ^ 2 ≤
        (‖u false‖ ^ 2 + ‖v true‖ ^ 2) * (‖v false‖ ^ 2 + ‖u true‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u false‖ * ‖u true‖ - ‖v false‖ * ‖v true‖)]
  let err := ‖v false‖ ^ 2 + ‖u true‖ ^ 2
  have hcorrect : ‖u false‖ ^ 2 + ‖v true‖ ^ 2 = 2 - err := by dsimp [err]; linarith
  have hmono : (2 - err) * err ≤ 4 * (ε * (1 - ε)) := by
    have hdiff : 0 ≤ 2 * ε - err := by dsimp [err]; linarith
    have hsum : 0 ≤ 2 - 2 * ε - err := by linarith
    nlinarith [mul_nonneg hdiff hsum]
  rw [hcorrect] at hcs
  have hsqrt := Real.sq_sqrt (mul_nonneg he₀ (show 0 ≤ 1 - ε by linarith))
  have hbound : ‖u false‖ * ‖v false‖ + ‖u true‖ * ‖v true‖ ≤
      2 * Real.sqrt (ε * (1 - ε)) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith [hcs.trans hmono]
  simp only [PiLp.inner_apply, Fintype.sum_bool, Complex.add_re]
  linarith

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [DecidableEq I] [DecidableEq A] in
/-- The final edge progress is bounded by the edge count times the uniform overlap bound
obtained from the wrong-output probabilities. -/
theorem progress_final_le (R : InputRelation X Y I A) (T : ℕ) {ε : ℝ}
    (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1 / 2)
    (hleft : ∀ x, P.outcomeProbability (R.leftWord x) T true ≤ ε)
    (hright : ∀ y, P.outcomeProbability (R.rightWord y) T false ≤ ε) :
    P.progress R T ≤ (R.edges.card : ℝ) * (2 * Real.sqrt (ε * (1 - ε))) := by
  rw [progress, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro e _
  rw [← P.readout.inner_map_map]
  apply readout_overlap_le _ _ he₀ he₁
  · simp [P.state_norm]
  · simp [P.state_norm]
  · exact hleft e.1
  · exact hright e.2

/-- The loss factor in the positive relation bound is strictly positive for every fixed
error below one half. -/
theorem error_factor_pos {ε : ℝ} (he₀ : 0 ≤ ε) (he₁ : ε < 1 / 2) :
    0 < (1 - 2 * Real.sqrt (ε * (1 - ε))) / 2 := by
  have h := Real.sq_sqrt (mul_nonneg he₀ (show 0 ≤ 1 - ε by linarith))
  have hp : 0 < (1 - 2 * ε) ^ 2 := pow_pos (by linarith) 2
  have hsq : (2 * Real.sqrt (ε * (1 - ε))) ^ 2 < (1 : ℝ) ^ 2 := by nlinarith
  have hlt := (sq_lt_sq₀ (by positivity) zero_le_one).mp hsq
  linarith

/-- Positive relation query lower bound with transported parameters. Uniform degree lower
bounds m and n and an upper bound L on the edgewise load product can be used directly. -/
theorem query_lower_bound [Nonempty X] [Nonempty Y] (R : InputRelation X Y I A)
    (T : ℕ) {ε : ℝ} (he₀ : 0 ≤ ε) (he₁ : ε < 1 / 2)
    (hleft : ∀ x, P.outcomeProbability (R.leftWord x) T true ≤ ε)
    (hright : ∀ y, P.outcomeProbability (R.rightWord y) T false ≤ ε)
    {m n L : ℕ} (hL : 0 < L)
    (hdegX : ∀ x, m ≤ R.leftDegree x) (hdegY : ∀ y, n ≤ R.rightDegree y)
    (hload : R.maxLoadProduct ≤ L) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) / 2 * Real.sqrt ((m : ℝ) * n / L) ≤ T := by
  let c := 2 * Real.sqrt (ε * (1 - ε))
  let S := Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card Y)
  let B := 2 * Real.sqrt L * S
  have hs : 0 < S := by
    have hX := Fintype.card_pos (α := X)
    have hY := Fintype.card_pos (α := Y)
    dsimp [S]
    positivity
  have hb : 0 < (Real.sqrt (L : ℝ)) := Real.sqrt_pos.2 (by exact_mod_cast hL)
  have hfactor : 0 ≤ 1 - c := by
    have h := error_factor_pos he₀ he₁
    dsimp [c]
    linarith
  have hstep (t : ℕ) : P.progress R t - P.progress R (t + 1) ≤ B := by
    refine (le_abs_self _).trans ((P.progress_step_le R t).trans ?_)
    have hreal : (R.maxLoadProduct : ℝ) ≤ L := by exact_mod_cast hload
    dsimp [B, S]
    calc
      _ = 2 * Real.sqrt R.maxLoadProduct *
          (Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card Y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hreal) (by norm_num)) (by positivity)
  have htotal (t : ℕ) : (R.edges.card : ℝ) - P.progress R t ≤ t * B := by
    induction t with
    | zero => simp [progress_zero]
    | succ t ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith [hstep t]
  have hcountX : (Fintype.card X : ℝ) * m ≤ R.edges.card := by
    exact_mod_cast R.left_card_mul_le_edges hdegX
  have hcountY : (Fintype.card Y : ℝ) * n ≤ R.edges.card := by
    exact_mod_cast R.right_card_mul_le_edges hdegY
  have hcount : Real.sqrt ((m : ℝ) * n) * S ≤ R.edges.card := by
    have h := Real.sqrt_le_sqrt (mul_le_mul hcountX hcountY (by positivity) (by positivity))
    rw [← pow_two (R.edges.card : ℝ), Real.sqrt_sq (by positivity),
      show ((Fintype.card X : ℝ) * m) * ((Fintype.card Y : ℝ) * n) =
        ((m : ℝ) * n) * ((Fintype.card X : ℝ) * Fintype.card Y) by ring,
      Real.sqrt_mul (by positivity : 0 ≤ (m : ℝ) * n),
      Real.sqrt_mul (by positivity : 0 ≤ (Fintype.card X : ℝ))] at h
    exact h
  have hfinal := P.progress_final_le R T he₀ he₁.le hleft hright
  change P.progress R T ≤ (R.edges.card : ℝ) * c at hfinal
  have hgap : (1 - c) * (R.edges.card : ℝ) ≤ T * B := by linarith [htotal T]
  have hscaled := (mul_le_mul_of_nonneg_left hcount hfactor).trans hgap
  have hcancel : (1 - c) * Real.sqrt ((m : ℝ) * n) ≤ T * (2 * Real.sqrt L) := by
    apply le_of_mul_le_mul_right _ hs
    dsimp [B] at hscaled
    convert hscaled using 1 <;> ring
  change (1 - c) / 2 * Real.sqrt ((m : ℝ) * n / L) ≤ T
  rw [Real.sqrt_div (by positivity)]
  calc
    _ = (1 - c) * Real.sqrt ((m : ℝ) * n) / (2 * Real.sqrt (L : ℝ)) := by ring
    _ ≤ T := (div_le_iff₀ (show 0 < 2 * Real.sqrt (L : ℝ) by positivity)).mpr hcancel

/-- The positive relation bound with the actual minimum degrees and actual maximum load
product. A positive load is required to divide by its square root. -/
theorem query_lower_bound_exact [Nonempty X] [Nonempty Y] (R : InputRelation X Y I A)
    (T : ℕ) {ε : ℝ} (he₀ : 0 ≤ ε) (he₁ : ε < 1 / 2)
    (hleft : ∀ x, P.outcomeProbability (R.leftWord x) T true ≤ ε)
    (hright : ∀ y, P.outcomeProbability (R.rightWord y) T false ≤ ε)
    (hL : 0 < R.maxLoadProduct) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) / 2 *
      Real.sqrt ((R.minLeftDegree : ℝ) * R.minRightDegree / R.maxLoadProduct) ≤ T :=
  P.query_lower_bound R T he₀ he₁ hleft hright hL
    (fun x => Finset.inf'_le _ (Finset.mem_univ x))
    (fun y => Finset.inf'_le _ (Finset.mem_univ y)) le_rfl

end CoherentQuery
end Qatlib.Concepts.AdversaryBounds.RelationBounds
