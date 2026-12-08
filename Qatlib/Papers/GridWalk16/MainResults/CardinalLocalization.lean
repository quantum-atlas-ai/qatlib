/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GridWalk16.MainResults.Localization
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Localization of cardinal-step walks

[Høyer and Komeili, Lemmas 9–10](https://arxiv.org/abs/1612.08958v1)
bound the maximum displacement over all prefixes. The proof here averages
over the first move and bounds the remaining crossing probability by an
exponential function. For the square grid the move is uniform among the
four cardinal directions, so exactly one coordinate changes on each step.
The union bound over signed coordinates accommodates the resulting
dependence between the two coordinate paths.
-/

set_option autoImplicit false
noncomputable section

open Qatlib.Papers.GridWalk16.MainResults
open scoped BigOperators Classical

namespace Qatlib.Papers.GridWalk16.MainResults.CardinalLocalization

/-- Coordinate displacement after a prefix of a finite move record. -/
def coordinate {A : Type*} {T : ℕ} (step : A → ℤ)
    (path : Fin T → A) (t : ℕ) : ℤ :=
  ∑ i : Fin T, if (i : ℕ) < t then step (path i) else 0

/-- The first move contributes its step and leaves the shorter record
with one fewer step in the queried prefix. -/
theorem coordinate_cons {A : Type*} {T : ℕ} (step : A → ℤ)
    (a : A) (path : Fin T → A) (t : ℕ) :
    coordinate step (Fin.cons a path) (t + 1) = step a + coordinate step path t := by
  simp [coordinate, Fin.sum_univ_succ]

/-- The event of reaching the upper threshold at some prefix,
including the initial position. -/
def ReachesUpper {A : Type*} {T : ℕ} (step : A → ℤ) (x k : ℤ)
    (path : Fin T → A) : Prop :=
  ∃ t, t ≤ T ∧ k ≤ x + coordinate step path t

private def mean {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card A : ℝ)

private def indicator {A : Type*} (P : A → Prop) (a : A) : ℝ :=
  if P a then 1 else 0

private theorem mean_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) :
    mean (fun _ : A => c) = c := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c h

private theorem mean_mono {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (by positivity)

private theorem mean_mul_left {A : Type*} [Fintype A] (c : ℝ) (f : A → ℝ) :
    mean (fun a => c * f a) = c * mean f := by
  simp only [mean, ← Finset.mul_sum, mul_div_assoc]

private theorem mean_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    mean (fun a => f a + g a) = mean f + mean g := by
  simp only [mean, Finset.sum_add_distrib, add_div]

private theorem uniform_prob_mean {A : Type*} [Fintype A] (P : A → Prop)
    [DecidablePred P] : uniformProb P = mean (indicator P) := by
  classical
  unfold uniformProb mean
  congr 1
  have h : (∑ _a ∈ Finset.univ.filter P, (1 : ℝ)) =
      ((Finset.univ.filter P).card : ℝ) := by simp
  rw [← h, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hp : P a <;> simp [indicator, hp]

private theorem mean_cons {A : Type*} [Fintype A] {T : ℕ} (f : (Fin (T + 1) → A) → ℝ) :
    mean f = mean (fun a : A => mean (fun path : Fin T → A => f (Fin.cons a path))) := by
  let e := Fin.consEquiv (fun _ : Fin (T + 1) => A)
  have hc := Fintype.card_congr e
  have he (a : A) (path : Fin T → A) : e (a, path) = Fin.cons a path := rfl
  unfold mean
  rw [← e.sum_comp f, ← hc, Fintype.card_prod, Fintype.sum_prod_type, ← Finset.sum_div]
  simp only [he, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem reaches_cons {A : Type*} {T : ℕ} (step : A → ℤ) (x k : ℤ)
    (h : x < k) (a : A) (path : Fin T → A) :
    ReachesUpper step x k (Fin.cons a path) ↔ ReachesUpper step (x + step a) k path := by
  constructor
  · rintro ⟨t, ht, hkt⟩
    cases t with
    | zero => simp [coordinate] at hkt; omega
    | succ t =>
        rw [coordinate_cons, ← add_assoc] at hkt
        exact ⟨t, by omega, hkt⟩
  · rintro ⟨t, ht, hkt⟩
    refine ⟨t + 1, by omega, ?_⟩
    simpa only [coordinate_cons, ← add_assoc] using hkt

private theorem upper_bound {A : Type*} [Fintype A] [Nonempty A] (step : A → ℤ)
    (k : ℤ) (θ : ℝ) (hθ : 0 ≤ θ)
    (hm : mean (fun a => Real.exp (θ * (step a : ℝ))) ≤ Real.exp (θ ^ 2 / 2))
    (T : ℕ) (x : ℤ) :
    mean (indicator (fun path : Fin T → A => ReachesUpper step x k path)) ≤
      Real.exp (θ * ((x : ℝ) - (k : ℝ)) + (T : ℝ) * θ ^ 2 / 2) := by
  have hbound (n : ℕ) (x' : ℤ) (hk : k ≤ x') :
      1 ≤ Real.exp (θ * ((x' : ℝ) - (k : ℝ)) + (n : ℝ) * θ ^ 2 / 2) := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hcast : (k : ℝ) ≤ x' := by exact_mod_cast hk
    exact add_nonneg (mul_nonneg hθ (sub_nonneg.mpr hcast)) (by positivity)
  induction T generalizing x with
  | zero =>
      by_cases hk : k ≤ x
      · have hreach (path : Fin 0 → A) : ReachesUpper step x k path :=
          ⟨0, le_rfl, by simpa [coordinate] using hk⟩
        have hi : indicator (fun path : Fin 0 → A => ReachesUpper step x k path) =
            (fun _ => 1) := by funext path; simp [indicator, hreach path]
        rw [hi, mean_const]
        exact hbound 0 x hk
      · have hreach (path : Fin 0 → A) : ¬ ReachesUpper step x k path := by
          rintro ⟨t, ht, hkt⟩
          have ht' : t = 0 := by omega
          exact hk (by simpa [coordinate, ht'] using hkt)
        have hi : indicator (fun path : Fin 0 → A => ReachesUpper step x k path) =
            (fun _ => 0) := by funext path; simp [indicator, hreach path]
        rw [hi, mean_const]
        positivity
  | succ T ih =>
      by_cases hk : k ≤ x
      · have hreach (path : Fin (T + 1) → A) : ReachesUpper step x k path :=
          ⟨0, Nat.zero_le _, by simpa [coordinate] using hk⟩
        have hi : indicator (fun path : Fin (T + 1) → A => ReachesUpper step x k path) =
            (fun _ => 1) := by funext path; simp [indicator, hreach path]
        rw [hi, mean_const]
        exact hbound (T + 1) x hk
      · rw [mean_cons]
        simp only [indicator, reaches_cons step x k (lt_of_not_ge hk)]
        change mean (fun a : A =>
          mean (indicator fun path : Fin T → A => ReachesUpper step (x + step a) k path)) ≤ _
        have hexp (a : A) :
            Real.exp (θ * (((x + step a : ℤ) : ℝ) - (k : ℝ)) + (T : ℝ) * θ ^ 2 / 2) =
              Real.exp (θ * ((x : ℝ) - (k : ℝ)) + (T : ℝ) * θ ^ 2 / 2) *
                Real.exp (θ * (step a : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        calc
          _ ≤ mean (fun a : A =>
              Real.exp (θ * (((x + step a : ℤ) : ℝ) - (k : ℝ)) + (T : ℝ) * θ ^ 2 / 2)) :=
            mean_mono (fun a => ih (x + step a))
          _ = Real.exp (θ * ((x : ℝ) - (k : ℝ)) + (T : ℝ) * θ ^ 2 / 2) *
              mean (fun a => Real.exp (θ * (step a : ℝ))) := by
            simp_rw [hexp]
            exact mean_mul_left _ _
          _ ≤ Real.exp (θ * ((x : ℝ) - (k : ℝ)) + (T : ℝ) * θ ^ 2 / 2) *
              Real.exp (θ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
          _ = _ := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring

private theorem mean_union_le {A : Type*} [Fintype A] (P Q : A → Prop) :
    mean (indicator fun a => P a ∨ Q a) ≤ mean (indicator P) + mean (indicator Q) := by
  rw [← mean_add]
  apply mean_mono
  intro x
  by_cases hp : P x <;> by_cases hq : Q x <;> norm_num [indicator, hp, hq]

private theorem mean_complement {A : Type*} [Fintype A] [Nonempty A] (P : A → Prop) :
    mean (indicator P) + mean (indicator fun a => ¬ P a) = 1 := by
  rw [← mean_add]
  have h (x : A) : indicator P x + indicator (fun a => ¬ P a) x = 1 := by
    by_cases hp : P x <;> simp [indicator, hp]
  simp only [h, mean_const]

/-- The four equiprobable outcomes choose an axis and a sign.
The unused coordinate is unchanged in that move. -/
def cardinalStep (axis : Bool) (a : Bool × Bool) : ℤ :=
  if a.1 = axis then lineStep a.2 else 0

/-- Both coordinates of the move record stay within the specified radius. -/
def CardinalLocalized {T : ℕ} (k : ℤ) (path : Fin T → Bool × Bool) : Prop :=
  (∀ t ≤ T, |coordinate (cardinalStep false) path t| ≤ k) ∧
  (∀ t ≤ T, |coordinate (cardinalStep true) path t| ≤ k)

/-- The two finite prefix tests decide cardinal localization. -/
instance instDecidableCardinalLocalized {T : ℕ} (k : ℤ) (path : Fin T → Bool × Bool) :
    Decidable (CardinalLocalized k path) := by
  unfold CardinalLocalized
  infer_instance

private theorem cardinal_mgf (axis : Bool) (θ : ℝ) :
    mean (fun a => Real.exp (θ * (cardinalStep axis a : ℝ))) ≤ Real.exp (θ ^ 2 / 2) := by
  have hs : (Real.exp θ + Real.exp (-θ) + 2) / 4 ≤ Real.exp (θ ^ 2 / 2) := by
    have hc := Real.cosh_le_exp_half_sq θ
    rw [Real.cosh_eq] at hc
    have he : 1 ≤ Real.exp (θ ^ 2 / 2) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by positivity)
    linarith
  cases axis <;>
    norm_num [mean, Fintype.sum_prod_type, Fintype.sum_bool, cardinalStep, lineStep] <;>
    linarith

private theorem line_mgf (θ : ℝ) :
    mean (fun a => Real.exp (θ * (lineStep a : ℝ))) ≤ Real.exp (θ ^ 2 / 2) := by
  have h := Real.cosh_le_exp_half_sq θ
  rw [Real.cosh_eq] at h
  simpa [mean, Fintype.sum_bool, lineStep, add_comm] using h

private theorem coordinate_neg {A : Type*} {T : ℕ} (step : A → ℤ)
    (path : Fin T → A) (t : ℕ) :
    coordinate (fun a => -step a) path t = -(coordinate step path t) := by
  simp only [coordinate, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

private theorem upper_at_radius {A : Type*} [Fintype A] [Nonempty A]
    (step : A → ℤ) (hm : ∀ θ : ℝ,
      mean (fun a => Real.exp (θ * (step a : ℝ))) ≤ Real.exp (θ ^ 2 / 2))
    (T : ℕ) (hT : 0 < T) (k : ℤ) (hk : 4 * Real.sqrt T ≤ (k : ℝ)) :
    mean (indicator (fun path : Fin T → A => ReachesUpper step 0 k path)) ≤ Real.exp (-8) := by
  have hT₀ : (0 : ℝ) < T := by exact_mod_cast hT
  have hs := Real.sqrt_pos.2 hT₀
  let θ := 4 / Real.sqrt T
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  refine (upper_bound step k θ hθ (hm θ) T 0).trans (Real.exp_le_exp.mpr ?_)
  have hlin := mul_le_mul_of_nonneg_left hk hθ
  have hc : θ * (4 * Real.sqrt T) = 16 := by
    dsimp [θ]
    field_simp [hs.ne']
    norm_num
  have hq : (T : ℝ) * θ ^ 2 / 2 = 8 := by
    dsimp [θ]
    rw [div_pow, Real.sq_sqrt hT₀.le]
    field_simp [hT₀.ne']
    ring
  push_cast
  linarith

private theorem coordinate_failure {A : Type*} [Fintype A] [Nonempty A]
    (step : A → ℤ) (hm : ∀ θ : ℝ,
      mean (fun a => Real.exp (θ * (step a : ℝ))) ≤ Real.exp (θ ^ 2 / 2))
    (T : ℕ) (hT : 0 < T) (k : ℤ) (hk : 4 * Real.sqrt T ≤ (k : ℝ)) :
    mean (indicator (fun path : Fin T → A => ¬ ∀ t ≤ T, |coordinate step path t| ≤ k)) ≤
      2 * Real.exp (-8) := by
  have hm' (θ : ℝ) :
      mean (fun a => Real.exp (θ * (-(step a) : ℤ))) ≤ Real.exp (θ ^ 2 / 2) := by
    simpa [mul_neg, neg_mul] using hm (-θ)
  refine (mean_mono (g := indicator (fun path : Fin T → A =>
    ReachesUpper step 0 k path ∨ ReachesUpper (fun a => -step a) 0 k path)) ?_).trans ?_
  · intro path
    by_cases hf : ¬ ∀ t ≤ T, |coordinate step path t| ≤ k
    · push Not at hf
      obtain ⟨t, ht, hbig⟩ := hf
      have hreach : ReachesUpper step 0 k path ∨
          ReachesUpper (fun a => -step a) 0 k path := by
        rw [abs_eq_max_neg, lt_max_iff] at hbig
        rcases hbig with h | h
        · exact Or.inl ⟨t, ht, by simpa using h.le⟩
        · exact Or.inr ⟨t, ht, by simpa [coordinate_neg] using h.le⟩
      simp [indicator, show ¬ ∀ t ≤ T, |coordinate step path t| ≤ k from
        fun h => (not_le_of_gt hbig) (h t ht), hreach]
    · unfold indicator
      rw [ite_eq_right hf]
      split_ifs <;> norm_num
  · exact (mean_union_le _ _).trans (by
      linarith [upper_at_radius step hm T hT k hk, upper_at_radius _ hm' T hT k hk])

/-- Lemma 9 for actual uniform line-walk records. The estimate holds at
every integer radius at least `4 * sqrt T`, hence also at its ceiling. -/
theorem line_localization (T : ℕ) (hT : 0 < T) (k : ℤ) (hk : 4 * Real.sqrt T ≤ (k : ℝ)) :
    1 - 1 / 745 ≤ uniformProb (lineLocalized T k) := by
  have h := coordinate_failure lineStep line_mgf T hT k hk
  have hp := mean_complement (fun path : LineWalk T => ∀ t ≤ T, |coordinate lineStep path t| ≤ k)
  have hloc (path : LineWalk T) :
      lineLocalized T k path ↔ ∀ t ≤ T, |coordinate lineStep path t| ≤ k := by
    simp only [lineLocalized, Finset.mem_range, Nat.lt_succ_iff, coordinate, linePos]
  have heq : lineLocalized T k =
      (fun path : LineWalk T => ∀ t ≤ T, |coordinate lineStep path t| ≤ k) :=
    funext (fun path => propext (hloc path))
  rw [uniform_prob_mean, heq]
  linarith [four_exp_neg_eight_lt_inv_745, Real.exp_pos (-8)]

/-- Lemma 10 for actual cardinal-step grid walks, using one common
direction record for both coordinates. -/
theorem cardinal_grid_localization (T : ℕ) (hT : 0 < T) (k : ℤ)
    (hk : 4 * Real.sqrt T ≤ (k : ℝ)) :
    1 - 2 / 745 ≤ uniformProb (CardinalLocalized (T := T) k) := by
  let P (path : Fin T → Bool × Bool) := ∀ t ≤ T, |coordinate (cardinalStep false) path t| ≤ k
  let Q (path : Fin T → Bool × Bool) := ∀ t ≤ T, |coordinate (cardinalStep true) path t| ≤ k
  have h := mean_complement (fun path => P path ∧ Q path)
  have hu := mean_union_le (fun path => ¬ P path) (fun path => ¬ Q path)
  have hr := coordinate_failure (cardinalStep false) (cardinal_mgf false) T hT k hk
  have hc := coordinate_failure (cardinalStep true) (cardinal_mgf true) T hT k hk
  simp only [not_and_or] at h
  rw [uniform_prob_mean]
  change 1 - 2 / 745 ≤ mean (indicator (fun path => P path ∧ Q path))
  linarith [four_exp_neg_eight_lt_inv_745]

end Qatlib.Papers.GridWalk16.MainResults.CardinalLocalization
