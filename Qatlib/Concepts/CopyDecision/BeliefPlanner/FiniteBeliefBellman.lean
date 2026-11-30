/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite-horizon static hidden-state Bellman regularity

The value recursion acts on unnormalized belief masses. Its continuation
branch is exactly the observation-weighted posterior Bellman expression.
This representation controls the Lipschitz constant even at beliefs
where some observations have zero probability.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace Qatlib.Concepts.CopyDecision.BeliefPlanner

/-- The finite hidden state stays fixed, with a stochastic observation
law for each measurement. Each declaration and measurement has a loss. -/
structure StaticModel (S D A O : Type*) [Fintype O] where
  likelihood : A → O → S → ℝ
  likelihood_nonneg : ∀ a o s, 0 ≤ likelihood a o s
  likelihood_sum : ∀ a s, ∑ o, likelihood a o s = 1
  declarationCost : D → S → ℝ
  measurementCost : A → S → ℝ

/-- A normalized belief on the finite hidden state space. -/
structure Belief (S : Type*) [Fintype S] where
  weight : S → ℝ
  nonneg : ∀ s, 0 ≤ weight s
  total : ∑ s, weight s = 1

variable {S D A O : Type*} [Fintype S] [Fintype O]

/-- Finite ℓ¹ distance on belief masses. -/
def massDist (x y : S → ℝ) : ℝ := ∑ s, |x s - y s|

/-- The unnormalized posterior obtained from a measurement and observation. -/
def updateMass (M : StaticModel S D A O) (a : A) (o : O) (x : S → ℝ) : S → ℝ :=
  fun s => M.likelihood a o s * x s

/-- The probability of observing `o` under a normalized belief. -/
def obsProb (M : StaticModel S D A O) (a : A) (o : O) (b : Belief S) : ℝ :=
  ∑ s, updateMass M a o b.weight s

/-- An observation probability is nonnegative under any belief. -/
theorem obsProb_nonneg (M : StaticModel S D A O) (a : A) (o : O) (b : Belief S) :
    0 ≤ obsProb M a o b :=
  Finset.sum_nonneg fun s _ => mul_nonneg (M.likelihood_nonneg a o s) (b.nonneg s)

/-- The observation probabilities for one action sum to one. -/
theorem sum_obsProb (M : StaticModel S D A O) (a : A) (b : Belief S) :
    ∑ o, obsProb M a o b = 1 := by
  unfold obsProb updateMass
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, M.likelihood_sum, one_mul, b.total]

/-- A zero-mass observation reuses the prior as a default posterior.
Its Bellman contribution is zero regardless of that default. -/
def posterior (M : StaticModel S D A O) (a : A) (o : O) (b : Belief S) : Belief S :=
  if h : 0 < obsProb M a o b then
    { weight := fun s => updateMass M a o b.weight s / obsProb M a o b
      nonneg := fun s => div_nonneg (mul_nonneg (M.likelihood_nonneg a o s) (b.nonneg s)) h.le
      total := by rw [← Finset.sum_div]; exact div_self h.ne' }
  else b

/-- The posterior multiplied by its observation probability recovers
the original mass vector, including observations with zero mass. -/
theorem updateMass_eq_prob_mul_posterior (M : StaticModel S D A O) (a : A) (o : O)
    (b : Belief S) :
    updateMass M a o b.weight =
      fun s => obsProb M a o b * (posterior M a o b).weight s := by
  funext s
  unfold posterior
  split
  · rename_i h
    change _ = obsProb M a o b * (updateMass M a o b.weight s / obsProb M a o b)
    field_simp
  · rename_i h
    have hz : obsProb M a o b = 0 := le_antisymm (le_of_not_gt h) (obsProb_nonneg M a o b)
    have hs (i : S) : 0 ≤ updateMass M a o b.weight i :=
      mul_nonneg (M.likelihood_nonneg a o i) (b.nonneg i)
    have hs0 : updateMass M a o b.weight s = 0 :=
      le_antisymm ((Finset.single_le_sum (fun i _ => hs i) (Finset.mem_univ s)).trans_eq hz) (hs s)
    rw [hz, zero_mul, hs0]

/-- Observation splitting preserves total ℓ¹ distance before normalization. -/
theorem sum_updateMass_dist (M : StaticModel S D A O) (a : A) (x y : S → ℝ) :
    ∑ o, massDist (updateMass M a o x) (updateMass M a o y) = massDist x y := by
  simp only [massDist, updateMass, ← mul_sub, abs_mul, abs_of_nonneg (M.likelihood_nonneg a _ _)]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, M.likelihood_sum, one_mul]

/-- The minimum cost over a finite nonempty action family. -/
def minCost {B : Type*} [Fintype B] [Nonempty B] (f : B → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty f

/-- Each action score is at least the finite minimum. -/
theorem minCost_le {B : Type*} [Fintype B] [Nonempty B] (f : B → ℝ) (b : B) :
    minCost f ≤ f b := Finset.inf'_le f (Finset.mem_univ b)

/-- Any common lower bound on the scores bounds their minimum. -/
theorem le_minCost {B : Type*} [Fintype B] [Nonempty B] (f : B → ℝ) {z : ℝ}
    (h : ∀ b, z ≤ f b) : z ≤ minCost f :=
  Finset.le_inf' _ _ fun b _ => h b

/-- A nonempty finite action family contains a minimizer. -/
theorem exists_minCost_eq {B : Type*} [Fintype B] [Nonempty B] (f : B → ℝ) :
    ∃ b, minCost f = f b := by
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_inf' (f := f) Finset.univ_nonempty
  exact ⟨b, hb⟩

/-- A uniform comparison of action scores transfers to their exact minima. -/
theorem minCost_sub_abs_le {B : Type*} [Fintype B] [Nonempty B] {f g : B → ℝ} {ε : ℝ}
    (h : ∀ b, |f b - g b| ≤ ε) : |minCost f - minCost g| ≤ ε := by
  obtain ⟨b, hb⟩ := exists_minCost_eq f
  obtain ⟨c, hc⟩ := exists_minCost_eq g
  exact abs_le.mpr
    ⟨by linarith [(abs_le.mp (h b)).1, minCost_le g b],
     by linarith [(abs_le.mp (h c)).2, minCost_le f c]⟩

private theorem minCost_mul {B : Type*} [Fintype B] [Nonempty B] (f : B → ℝ)
    {r : ℝ} (hr : 0 ≤ r) : minCost (fun b => r * f b) = r * minCost f := by
  obtain ⟨b, hb⟩ := exists_minCost_eq f
  apply le_antisymm
  · rw [hb]
    exact minCost_le _ b
  · exact le_minCost _ fun c => mul_le_mul_of_nonneg_left (minCost_le f c) hr

/-- Linear loss evaluated on the current masses. -/
def linearCost (cost x : S → ℝ) : ℝ := ∑ s, cost s * x s

private theorem linearCost_mul (cost x : S → ℝ) (r : ℝ) :
    linearCost cost (fun s => r * x s) = r * linearCost cost x := by
  simp only [linearCost, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

private theorem linearCost_sub_abs_le (cost x y : S → ℝ) {C : ℝ}
    (hC : ∀ s, |cost s| ≤ C) :
    |linearCost cost x - linearCost cost y| ≤ C * massDist x y := by
  simp only [linearCost, massDist, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun s _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hC s) (abs_nonneg _)

variable [Fintype D] [Nonempty D]
/-- Choose a declaration immediately and pay its expected loss. -/
def stopCost (M : StaticModel S D A O) (x : S → ℝ) : ℝ :=
  minCost fun d => linearCost (M.declarationCost d) x

variable [Fintype A]
/-- Exact remaining-horizon value. The `none` action declares immediately. -/
def value (M : StaticModel S D A O) : ℕ → (S → ℝ) → ℝ
  | 0, x => stopCost M x
  | n + 1, x => minCost fun
    | none => stopCost M x
    | some a =>
        linearCost (M.measurementCost a) x + ∑ o, value M n (updateMass M a o x)

/-- The value is positively homogeneous in the unnormalized belief. -/
theorem value_mul (M : StaticModel S D A O) (n : ℕ) (x : S → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    value M n (fun s => r * x s) = r * value M n x := by
  have hstop (y : S → ℝ) : stopCost M (fun s => r * y s) = r * stopCost M y := by
    simp only [stopCost, linearCost_mul, minCost_mul _ hr]
  induction n generalizing x with
  | zero => exact hstop x
  | succ n ih =>
    rw [value, value, ← minCost_mul _ hr]
    congr 1
    funext a
    cases a with
    | none => exact hstop x
    | some a =>
      simp only [linearCost_mul, mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro o _
      have he : updateMass M a o (fun s => r * x s) =
          fun s => r * updateMass M a o x s := by
        funext s
        simp only [updateMass]
        ring
      rw [he, ih]

/-- The mass recursion is exactly the normalized, observation-weighted
Bayes recursion, including zero-probability observations. -/
theorem value_succ_bayes (M : StaticModel S D A O) (n : ℕ) (b : Belief S) :
    value M (n + 1) b.weight = minCost (fun
      | none => stopCost M b.weight
      | some a => linearCost (M.measurementCost a) b.weight +
          ∑ o, obsProb M a o b * value M n (posterior M a o b).weight) := by
  rw [value]
  congr 1
  funext a
  cases a with
  | none => rfl
  | some a =>
    apply congrArg (fun z => linearCost (M.measurementCost a) b.weight + z)
    apply Finset.sum_congr rfl
    intro o _
    rw [updateMass_eq_prob_mul_posterior M a o b, value_mul M n _ (obsProb_nonneg M a o b)]

/-- Uniform componentwise cost bounds yield a linear-in-horizon
ℓ¹ Lipschitz constant, without a lower bound on observation probability. -/
theorem value_sub_abs_le (M : StaticModel S D A O) {T C : ℝ}
    (hC : 0 ≤ C)
    (hterm : ∀ d s, |M.declarationCost d s| ≤ T)
    (hstep : ∀ a s, |M.measurementCost a s| ≤ C) (n : ℕ) (x y : S → ℝ) :
    |value M n x - value M n y| ≤ (T + (n : ℝ) * C) * massDist x y := by
  have hstop (x y : S → ℝ) : |stopCost M x - stopCost M y| ≤ T * massDist x y :=
    minCost_sub_abs_le fun d => linearCost_sub_abs_le _ _ _ (hterm d)
  induction n generalizing x y with
  | zero => simpa [value] using hstop x y
  | succ n ih =>
    rw [value, value]
    apply minCost_sub_abs_le
    intro action
    cases action with
    | none =>
      exact (hstop x y).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    | some a =>
      simp only
      have hh : |(∑ o, value M n (updateMass M a o x)) -
          (∑ o, value M n (updateMass M a o y))| ≤ (T + (n : ℝ) * C) * massDist x y := by
        rw [← Finset.sum_sub_distrib, ← sum_updateMass_dist M a x y, Finset.mul_sum]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun o _ => ih (updateMass M a o x) (updateMass M a o y))
      have hc := linearCost_sub_abs_le (M.measurementCost a) x y (hstep a)
      rw [add_sub_add_comm]
      calc
        _ ≤ _ := abs_add_le _ _
        _ ≤ C * massDist x y + (T + (n : ℝ) * C) * massDist x y := add_le_add hc hh
        _ = _ := by push_cast; ring

end Qatlib.Concepts.CopyDecision.BeliefPlanner
