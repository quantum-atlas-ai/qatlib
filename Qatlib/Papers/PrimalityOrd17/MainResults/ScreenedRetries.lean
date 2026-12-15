/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.PrimalityOrd17.NativeTrial
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.ProbabilityInterfacesDefs
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

@[expose] public section

/-!
# Bounded screening and order-finding retries

Algorithm 1 of arXiv:1711.02616v1 uses a gcd and half-exponent screen before
calling order finding. The finite driver validates every returned witness
and records calls only when the screened residue is minus one. An order call
may fail to return a result; a full-order response must be certified correct.
-/

set_option autoImplicit false

namespace Qatlib.Papers.PrimalityOrd17.MainResults.ScreenedRetries

open Qatlib.Foundations.OrderPrimality.Certificates
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass independent)
open scoped BigOperators

/-- Result of the classical screen for one candidate. -/
inductive Screen where
  | factor (d : ℕ)
  | euler
  | retry
  | query
  deriving DecidableEq

/-- The first two classical checks of Algorithm 1, in their execution order. -/
def screen (N a : ℕ) : Screen :=
  if Nat.gcd a N ≠ 1 then .factor (Nat.gcd a N)
  else
    let x := (a : ZMod N) ^ ((N - 1) / 2)
    if x = 1 then .retry else if x = -1 then .query else .euler

/-- A definitive witness retains the source candidate or the returned factor. -/
inductive Witness where
  | factor (d : ℕ)
  | euler (a : ℕ)
  | prime (a : ℕ)
  deriving DecidableEq

/-- The mathematical meaning of a returned definitive witness. -/
def Witness.Valid (N : ℕ) : Witness → Prop
  | .factor d => 1 < d ∧ d < N ∧ d ∣ N ∧ ¬ N.Prime
  | .euler a => (a : ZMod N) ^ ((N - 1) / 2) ≠ 1 ∧
      (a : ZMod N) ^ ((N - 1) / 2) ≠ -1 ∧ ¬ N.Prime
  | .prime a => ∃ h : a.Coprime N, orderOf (ZMod.unitOfCoprime a h) = N - 1 ∧ N.Prime

/-- Only a claimed full order can be accepted, so correctness of that reply is sufficient. -/
def VerifiedFullOrder (N : ℕ) (probe : ℕ → Option ℕ) : Prop :=
  ∀ a (h : a.Coprime N), probe a = some (N - 1) →
    orderOf (ZMod.unitOfCoprime a h) = N - 1

/-- A screened trial with at most one backend call. A missing or non-full reply retries. -/
def trial (N : ℕ) (probe : ℕ → Option ℕ) (a : ℕ) : Option Witness × ℕ :=
  match screen N a with
  | .factor d => (some (.factor d), 0)
  | .euler => (some (.euler a), 0)
  | .retry => (none, 0)
  | .query => ((if probe a = some (N - 1) then some (.prime a) else none), 1)

/-- Execute the finite candidate stream, keeping the first definitive witness and charging only
the order calls actually reached. An exhausted stream can return no evidence. -/
def run (N : ℕ) (probe : ℕ → Option ℕ) : List ℕ → Option Witness × ℕ
  | [] => (none, 0)
  | a :: rest =>
    let (w, q) := trial N probe a
    match w with
    | some _ => (w, q)
    | none =>
      let (v, q') := run N probe rest
      (v, q + q')

/-- A prime input has only the two half-power roots for each nonzero candidate. -/
theorem prime_half_power {N a : ℕ} (hp : N.Prime) (hodd : Odd N) (ha : 0 < a) (haN : a < N) :
    (a : ZMod N) ^ ((N - 1) / 2) = 1 ∨ (a : ZMod N) ^ ((N - 1) / 2) = -1 := by
  let : Fact N.Prime := ⟨hp⟩
  have hz : (a : ZMod N) ≠ 0 := by
    intro h
    exact (not_le_of_gt haN) (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff a N).mp h))
  apply sq_eq_one_iff.mp
  have hdouble : ((N - 1) / 2) * 2 = N - 1 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  rw [← pow_mul, hdouble, ZMod.pow_card_sub_one_eq_one hz]

/-- Each definitive trial witness is valid on an odd input above two. -/
theorem trial_sound {N a : ℕ} (hN : 3 ≤ N) (hodd : Odd N) (ha : 1 < a) (haN : a < N)
    (probe : ℕ → Option ℕ) (hprobe : VerifiedFullOrder N probe)
    {w : Witness} (hw : (trial N probe a).1 = some w) : w.Valid N := by
  by_cases hg : Nat.gcd a N = 1
  · by_cases hone : (a : ZMod N) ^ ((N - 1) / 2) = 1
    · simp [trial, screen, hg, hone] at hw
    · by_cases hm : (a : ZMod N) ^ ((N - 1) / 2) = -1
      · have hs : screen N a = .query := by
          rw [screen, ite_eq_right (fun h : Nat.gcd a N ≠ 1 => h hg),
            ite_eq_right hone, ite_eq_left hm]
        by_cases hr : probe a = some (N - 1)
        · have he : w = .prime a := by
            simpa [trial, hs, hr] using hw.symm
          subst w
          have horder := hprobe a hg hr
          exact ⟨hg, horder, orderOf_eq_pred_prime (by omega) _ horder⟩
        · simp [trial, hs, hr] at hw
      · have he : w = .euler a := by
          simpa [trial, screen, hg, hone, hm] using hw.symm
        subst w
        exact ⟨hone, hm, fun hp => (prime_half_power hp hodd (by omega) haN).elim hone hm⟩
  · have he : w = .factor (Nat.gcd a N) := by
      simpa [trial, screen, hg] using hw.symm
    subst w
    have hd : 0 < Nat.gcd a N := Nat.gcd_pos_of_pos_left N (by omega)
    exact ⟨by omega, (Nat.gcd_le_left N (by omega)).trans_lt haN, Nat.gcd_dvd_right a N,
      gcd_witness_not_prime (by omega) haN hg⟩

/-- Every certificate from the bounded procedure is valid, regardless of exhausted trials. -/
theorem run_sound {N : ℕ} (hN : 3 ≤ N) (hodd : Odd N) (probe : ℕ → Option ℕ)
    (hprobe : VerifiedFullOrder N probe) (candidates : List ℕ)
    (hrange : ∀ a ∈ candidates, 1 < a ∧ a < N) {w : Witness}
    (hw : (run N probe candidates).1 = some w) : w.Valid N := by
  induction candidates with
  | nil => simp [run] at hw
  | cons a rest ih =>
    have ha := hrange a (List.mem_cons_self)
    have hrest (b : ℕ) (hb : b ∈ rest) := hrange b (List.mem_cons_of_mem a hb)
    cases htrial : trial N probe a with
    | mk ans _ =>
      cases ans with
      | none =>
        apply ih hrest
        simpa only [run, htrial] using hw
      | some _ =>
        apply trial_sound hN hodd ha.1 ha.2 probe hprobe
        simpa only [run, htrial] using hw

/-- Reserve one call for every candidate that passes the half-exponent screen. -/
def queryBudget (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: rest => (if screen N a = .query then 1 else 0) + queryBudget N rest

/-- The query reservation counts only candidates that could enter order finding. -/
theorem run_queries_le (N : ℕ) (probe : ℕ → Option ℕ) (candidates : List ℕ) :
    (run N probe candidates).2 ≤ queryBudget N candidates := by
  induction candidates with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    cases hs : screen N a <;> simp [run, trial, queryBudget, hs]
    · exact ih
    · by_cases hp : probe a = some (N - 1) <;> simp [hp, ih]

/-- Exhaustion means every trial in the available stream returned no witness. -/
theorem run_exhausted_iff (N : ℕ) (probe : ℕ → Option ℕ) (candidates : List ℕ) :
    (run N probe candidates).1 = none ↔ ∀ a ∈ candidates, (trial N probe a).1 = none := by
  induction candidates with
  | nil => simp [run]
  | cons a rest ih =>
    cases h : trial N probe a with
    | mk ans cost =>
      cases ans <;> simp [run, h, ih]

open scoped Classical in
/-- The actual bounded driver exhausts independent draws with probability (p^k), where
`p` is the probability that its screened single trial returns no evidence. -/
theorem independent_exhaustion_mass {A : Type} [Fintype A] (N k : ℕ)
    (probe : ℕ → Option ℕ) (draw : A → ℕ) (p : FinDist A) :
    eventMass (independent (fun _ : Fin k => p))
        (fun ω => (run N probe (List.ofFn (fun i => draw (ω i)))).1 = none) =
      eventMass p (fun a => (trial N probe (draw a)).1 = none) ^ k := by
  classical
  let miss (a : A) : Prop := (trial N probe (draw a)).1 = none
  have hf (ω : Fin k → A) :
      (run N probe (List.ofFn (fun i => draw (ω i)))).1 = none ↔ ∀ i, miss (ω i) := by
    rw [run_exhausted_iff]
    constructor
    · intro h i
      exact h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    · intro h a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact h i
  have hprod (ω : Fin k → A) :
      (if (run N probe (List.ofFn (fun i => draw (ω i)))).1 = none
        then ∏ i, p.prob (ω i) else 0) =
      ∏ i, if miss (ω i) then p.prob (ω i) else 0 := by
    by_cases hall : ∀ i, miss (ω i)
    · rw [ite_eq_left ((hf ω).mpr hall)]
      exact Finset.prod_congr rfl (fun i _ => (ite_eq_left (hall i)).symm)
    · rw [ite_eq_right (fun h => hall ((hf ω).mp h))]
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
  simp only [eventMass, Finset.sum_filter, independent]
  simp_rw [hprod]
  have hsum :
      (∑ ω : Fin k → A, ∏ i, if miss (ω i) then p.prob (ω i) else 0) =
        ∏ _i : Fin k, ∑ a : A, if miss a then p.prob a else 0 := by
    simpa only [Fintype.piFinset_univ] using
      (Finset.prod_univ_sum (t := fun _ : Fin k => (Finset.univ : Finset A))
        (f := fun _ a => if miss a then p.prob a else 0)).symm
  rw [hsum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Qatlib.Papers.PrimalityOrd17.MainResults.ScreenedRetries
