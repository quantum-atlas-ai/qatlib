/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.QSPIto26.MainResults.PolynomialTime.MQSPComplexity
import Mathlib.Tactic

/-!
# Necessary and attained signal budgets of multivariable QSP words

[ItoEtAl2026], Eqs. (6)–(11), counts each occurrence of A(a_j) as one signal call.
The m-variable Laurent degree is the sum of the individual absolute-exponent
degrees. Bound each coordinate by the number of actual calls to that variable,
for every matrix entry. For a pair accepted by the constructive decision
specification, its degree is also an attainable budget.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.QSPIto26.MainResults

open Qatlib.Papers.QSPIto26.MainResults
open Core
open scoped Matrix BigOperators

private abbrev Mat (m : ℕ) := Matrix (Fin 2) (Fin 2) (MLaurent m)

private def Bounded {m : ℕ} (j : Fin m) (M : Mat m) (d : ℕ) :=
  ∀ r c, degVar j (M r c) ≤ d

private theorem mul_bounded {m : ℕ} {j : Fin m} {M K : Mat m} {a b : ℕ}
    (hM : Bounded j M a) (hK : Bounded j K b) : Bounded j (M*K) (a+b) := by
  intro r c
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  apply (Lemma4.degVar_add_le j _ _).trans
  exact max_le ((Lemma4.degVar_mul_le j _ _).trans (Nat.add_le_add (hM r 0) (hK 0 c)))
    ((Lemma4.degVar_mul_le j _ _).trans (Nat.add_le_add (hM r 1) (hK 1 c)))

private theorem phase_bounded {m : ℕ} (j : Fin m) (θ : ℝ) : Bounded j (phaseOp θ) 0 := by
  intro r c
  fin_cases r <;> fin_cases c <;> simp [phaseOp,Lemma7.degVar_C',Lemma4.degVar_zero]

private theorem signal_bounded {m : ℕ} (j t : Fin m) : Bounded j (signalOp t) (if j=t then 1 else 0) := by
  intro r c
  fin_cases r <;> fin_cases c <;> simp only [signalOp, Matrix.of_apply, Matrix.cons_val']
  all_goals apply (Lemma4.degVar_mul_le j _ _).trans; rw [Lemma7.degVar_C',zero_add]
  all_goals first | exact Lemma7.degVar_varSum_le j t | exact Lemma7.degVar_varDiff_le j t

private theorem tail_bounded {m : ℕ} (j : Fin m) (xs : List (Fin m × ℝ)) :
    Bounded j ((xs.map (fun p => signalOp p.1 * phaseOp p.2)).prod)
      ((xs.map Prod.fst).count j) := by
  induction xs with
  | nil =>
    intro r c
    fin_cases r <;> fin_cases c <;> simp [Lemma4.degVar_one,Lemma4.degVar_zero]
  | cons x xs ih =>
    have h := mul_bounded (mul_bounded (signal_bounded j x.1) (phase_bounded j x.2)) ih
    by_cases hj : x.1 = j <;> simpa [hj,Ne.symm, List.count_cons,Nat.add_comm] using h

/-- Every matrix entry has absolute degree in a_j bounded by the actual occurrences
of that signal in the sequence of Eq. (6). No leading-coefficient assumption is needed. -/
theorem word_degree_le_calls {m n : ℕ} (φ : Fin (n+1) → ℝ) (s : Fin n → Fin m)
    (j : Fin m) (r c : Fin 2) :
    degVar j (wordMatrix n φ s r c) ≤ (List.ofFn s).count j := by
  let xs := List.ofFn (fun k : Fin n => (s k,φ k.succ))
  have h := mul_bounded (phase_bounded j (φ 0)) (tail_bounded j xs) r c
  simpa [wordMatrix,xs,List.map_ofFn,Function.comp_def] using h

/-- The sum of coordinate degrees is a lower bound for the number of signals in
every actual constructing word of arbitrary length. -/
theorem degree_le_signal_budget {m n : ℕ} (P Q : MLaurent m) (h : Constructible n P Q) :
    degTotal P ≤ n := by
  classical
  obtain ⟨φ,s,hw⟩ := h
  have hp := congrFun (congrFun hw 0) 0
  change wordMatrix n φ s 0 0 = P at hp
  unfold degTotal
  rw [←hp]
  refine (Finset.sum_le_sum fun j _ => word_degree_le_calls φ s j 0 0).trans_eq ?_
  have sumCounts (xs : List (Fin m)) : ∑ j, xs.count j = xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.count_cons,Finset.sum_add_distrib,ih,List.length_cons]
      simp
  simpa using sumCounts (List.ofFn s)

/-- Acceptance by Algorithm 1 at any budget implies acceptance at the exact total
degree. Every larger accepted budget differs from it by an even number. -/
theorem accepted_signal_budget {m : ℕ} (P Q : MLaurent m) (n : ℕ) (h : mqspCDA P Q n = true) :
    mqspCDA P Q (degTotal P) = true ∧ ∃ t, n = degTotal P + 2*t := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have hz : ZeroStep P Q := by simpa [mqspCDA] using h
      obtain ⟨θ,rfl,rfl⟩ := hz
      have hd : degTotal (C' (Complex.exp (Complex.I * (θ : ℂ))) : MLaurent m) = 0 := by
        simp [degTotal,Lemma7.degVar_C']
      rw [hd]
      exact ⟨h,0,rfl⟩
    | succ n =>
      by_cases hd : degTotal P + 2 ≤ n+1
      · have h' : mqspCDA P Q (n+1-2) = true := by simpa [mqspCDA,hd] using h
        obtain ⟨h0,t,ht⟩ := ih (n+1-2) (by omega) h'
        exact ⟨h0,t+1,by omega⟩
      · have he : degTotal P = n+1 := by
          by_contra hn
          simp [mqspCDA,hd,hn] at h
        exact ⟨he ▸ h,0,by omega⟩

/-- On any accepted pair, Algorithm 1 accepts precisely the budgets of the
same parity above its minimal signal count. Extra pairs cost two signals. -/
theorem accepted_lengths_iff {m n : ℕ} (P Q : MLaurent m) (h : mqspCDA P Q n = true) (k : ℕ) :
    mqspCDA P Q k = true ↔ ∃ t, k = degTotal P + 2*t := by
  constructor
  · exact fun hk => (accepted_signal_budget P Q k hk).2
  · rintro ⟨t,rfl⟩
    induction t with
    | zero => simpa using (accepted_signal_budget P Q n h).1
    | succ t ih =>
      have he : degTotal P + 2*(t+1) = (degTotal P + 2*t+1)+1 := by omega
      rw [he,mqspCDA,ite_eq_left (by omega)]
      simpa using ih

/-- For a positive number of signal variables, a positive decision in Algorithm 1
certifies the least cost over actual constructing words, including a possible zero cost. -/
theorem accepted_minimum_signal_calls {m n : ℕ} (hm : 0 < m) (P Q : MLaurent m)
    (h : mqspCDA P Q n = true) :
    IsLeast {k : ℕ | Constructible k P Q} (degTotal P) :=
  ⟨PolynomialTime.mqspCDA_constructive P Q hm (accepted_signal_budget P Q n h).1,
    fun _ hk => degree_le_signal_budget P Q hk⟩

end Qatlib.Papers.QSPIto26.MainResults
