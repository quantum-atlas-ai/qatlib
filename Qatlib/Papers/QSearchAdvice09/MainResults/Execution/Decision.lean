/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# What a search tree learns before any hit

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset
namespace Deterministic
variable {n : ℕ}

/-- A deterministic membership decision tree. Either subtree may ask
further questions. A report need not follow a positive query. -/
inductive Tree (n : ℕ) where
  | report (y : Fin n)
  | query (i : Fin n) (yes no : Tree n)

/-- A missing mark simulates all negative answers. -/
def run : Tree n → Option (Fin n) → Fin n × ℕ
  | .report y, _ => (y,0)
  | .query i yes no, x =>
    let r := if some i = x then run yes x else run no x
    (r.1,r.2+1)

/-- Correctness for every promised singleton, even at zero weight. -/
def Valid (t : Tree n) : Prop := ∀ x, (run t (some x)).1 = x

/-- Distinct indices encountered in the first k queries on the negative path. -/
def trail : Tree n → ℕ → Finset (Fin n)
  | .report _, _ => ∅
  | .query _ _ _, 0 => ∅
  | .query i _ no, k+1 => insert i (trail no k)

/-- Repeated probes cannot increase the number of distinct labels seen. -/
theorem trail_bound (t : Tree n) (k : ℕ) : (trail t k).card ≤ k := by
  induction k generalizing t with
  | zero => cases t <;> simp [trail]
  | succ k ih =>
    cases t with
    | report => simp [trail]
    | query i yes no =>
      rw [trail]
      exact (card_insert_le i _).trans (Nat.succ_le_succ (ih no))

/-- If a mark was not probed along the negative path then a run with
either oracle that stops by the cutoff gives exactly the same report. -/
theorem same_path (t : Tree n) (k : ℕ) {x : Fin n} (hx : x ∉ trail t k)
    (hs : (run t (some x)).2 ≤ k ∨ (run t none).2 ≤ k) :
    run t (some x) = run t none := by
  induction k generalizing t with
  | zero =>
    cases t with
    | report => rfl
    | query => simp [run] at hs
  | succ k ih =>
    cases t with
    | report => rfl
    | query i yes no =>
      simp only [trail,mem_insert,not_or] at hx
      simp [run,Ne.symm hx.1] at hs ⊢
      rw [ih no hx.2 hs]
      simp

/-- Before the last possible elimination step, every early report on
a correct tree must already have visited the marked position. -/
theorem must_probe {t : Tree n} (ht : Valid t) {k : ℕ} (h : k+1 < n)
    (x : Fin n) (hc : (run t (some x)).2 ≤ k) : x ∈ trail t k := by
  by_contra hx
  have he := same_path t k hx (Or.inl hc)
  rw [he] at hc
  have hs : insert x (trail t k) ≠ univ := by
    intro hb
    have ha := (card_insert_le x (trail t k)).trans (Nat.succ_le_succ (trail_bound t k))
    rw [hb,card_univ,Fintype.card_fin] at ha
    exact h.not_ge ha
  obtain ⟨y,hy⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hs)
  simp only [mem_insert,not_or] at hy
  have hxy := same_path t k hy.2 (Or.inr hc)
  exact hy.1 ((ht y).symm.trans ((congrArg Prod.fst (hxy.trans he.symm)).trans (ht x)))

end Deterministic

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
