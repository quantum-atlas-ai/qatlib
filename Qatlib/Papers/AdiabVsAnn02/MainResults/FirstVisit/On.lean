/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Off
public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Leaves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Counting first visits until temperature one on the on branch

At the first root proposal we allow both the on and the off continuation.
Only the on term needs a product law. For the off term a counting-measure
estimate suffices. This accounts for all possible later returns to the root.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
open Annealing.Ties
variable {n : ℕ}

/-- Expected excess for an initially on root, with p describing
the independent probabilities of missing leaves. -/
def on (p : Fin n → ℝ) (l : List (Trial n)) :=
  avg (ones p) (fun z => excess l (true,z))

/-- Sum of the expectations of two payoffs. -/
theorem add_avg (p : Fin n → ℝ) (f g : Bits n → ℝ) :
    avg p (fun z => f z + g z) = avg p f + avg p g := by
  simp only [avg,mul_add,sum_add_distrib]

private theorem root_charge (l : List (Trial n)) (b : Bath) (z : Bits n) :
    excess (⟨none,b⟩::l) (true,z) ≤ charge z + (excess l (false,z) + excess l (true,z)) := by
  refine (excess_step _ _ _).trans (add_le_add (reward_le z) ?_)
  apply propose_le
  · exact le_add_of_nonneg_left (excess_nonneg _ _)
  · exact le_add_of_nonneg_right (excess_nonneg _ _)

variable {x : ℝ} {p : Fin n → ℝ}

private theorem cap_mean (hp : Balanced x p) (hx : 1/3 ≤ x) :
    avg (ones p) charge ≤ (119/128:ℝ)^n := by
  refine (average hp hx charge_nonneg).trans_eq ?_
  rw [charge_sum,← mul_pow]
  norm_num

private theorem off_mean (l : List (Trial n)) (hp : Balanced x p) (hx : 1/3 ≤ x)
    (hl : ∀ c ∈ l, c.bath.rate ≤ 63/64) :
    avg (ones p) (fun z => excess l (false,z)) ≤ l.length * (119/128:ℝ)^n := by
  refine (average hp hx (f := fun z => excess l (false,z))
    (fun z => excess_nonneg _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (off_sum l hl) (by positivity :
    0 ≤ (5/6:ℝ)^n)).trans_eq ?_
  rw [mul_left_comm,← mul_pow]
  norm_num

/-- Root proposals charge the cap and the off-branch contribution once. -/
theorem on_root (l : List (Trial n)) (b : Bath) (hp : Balanced x p) (hx : 1/3 ≤ x)
    (hl : ∀ c ∈ l, c.bath.rate ≤ 63/64) :
    on p (⟨none,b⟩::l) ≤
      (119/128:ℝ)^n + (l.length * (119/128:ℝ)^n + on p l) := by
  refine (avg_mono (hp.physical (by linarith))
    (fun z => root_charge l b z)).trans ?_
  rw [add_avg,add_avg]
  exact add_le_add (cap_mean hp hx) (add_le_add (off_mean l hp hx hl) le_rfl)

/-- Updating one leaf preserves the product law for the continuation. -/
theorem on_leaf (l : List (Trial n)) (b : Bath) (i : Fin n)
    (hp : Balanced x p) (hx : 1/3 ≤ x) :
    on p (⟨some i,b⟩::l) ≤ (119/128:ℝ)^n + on (update ⟨i,b⟩ p) l := by
  refine (avg_mono (hp.physical (by linarith))
    (fun z => excess_step (n := n) ⟨some i,b⟩ l (true,z))).trans ?_
  rw [add_avg,leaf_avg]
  exact add_le_add ((avg_mono (hp.physical (by linarith)) (fun z => reward_le z)).trans
    (cap_mean hp hx)) le_rfl

/-- On the intermediate temperature range a polynomial-length schedule
has exponentially small expected excess even starting with root one. -/
theorem on_bound (l : List (Trial n)) (hc : Cooling l)
    (hl : ∀ c ∈ l, 1/3 ≤ c.bath.rate)
    (hu : ∀ c ∈ l, c.bath.rate ≤ 63/64)
    (hx : 1/3 ≤ x) (hr : ∀ c ∈ l, c.bath.rate ≤ x) (hp : Balanced x p) :
    on p l ≤ (l.length+1:ℝ)^2 * (119/128:ℝ)^n := by
  induction l generalizing x p with
  | nil =>
    simp only [on,List.length_nil,Nat.cast_zero,zero_add,one_pow,one_mul,excess_nil]
    exact (avg_mono (hp.physical (by linarith)) (fun z => reward_le z)).trans
      (cap_mean hp hx)
  | cons c l ih =>
    have hh := hl _ (List.mem_cons_self ..)
    have hb := hr _ (List.mem_cons_self ..)
    have ht (d) (hd : d ∈ l) := hu d (List.mem_cons_of_mem _ hd)
    have hi {q : Fin n → ℝ} (hq : Balanced c.bath.rate q) := ih (List.pairwise_cons.mp hc).2
      (fun d hd => hl d (List.mem_cons_of_mem _ hd)) ht hh (List.pairwise_cons.mp hc).1 hq
    have h₀ : 0 ≤ (119/128:ℝ)^n := by positivity
    have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) l.length) h₀
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    rcases c with ⟨i,b⟩
    cases i with
    | none =>
      refine (on_root l b hp hx ht).trans ?_
      linarith [hi (lower hp hb)]
    | some i =>
      refine (on_leaf l b i hp hx).trans ?_
      linarith [hi (balanced_next hp hb i)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
