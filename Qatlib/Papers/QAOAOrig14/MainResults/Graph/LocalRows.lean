/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Average

@[expose] public section

/-!
# Support of a local operator on the initial product register

A matrix supported on S has rows whose sums depend only on the
bits in S. This turns a support statement on the full Hilbert space
into a pointwise independence argument for the measured observables.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V : Type} [DecidableEq V] {p : ℕ} {u v : V}

namespace Graph



variable [Fintype V] {s t : Finset V} {A B : Matrix (V → Bool) (V → Bool) ℂ}

/-- Row sum, i.e. action on the unnormalized all-plus vector. -/
def row (A : Matrix (V → Bool) (V → Bool) ℂ) (x : V → Bool) := ∑ y, A x y

private theorem row_toggle (ha : ActsOn s A) (hv : v ∉ s) (x : V → Bool) :
    row A (toggle v x) = row A x := by
  let e : (V → Bool) ≃ (V → Bool) := ⟨toggle v,toggle v,toggle_twice v,toggle_twice v⟩
  rw [row,← e.sum_comp (A (toggle v x)),row]
  exact Finset.sum_congr rfl fun y _ => ha.toggle_invariant hv x y

private theorem change_bits (ha : ActsOn s A) (t : Finset V) (ht : Disjoint t s)
    (x y : V → Bool) (h : ∀ i ∉ t, x i = y i) : row A x = row A y := by
  induction t using Finset.induction_on generalizing x with
  | empty =>
    have he : x = y := funext fun i => h i (by simp)
    rw [he]
  | @insert i t hi ih =>
    obtain ⟨ho,hs⟩ := Finset.disjoint_insert_left.mp ht
    by_cases he : x i = y i
    · apply ih hs x
      intro j hj
      by_cases hj' : j = i
      · exact hj' ▸ he
      · exact h j (by simp [hj,hj'])
    · rw [← row_toggle ha ho x]
      apply ih hs
      intro j hj
      by_cases hj' : j = i
      · subst j
        simp only [toggle,Function.update_self]
        cases hx : x i <;> cases hy : y i <;> simp_all
      · rw [toggle,Function.update_of_ne hj']
        exact h j (by simp [hj,hj'])

/-- The row sum is a function of the supported wires alone. -/
theorem row_depends (ha : ActsOn s A) {x y : V → Bool} (h : ∀ i ∈ s, x i = y i) :
    row A x = row A y := by
  apply change_bits ha sᶜ disjoint_compl_left x y
  simpa using h

/-- Disjoint operators act by multiplying their row sums on the
uniform product input. -/
theorem row_product (ha : ActsOn s A) (hb : ActsOn t B) (hd : Disjoint s t)
    (x : V → Bool) : row (A * B) x = row A x * row B x := by
  unfold row
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm,Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum]
  by_cases he : A x y = 0
  · rw [he,zero_mul,zero_mul]
  · refine congrArg (A x y * ·) (row_depends hb ?_)
    intro i hi
    exact Eq.symm (by_contra fun hn =>
      he (ha.off_diagonal (fun h => Finset.disjoint_left.mp hd h hi) hn))

end Graph

end Qatlib.Papers.QAOAOrig14.MainResults
