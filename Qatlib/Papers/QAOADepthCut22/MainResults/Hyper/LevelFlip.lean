/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Paths
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pairing tuples of hyperedge paths by maximal level

In Eq. (8.7) of arXiv:2110.14206v3 several children may have the
same maximal mismatch level. The index selected here depends only on
the tuple of levels. Applying the Appendix A flip at that one child
therefore defines an involution, including in the presence of ties.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Definitions Message

variable {p k : ℕ}

/-- Negating a bit negates its spin. -/
theorem spin_not (b : Bool) : spin (!b) = -spin b := by
  cases b <;> simp [spin]

/-- Change one path inside a tuple. -/
def change (b : Paths p k) (i : Fin k) (a : Bits p) : Paths p k := Function.update b i a

/-- Changing the sign of a single factor changes the sign of the
whole product, even if there are zeros elsewhere. -/
theorem negated_product {A : Type} [CommRing A] (g : Bits p → A)
    (b : Paths p k) (i : Fin k) {a : Bits p} (ha : g a = -g (b i)) :
    ∏ j, g (change b i a j) = -∏ j, g (b j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => g (b j)) (Finset.mem_univ i)]
  simp only [change, Function.update_self, ha, neg_mul]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Largest level among the child paths. -/
def depth (b : Paths p k) := Finset.univ.sup fun i => T (b i)

/-- The maximal level bounds each individual child. -/
theorem le_depth (b : Paths p k) (i : Fin k) : T (b i) ≤ depth b :=
  Finset.le_sup (f := fun i => T (b i)) (Finset.mem_univ i)

/-- Beyond this level, the child spin products match in the two halves. -/
theorem product_matched (b : Paths p k) (r : Fin p) (h : depth b ≤ r.val) :
    product b (left r) = product b (right r) :=
  Finset.prod_congr rfl fun i _ => congrArg spin (matched (b i) ((le_depth b i).trans h))

variable [NeZero k]

/-- Choose a maximizing child for a given level vector. -/
def chooseIndex (levels : Fin k → ℕ) :=
  Classical.choose (Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty levels)

/-- Select one child of maximal level using only the levels. -/
def selected (b : Paths p k) : Fin k := chooseIndex fun i => T (b i)

/-- The selected child attains the maximal level. -/
theorem selected_level (b : Paths p k) : T (b (selected b)) = depth b :=
  (Classical.choose_spec (Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => T (b i)))).2.symm

/-- Prime the selected path, leaving every other path unchanged. -/
def toggle (b : Paths p k) : Paths p k :=
  change b (selected b) (prime (b (selected b)))

/-- The flip fixes every individual level. -/
theorem level_unchanged (b : Paths p k) (i : Fin k) : T (toggle b i) = T (b i) := by
  by_cases hi : i = selected b
  · simp [toggle,change,hi,prime_level]
  · simp [toggle,change,hi]

/-- Ties are resolved the same way after the flip. -/
theorem same_index (b : Paths p k) : selected (toggle b) = selected b := by
  simp only [selected,level_unchanged]

/-- The largest child level is preserved. -/
theorem same_depth (b : Paths p k) : depth (toggle b) = depth b := by
  simp only [depth,level_unchanged]

/-- The selected-child flip is an involution on all tuples. -/
theorem toggle_twice (b : Paths p k) : toggle (toggle b) = b := by
  rw [toggle,same_index]
  funext i
  by_cases hi : i = selected b
  · simp [hi,toggle,change,prime_twice]
  · simp [hi,toggle,change]

/-- The pairing has no fixed points at positive depth. -/
theorem toggle_ne {b : Paths p k} (h : 0 < depth b) : toggle b ≠ b := by
  intro he
  have hp := depth_bound (b (selected b))
  rw [selected_level] at hp
  let r : Fin p := ⟨0,by omega⟩
  have hb := congrFun (congrFun he (selected b)) (left r)
  simp only [toggle,change,Function.update_self,prime_left,selected_level,
    ite_eq_left (show r.val < depth b from h)] at hb
  exact Bool.not_ne_self _ hb

/-- On levels up to the maximum, the sign of the entire path product
changes on both sides of the central bit. -/
theorem product_toggle (b : Paths p k) (r : Fin p) (h : r.val < depth b) :
    product (toggle b) (left r) = -product b (left r) ∧
    product (toggle b) (right r) = -product b (right r) := by
  constructor
  · exact negated_product (fun a => spin (a (left r))) b (selected b)
      (by simp [prime_left,selected_level,h,spin_not])
  · exact negated_product (fun a => spin (a (right r))) b (selected b)
      (by simp [prime_right,selected_level,h,spin_not])

/-- The product of incoming path weights is antisymmetric under the
selected flip if the message itself is prime invariant. -/
theorem weight_toggle (β : Fin p → ℝ) {h : Bits p → ℂ} (hi : ∀ a, h (prime a) = h a)
    {b : Paths p k} (hb : 0 < depth b) :
    weight β h (toggle b) = -weight β h b := by
  have hn : ¬ InB0 (b (selected b)) := by
    rw [← symmetric_iff,selected_level]
    exact hb.ne'
  exact negated_product (fun a => f β a * h a) b (selected b)
    (by simp only [prime_weight β hn,hi,neg_mul])

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
