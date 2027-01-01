/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Crossing

@[expose] public section

/-!
# The independent endpoint follows from the signed-law symmetry

Every prefix-rephased second list is still independent of the first
and has its original law. A finite union bound over these n+1 rephasings
therefore turns a two-instance gap into low endpoint overlap.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open scoped BigOperators Classical

/-- Two independent signed inputs, possibly of different sizes. -/
abbrev Copies (V : Type) (k r s : ℕ) := (Fin r → Signed V k) × (Fin s → Signed V k)

variable {V : Type} {k r s : ℕ}

/-- A change of variable signs on the second list only is a
measure-preserving permutation of this finite product. -/
def permute (χ : V → Bool) : Equiv.Perm (Copies V k r s) where
  toFun z := (z.1,twist χ ∘ z.2)
  invFun z := (z.1,twist χ ∘ z.2)
  left_inv z := by
    apply Prod.ext
    · rfl
    · funext i
      exact untwist χ _
  right_inv z := by
    apply Prod.ext
    · rfl
    · funext i
      exact untwist χ _

/-- The slice with zero common clauses is the independent product law. -/
theorem independent_slice [Fintype V] [Nonempty V] (k r s : ℕ) (B : Test V) :
    slice k B 0 r s = chance (fun z : Copies V k r s => B (evaluate z.1) (evaluate z.2)) := by
  have h (z : Fin 0 → Signed V k) : evaluate z = 0 := by
    funext x
    simp [evaluate,energy]
  unfold slice chance
  rw [average_product (fun z : Copies V k r s => flag (B (evaluate z.1) (evaluate z.2)))]
  simp only [h,zero_add,Fintype.expect_const]

variable {n : ℕ} {a b θ : ℝ}

/-- A high-overlap pair at independent inputs would violate the gap
for at least one of the rephased pairs. -/
theorem force_endpoint (ha : 0 < a) (hn : 0 < n) (hs : 2 ≤ (b-a)*n)
    (z : Copies (Fin n) k r s)
    (h : ∀ j ≤ n, avoids a b θ (evaluate z.1)
      (evaluate (twist (initial j) ∘ z.2))) :
    separated a θ (evaluate z.1) (evaluate z.2) := by
  intro x hx y hy
  apply crossing ha hn hs x y
  intro j hj
  apply h j hj x hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rw [invariant]
  exact (Finset.mem_filter.mp hy).2

/-- Bound the endpoint exceptional probability at each independent
count by n+1 times the gap failure probability at the same count. -/
theorem independent_bound (ha : 0 < a) (hn : 0 < n) (hs : 2 ≤ (b-a)*n)
    (k r s : ℕ) (θ : ℝ) :
    slice k (V := Fin n) (fun f g => ¬separated a θ f g) 0 r s ≤
      ((n:ℝ)+1) * slice k (V := Fin n) (fun f g => ¬avoids a b θ f g) 0 r s := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [independent_slice,independent_slice]
  let X := Copies (Fin n) k r s
  let P (z : X) := ¬separated a θ (evaluate z.1) (evaluate z.2)
  let Q (z : X) := ¬avoids a b θ (evaluate z.1) (evaluate z.2)
  let e (j : ℕ) : Equiv.Perm X := permute (initial j)
  have h (z : X) : flag (P z) ≤ ∑ j ∈ Finset.range (n+1), flag (Q (e j z)) := by
    by_cases hp : P z
    · have h' : ¬ ∀ j ≤ n, ¬ Q (e j z) :=
        fun hh => hp (force_endpoint ha hn hs z fun j hj => not_not.mp (hh j hj))
      push Not at h'
      obtain ⟨j,hj,hq⟩ := h'
      rw [flag_one hp,← flag_one hq]
      exact Finset.single_le_sum (f := fun i => flag (Q (e i z))) (fun _ _ => flag_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    · rw [flag_zero hp]
      exact Finset.sum_nonneg fun _ _ => flag_nonneg _
  have he (j) : (𝔼 z : X, flag (Q (e j z))) = chance Q :=
    Fintype.expect_equiv (e j) _ _ (fun _ => rfl)
  have h' := Finset.expect_le_expect (s := Finset.univ) fun z _ => h z
  rw [Finset.expect_sum_comm] at h'
  simp only [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h'
  exact h'

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
