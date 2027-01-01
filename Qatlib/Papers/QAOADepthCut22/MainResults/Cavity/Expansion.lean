/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Partition
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Binomial decomposition by the number of high-level vertices

Pascal's identity applies before taking absolute values. In particular
no positivity of the spin weights is needed to count the assignments.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


variable {A : Type}

/-- Label k of m sites for the first block and keep the complement in the second. -/
def splitSum (m : ℕ) (g : ℕ → ℕ → ℂ) :=
  ∑ k ∈ Finset.range (m+1), (m.choose k : ℂ) * g k (m-k)

theorem pascal (m : ℕ) (g : ℕ → ℕ → ℂ) :
    splitSum (m+1) g = splitSum m (fun k l => g (k+1) l) +
      splitSum m (fun k l => g k (l+1)) := by
  let h (k : ℕ) := (m.choose k : ℂ) * g k (m-k+1)
  have he : splitSum m (fun k l => g k (l+1)) =
      ∑ k ∈ Finset.range m, h (k+1) + h 0 := by
    unfold splitSum
    change ∑ k ∈ Finset.range (m+1), h k = _
    rw [Finset.sum_range_succ']
  have hh : ∑ k ∈ Finset.range (m+1), (m.choose (k+1) : ℂ) * g (k+1) (m-k) =
      ∑ k ∈ Finset.range m, h (k+1) := by
    rw [Finset.sum_range_succ,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _),
      Nat.cast_zero,zero_mul,add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have ht := Finset.mem_range.mp hk
    simp only [h,show m-(k+1)+1 = m-k by omega]
  rw [he,← hh,splitSum,Finset.sum_range_succ']
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,Nat.succ_sub_succ_eq_sub,
    Finset.sum_add_distrib,splitSum,h,Nat.choose_zero_right,Nat.cast_one,Nat.sub_zero,
    one_mul,add_assoc]

/-- Splitting by which alphabet a vertex uses respects both cross
interactions and the number of vertex labels. -/
theorem expansion [DecidableEq A] (K : A → A → ℂ) (hs : ∀ x y, K x y = K y x)
    (H S : Finset A) (hd : Disjoint H S) (m : ℕ)
    (w u v : A → ℂ) (hu : ∀ x ∈ H, w x = u x) (hv : ∀ x ∈ S, w x = v x) :
    partition K (H ∪ S) m w = splitSum m (fun k l => blocks K H S k l u v) := by
  induction m generalizing w u v with
  | zero => simp [partition,splitSum,blocks]
  | succ m ih =>
    have he (x : A) : partition K (H ∪ S) m (attach K x w) =
        splitSum m (fun k l => blocks K H S k l (attach K x u) (attach K x v)) :=
      ih _ _ _ (fun a ha => by rw [attach,attach,hu _ ha])
        (fun a ha => by rw [attach,attach,hv _ ha])
    rw [partition,Finset.sum_union hd,pascal]
    simp only [he,splitSum,blocks,from_second K H S _ _ hs,Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x hx => ?_
      rw [hu _ hx,mul_left_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x hx => ?_
      rw [hv _ hx,mul_left_comm]

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
