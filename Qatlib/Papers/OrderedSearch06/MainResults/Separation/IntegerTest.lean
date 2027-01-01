/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Separation.Bound
public import Qatlib.Papers.OrderedSearch06.MainResults.Separation.Payload

@[expose] public section

/-!
# An integer-only check of the two dual residuals and the strict inequality
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Separation


open Finset

/-- The slope numerator accumulated over the first `m` nonconstant modes. -/
def weighted (n : ℕ) (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | j+1 => weighted n a j + ((n:ℤ) - 2*((j+1:ℕ):ℤ)) * a (j+1)

/-- Check the sum tolerance for the symmetric variable and, when
there is a fourth query, the difference tolerance for the skew variable. -/
def balanced (n k e : ℕ) (a b c : ℕ → ℤ) : ℕ → Bool
  | 0 => true
  | j+1 =>
    let i := j+1
    let l := n-i
    balanced n k e a b c j &&
      decide ((a i + b i + (a l + b l)).natAbs ≤ e) &&
      (decide (k = 3) || decide ((b i + c i - (b l + c l)).natAbs ≤ e))

/-- The computed integer slope includes every nonconstant mode once. -/
theorem weighted_eq (n : ℕ) [NeZero n] (a : ℕ → ℤ) :
    weighted n a (n-1) = biasSum n a := by
  have he (m : ℕ) : weighted n a m =
      ∑ j ∈ Ico 1 (m+1), ((n:ℤ) - 2*j) * a j := by
    induction m with
    | zero => simp [weighted]
    | succ m ih =>
      rw [weighted,ih,show Ico 1 (m.succ+1) = insert (m+1) (Ico 1 (m+1)) by
        ext i; simp only [mem_Ico,mem_insert]; omega, sum_insert (by simp),add_comm]
  have hn := NeZero.pos n
  rw [he,Nat.sub_add_cancel hn,biasSum]

variable {k n e m : ℕ} {a b c : ℕ → ℤ}

/-- Extract any one of the checked integer constraints. -/
theorem balance_at (h : balanced n k e a b c m) (i : ℕ) (hl : 1 ≤ i) (hu : i ≤ m) :
    (a i + b i + (a (n-i) + b (n-i))).natAbs ≤ e ∧
      (k = 3 ∨ (b i + c i - (b (n-i) + c (n-i))).natAbs ≤ e) := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [balanced,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases eq_or_lt_of_le hu with rfl|he
    · exact ⟨h.1.2,h.2⟩
    · exact ih h.1.1 (by omega)

/-- Cast the integer residual certificate to real-valued moment bounds. -/
theorem balanced_ok (h : balanced n k e a b c (n-1)) :
    Residual n k (fun i => a i) (fun i => b i) (fun i => c i) e := by
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  obtain ⟨hx,hy⟩ := balance_at h i hl (by omega)
  dsimp only
  have lift {z : ℤ} (hz : z.natAbs ≤ e) : |z| ≤ (e:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hz
  constructor
  · exact_mod_cast lift hx
  · rcases hy with he|he
    · exact Or.inl he
    · right
      exact_mod_cast lift he

end Qatlib.Papers.OrderedSearch06.MainResults.Separation
