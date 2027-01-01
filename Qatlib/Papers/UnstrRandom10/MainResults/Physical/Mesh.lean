/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Offset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A first crossing on an explicitly sized mesh

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}
namespace Crossing

variable {x y z : Bits n} {g d r : ℝ}


/-- Number of equal subintervals used to locate a crossing at scale g. -/
def cuts (n : ℕ) (g : ℝ) : ℕ := ⌈8*n/g⌉₊

/-- The mesh is fine enough for the energy difference. -/
theorem cuts_lower (n : ℕ) (g : ℝ) : 8*n/g ≤ (cuts n g:ℝ) := Nat.le_ceil _

/-- A single additional interval absorbs rounding. -/
theorem cuts_upper (hn : 0 < n) (hg : 0 < g) (h1 : g ≤ 1) :
    (cuts n g:ℝ) ≤ 9*n/g := by
  have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ (8:ℝ)*n/g)
  have h : 1 ≤ (n:ℝ)/g := (one_le_div hg).mpr
    (h1.trans (show (1:ℝ) ≤ n by exact_mod_cast hn))
  unfold cuts
  simp only [div_eq_mul_inv] at hh h ⊢
  linarith

/-- A strictly positive grid size. -/
theorem cuts_pos (hn : 0 < n) (hg : 0 < g) : 0 < (cuts n g : ℝ) :=
  lt_of_lt_of_le (by positivity) (cuts_lower n g)

/-- No monotonicity assumption is needed to locate a useful mesh point. -/
theorem first_crossing (D : ℕ → ℝ) (J : ℕ) (hg : 0 < g)
    (h0 : D 0 = 0) (hJ : g/2 ≤ D J) (hs : ∀ i, D (i+1) - D i ≤ g/4) :
    ∃ j ∈ Finset.Icc 1 J, g/2 ≤ D j ∧ D j ≤ 3*g/4 := by
  induction J with
  | zero => linarith
  | succ j ih =>
    by_cases h : g/2 ≤ D j
    · obtain ⟨r,hr,e⟩ := ih h
      exact ⟨r,Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,
        Nat.le.step (Finset.mem_Icc.mp hr).2⟩,e⟩
    exact ⟨j+1,Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,hJ,by linarith [hs j]⟩

/-- Each word has a crossing at some point of the same mesh. -/
theorem crossing (hn : 0 < n) (hg : 0 < g) (h1 : g ≤ 1)
    (π : Equiv.Perm (Bits n)) (x : Bits n) :
    ∃ j ∈ Finset.Icc 1 (cuts n g), let t := (j:ℝ)/cuts n g
      t ∈ Icc (0:ℝ) 1 ∧ g/2 ≤ offset π x t ∧ offset π x t ≤ 3*g/4 := by
  let J := cuts n g
  have hp : 0 < (J:ℝ) := cuts_pos hn hg
  let D (i : ℕ) := offset π x ((i:ℝ)/J)
  have hz : D 0 = 0 := by simp [D,offset_start]
  have hJ : g/2 ≤ D J := by
    unfold D
    rw [div_self hp.ne']
    linarith [offset_end π x]
  have hs (i : ℕ) : D (i+1) - D i ≤ g/4 := by
    refine (offset_variation hn π x _ _).trans ?_
    rw [Nat.cast_add_one,← sub_div,add_sub_cancel_left,abs_of_pos (one_div_pos.mpr hp),
      ← mul_div_assoc,mul_one]
    apply (div_le_iff₀ hp).mpr
    have hh : 8*n ≤ (J:ℝ)*g := (div_le_iff₀ hg).mp (cuts_lower n g)
    linarith
  obtain ⟨j,hj,he⟩ := first_crossing D J hg hz hJ hs
  have hu : (j:ℝ) ≤ J := Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2
  exact ⟨j,hj,⟨div_nonneg (Nat.cast_nonneg _) hp.le,(div_le_one hp).mpr hu⟩,he⟩

end Crossing

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
