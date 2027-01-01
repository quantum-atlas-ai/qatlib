/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Sheet
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ordering comparison sheets and their position-space energies
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}
variable {A B : Sheet}

open Matrix
open StrongField (clip)
variable {f₁ g₁ f₂ g₂ : ℕ → ℝ}

/-- Spatially lower coefficients give a lower bound on every rotated input. -/
theorem Sheet.Below.le (hc : A.Below a) (hs : 0 < A.width) (h : Dual n f g) :
    A.form n f ≤ cost n A.width a g := by
  rw [A.mixed h,h.number_cost hs]
  apply add_le_add
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc.1 (by positivity : 0 ≤ 2*(i:ℝ)+1)) (sq_nonneg _)
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (hc.2 _) (sq_nonneg _)

/-- Spatially upper coefficients give the complementary bound. -/
theorem Sheet.Above.ge (hc : A.Above a) (hs : 0 < A.width) (h : Dual n f g) :
    cost n A.width a g ≤ A.form n f := by
  rw [A.mixed h,h.number_cost hs]
  apply add_le_add
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc.1 (by positivity : 0 ≤ 2*(i:ℝ)+1)) (sq_nonneg _)
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (hc.2 _) (sq_nonneg _)

/-- A common linear constraint in occupation coordinates. -/
def Constraint (H : (ℕ → ℝ) → ℝ) :=
  ∀ (x y : ℝ) (f g : ℕ → ℝ), H (x • f+y • g) = x*H f+y*H g

/-- The mode test can meet any one fixed linear constraint at the second level. -/
theorem Constraint.select {H : (ℕ → ℝ) → ℝ} (h : Constraint H)
    (q : Bool) (f g : ℕ → ℝ) : ∃ x y, Mode q x y ∧ (q = true → H (x • f+y • g) = 0) := by
  cases q with
  | false => exact ⟨1,0,first_mode false,by simp⟩
  | true =>
    obtain ⟨x,y,hm,hv⟩ := plane (H f) (H g)
    exact ⟨x,y,hm,fun _ => (h _ _ _ _).trans hv⟩

/-- A lower comparison on the kernel of one linear functional transfers to
the finite min-max test. At the first level no constraint is allowed. -/
theorem Sheet.Below.barrier (hc : A.Below a) (hs : 0 < A.width)
    {H : (ℕ → ℝ) → ℝ} (hl : Constraint H)
    (h : ∀ f, (q = true → H f = 0) → E*mass₁ n f ≤ A.form n f) :
    Barrier q n A.width a E := by
  intro f g
  obtain ⟨u,hu⟩ := dual_exists n f
  obtain ⟨v,hv⟩ := dual_exists n g
  obtain ⟨x,y,hm,hd⟩ := hl.select q u v
  have ht := hu.symm.combo hv.symm x y
  exact ⟨x,y,hm,by rw [ht.mass];exact (h _ hd).trans (hc.le hs ht)⟩

/-- Uniform upper bounds on a chosen occupation-space basis give a
position-space upper test with the same dimension. -/
theorem Sheet.Above.ceiling (hc : A.Above a) (hs : 0 < A.width) (f g : ℕ → ℝ)
    (h : ∀ x y, Mode q x y → mass₁ n (x • f+y • g) = 1 ∧ A.form n (x • f+y • g) ≤ E) :
    Ceiling q n A.width a E := by
  obtain ⟨u,hu⟩ := dual_exists n f
  obtain ⟨v,hv⟩ := dual_exists n g
  refine ⟨u,v,?_⟩
  intro x y hm
  have ht := hu.combo hv x y
  rw [ht.mass]
  exact ⟨(h _ _ hm).1,(hc.ge hs ht).trans (h _ _ hm).2⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
