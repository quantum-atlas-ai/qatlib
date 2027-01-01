/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle.Logic

@[expose] public section

/-!
# Exact finite output for an interior phase

The polynomial coefficients and a word of derivative signs specify one
real root. No separation assumptions on multiplicities are used.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle

open Polynomial Set
open Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle

private theorem bracket {a b x : ℝ} (h : Same a b)
    (hx : (a < x ∧ x < b) ∨ (b < x ∧ x < a)) : Same x a ∧ a ≠ 0 := by
  unfold Same at *
  grind

private theorem order_cell {a b : ℝ} {p : ℝ[X]} (ab : a < b)
    (h : Same (p.eval a) (p.eval b))
    (m : StrictMonoOn (fun x => p.eval x) (Icc a b) ∨
      StrictAntiOn (fun x => p.eval x) (Icc a b)) :
    (∀ x ∈ Ioo a b, Same (p.eval x) (p.eval a)) ∧ (p.eval a = 0 → p = 0) := by
  have e (x : ℝ) (hx : x ∈ Ioo a b) : Same (p.eval x) (p.eval a) ∧ p.eval a ≠ 0 := by
    apply bracket h
    rcases m with m|m
    · exact Or.inl ⟨m (left_mem_Icc.mpr ab.le) (Ioo_subset_Icc_self hx) hx.1,
        m (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr ab.le) hx.2⟩
    exact Or.inr ⟨m (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr ab.le) hx.2,
      m (left_mem_Icc.mpr ab.le) (Ioo_subset_Icc_self hx) hx.1⟩
  obtain ⟨x,hx⟩ := exists_between ab
  exact ⟨fun z hz => (e z hz).1, fun h₀ => ((e x hx).2 h₀).elim⟩

/-- Equal signs of all derivatives at the two endpoints force the
polynomial to keep the same sign throughout the interval. -/
theorem thom_interval {a b : ℝ} (ab : a < b) (d : ℕ) (p : ℝ[X]) (hd : p.natDegree ≤ d)
    (he : ∀ j ≤ d, Same (((derivative (R := ℝ))^[j] p).eval a)
      (((derivative (R := ℝ))^[j] p).eval b)) :
    (∀ x ∈ Ioo a b, Same (p.eval x) (p.eval a)) ∧ (p.eval a = 0 → p = 0) := by
  induction d generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_le_zero hd]
    simp only [eval_C]
    exact ⟨fun _ _ => Same.refl _, fun h => by rw [h, C_0]⟩
  | succ d ih =>
    have hq := (natDegree_derivative_le p).trans (show p.natDegree - 1 ≤ d by omega)
    have q := ih (derivative p) hq (fun j hj => he (j+1) (Nat.succ_le_succ hj))
    have e : Same (p.eval a) (p.eval b) := he 0 (Nat.zero_le _)
    by_cases hz : (derivative p).eval a = 0
    · have hl := derivative_eq_zero.mp (q.2 hz)
      rw [eq_C_of_natDegree_eq_zero hl]
      simp only [eval_C]
      exact ⟨fun _ _ => Same.refl _, fun h => by rw [h, C_0]⟩
    have hcont : Continuous (fun x => p.eval x) :=
      (show Differentiable ℝ (fun x => p.eval x) from fun x =>
        (p.hasDerivAt x).differentiableAt).continuous
    apply order_cell ab e
    rcases lt_or_gt_of_ne hz with hn|hp
    · refine Or.inr (strictAntiOn_of_deriv_neg (convex_Icc a b) hcont.continuousOn ?_)
      intro x hx
      rw [Polynomial.deriv]
      exact (q.1 _ (by rwa [interior_Icc] at hx)).1.mpr hn
    refine Or.inl (strictMonoOn_of_deriv_pos (convex_Icc a b) hcont.continuousOn ?_)
    intro x hx
    rw [Polynomial.deriv]
    exact (q.1 _ (by rwa [interior_Icc] at hx)).2.mpr hp

/-- A finite Thom code includes the sign of the polynomial itself. -/
def thom (d : ℕ) (p : ℝ[X]) (x : ℝ) (j : Fin (d+1)) : Ordering :=
  direction (((derivative (R := ℝ))^[j.val] p).eval x)

/-- Two roots carrying the same code coincide. Multiplicities are unrestricted. -/
theorem thom_unique {d : ℕ} {p : ℝ[X]} (hd : p.natDegree ≤ d) (hp : p ≠ 0)
    {x y : ℝ} (hx : p.eval x = 0) (hy : p.eval y = 0)
    (h : thom d p x = thom d p y) : x = y := by
  have e (j : ℕ) (hj : j ≤ d) :=
    direction_eq.mp (congrFun h ⟨j, Nat.lt_succ_of_le hj⟩)
  rcases lt_trichotomy x y with hlt|rfl|hlt
  · exact (hp ((thom_interval hlt d p hd e).2 hx)).elim
  · rfl
  exact (hp ((thom_interval hlt d p hd (fun j hj => (e j hj).symm)).2 hy)).elim

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle
