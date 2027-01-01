/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Ordered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Interpolation of powers from the positive potential energy
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {x p A B : Operator D} {q n m : ℕ}
variable {E : ℝ → Set D} {s u : ℝ} {g : Flow D}


namespace EvenPower
variable {d l : ℕ}


/-- Moving a position power across the inner product requires
only symmetry on the common polynomial domain. -/
theorem symmetric_power (hx : Skew (Complex.I • x)) (i : ℕ) (v w : D) :
    inner ℂ v ((x^i) w) = inner ℂ ((x^i) v) w := by
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',Module.End.mul_apply,symmetry hx,ih,← Module.End.mul_apply,
      ← pow_succ,← pow_succ']

/-- Norms of successive position powers are log-convex. -/
theorem log_convex (hx : Skew (Complex.I • x)) (v : D) (i : ℕ) :
    ‖(x^(i+1)) v‖^2 ≤ ‖(x^i) v‖ * ‖(x^(i+2)) v‖ := by
  have he := re_inner_le_norm (𝕜 := ℂ) ((x^i) v) ((x^(i+2)) v)
  have h : inner ℂ ((x^i) v) ((x^(i+2)) v) =
      inner ℂ ((x^(i+1)) v) ((x^(i+1)) v) := by
    rw [pow_succ' x (i+1),Module.End.mul_apply,symmetry hx,
      ← Module.End.mul_apply,← pow_succ']
  rw [h,inner_self_eq_norm_sq] at he
  exact he

/-- A nonnegative log-convex sequence has no strict excess
above the larger endpoint on a finite interval. -/
theorem endpoint_bound {f : ℕ → ℝ} (hn : ∀ j, 0 ≤ f j)
    (hl : ∀ j, (f (j+1))^2 ≤ f j * f (j+2))
    {K : ℝ} (h₀ : f 0 ≤ K) (hd : f d ≤ K) (hle : l ≤ d) : f l ≤ K := by
  have hg (j : ℕ) (hj : K < f j) : f j < f (j+1) := by
    induction j with
    | zero => exact False.elim (hj.not_ge h₀)
    | succ j ih =>
      have h₁ : f j < f (j+1) := by
        rcases le_or_gt (f j) K with h|h
        · exact h.trans_lt hj
        exact ih h
      by_contra! h₂
      have hp : 0 < f (j+1) := (hn j).trans_lt h₁
      exact (hl j).not_gt (by
        rw [sq]
        exact (mul_le_mul_of_nonneg_left h₂ (hn j)).trans_lt
          (mul_lt_mul_of_pos_right h₁ hp))
  by_contra! h
  have hh : K < f d := by
    clear hd
    induction hle with
    | refl => exact h
    | step _ ih => exact ih.trans (hg _ ih)
  exact hh.not_ge hd

/-- Intermediate powers of position inherit the interpolated
growth exponent from the two endpoints. -/
theorem interpolate (hx : Skew (Complex.I • x)) (v : D)
    {R : ℝ} (hs : 0 < s) (hv : ‖v‖ ≤ R) (hd : ‖(x^d) v‖ ≤ R*s^(2*d))
    (hle : l ≤ d) : ‖(x^l) v‖ ≤ R*s^(2*l) := by
  let f := fun j : ℕ => ‖(x^j) v‖ / s^(2*j)
  have hn (j) : 0 ≤ f j := by unfold f; positivity
  have hl (j) : (f (j+1))^2 ≤ f j * f (j+2) := by
    unfold f
    rw [div_pow,div_mul_div_comm,← pow_mul,← pow_add,
      show 2*(j+1)*2 = 2*j + 2*(j+2) by omega]
    exact div_le_div_of_nonneg_right (log_convex hx _ _) (by positivity)
  have h₀ : f 0 ≤ R := by simpa [f] using hv
  have h₁ : f d ≤ R := (div_le_iff₀ (by positivity)).mpr hd
  exact (div_le_iff₀ (by positivity)).mp (endpoint_bound hn hl h₀ h₁ hle)

end EvenPower

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
