/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Imaginary
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Factorial divisibility of every nonzero-frequency sample

The integer approximation has a specified nonzero residue from the
constant term. Nonzero frequencies contribute multiples of p factorial.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite

open Polynomial Complex
open scoped Nat

/-- Simultaneous roots for the positive frequencies from 1 through N. -/
def kernel (M N : ℕ) : ℤ[X] :=
  ∏ j ∈ Finset.range N, (C (M : ℤ) * X ^ 2 + C ((j+1 : ℤ)^2))

/-- The value at zero is a strictly positive integer. -/
theorem kernel_zero (M N : ℕ) : 0 < (kernel M N).eval 0 := by
  rw [kernel, eval_prod]
  apply Finset.prod_pos
  intro i _
  simp only [eval_add, eval_mul, eval_C, eval_pow]
  simp

/-- Each nonzero imaginary argument annihilates the kernel. -/
theorem kernel_zero_at {M N : ℕ} {θ : ℝ} (hm : (M : ℝ) * θ ^ 2 = 1)
    {j : ℕ} (hj : 0 < j) (hu : j ≤ N) :
    X - C (ray θ j) ∣ (kernel M N).map (algebraMap ℤ ℂ) := by
  apply dvd_iff_isRoot.mpr
  rw [IsRoot, kernel, Polynomial.map_prod, eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr (show j - 1 < N by omega))
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [show ((↑(j-1 : ℕ) : ℤ) + 1) = j by omega]
  simp [quadratic hm]

/-- A linear degree cap for the Hermite polynomial and all its derivatives. -/
def size (f : ℤ[X]) (p : ℕ) := p * (1 + f.natDegree)

/-- The leading monomial and the p copies of the kernel fit the linear degree cap. -/
theorem aux_degree (f : ℤ[X]) (p : ℕ) : (aux f p).natDegree ≤ size f p := by
  unfold aux size
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow, natDegree_pow, mul_add, mul_one]
  omega

/-- Adding the derivatives does not increase the degree cap. -/
theorem total_degree (f : ℤ[X]) (p : ℕ) : (total f p).natDegree ≤ size f p := by
  rw [total, sumIDeriv_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (natDegree_iterate_derivative _ k).trans ((Nat.sub_le _ _).trans (aux_degree f p))

/-- The zero-frequency residue modulo p factorial. -/
theorem at_zero (f : ℤ[X]) {p : ℕ} (hp : 0 < p) :
    ∃ z : ℤ, (total f p).eval 0 = ((p-1)! : ℤ) * (f.eval 0)^p + (p ! : ℤ) * z := by
  obtain ⟨g,_,h⟩ := eval_sumIDeriv_of_pos (aux f p) hp
  specialize h 0 (p' := f^p) (by simp [aux])
  exact ⟨g.eval 0, by simpa [total,nsmul_eq_mul] using h⟩

/-- At a nonzero root, the derivative sum is p factorial times an
integer polynomial of no larger degree. -/
theorem at_other (f : ℤ[X]) (p : ℕ) {r : ℂ}
    (hr : X - C r ∣ f.map (algebraMap ℤ ℂ)) :
    ∃ g : ℤ[X], g.natDegree ≤ size f p ∧ aeval r (total f p) = p ! • aeval r g := by
  obtain ⟨g,hg,h⟩ := aeval_sumIDeriv ℂ (aux f p) p
  refine ⟨g,hg.trans ((Nat.sub_le _ _).trans (aux_degree f p)), h r ?_⟩
  rw [aux, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hr _) _

/-- The same residue calculation after clearing the common denominator. -/
theorem residue {M N : ℕ} {θ : ℝ} (hm : (M : ℝ) * θ ^ 2 = 1)
    {p : ℕ} (hp : 0 < p) {j : ℕ} (hj : j ≤ N) :
    let f := kernel M N
    let d := size f p
    ∃ z : ℤ, clear M d j (total f p) =
      (if j = 0 then ((p-1)! : ℤ) * (M : ℤ)^d * (f.eval 0)^p else 0) + (p ! : ℤ) * z := by
  let f := kernel M N
  let d := size f p
  by_cases u : j = 0
  · subst j
    obtain ⟨z,hz⟩ := at_zero f hp
    refine ⟨(M : ℤ)^d * z, ?_⟩
    apply Int.cast_injective (α := ℝ)
    rw [clear_eq hm 0 (total_degree f p)]
    have h₀ : aeval (ray θ 0) (total f p) = (↑((total f p).eval 0) : ℂ) := by
      rw [show ray θ 0 = 0 by simp [ray], aeval_def, eval₂_eq_eval_map, eval_zero_map]
      rfl
    rw [h₀, intCast_re, hz, ite_eq_left rfl]
    push_cast
    ring
  obtain ⟨g,hg,he⟩ := at_other f p (kernel_zero_at hm (Nat.pos_of_ne_zero u) hj)
  refine ⟨clear M d j g,?_⟩
  apply Int.cast_injective (α := ℝ)
  rw [clear_eq hm j (total_degree f p), he, ite_eq_right u, zero_add, Int.cast_mul, clear_eq hm j hg]
  simp [nsmul_eq_mul, mul_re]
  ring

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite
