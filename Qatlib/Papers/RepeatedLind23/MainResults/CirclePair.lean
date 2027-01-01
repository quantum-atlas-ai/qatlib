/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Math.Analysis.LaurentPolys.CircleComplement
public import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section

/-!
# Endpoint orthogonality for the direct signal polynomial

A pair of polynomials of constant squared length on the unit circle has
orthogonal bottom and top coefficient vectors at every positive degree
bound. This permits a degree reduction without postselection.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Direct

open Polynomial
open scoped ComplexConjugate

/-- The two amplitudes form a unit vector in the complex plane of a signal bit. -/
def UnitPair (a b : ℂ) : Prop := conj a * a + conj b * b = 1

/-- A normalized pair with a common degree bound. -/
def Pair (n : ℕ) (p q : ℂ[X]) : Prop :=
  p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ ∀ z : ℂ, ‖z‖ = 1 → UnitPair (p.eval z) (q.eval z)

/-- A bounded polynomial can be completed to a signal pair without increasing the degree. -/
theorem complete {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (hn : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ 1) : ∃ q, Pair n p q := by
  obtain ⟨q,hq,h⟩ :=
    Qatlib.Concepts.LaurentPolys.CircleComplement.circle_complement_zero_margin_exists p n hp hn
  refine ⟨q,hp,hq,?_⟩
  intro z hz
  unfold UnitPair
  rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← Complex.ofReal_add, h z hz]
  simp

private theorem infinite_circle : {z : ℂ | ‖z‖ = 1}.Infinite := by
  let f := fun x : ℝ => ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)
  have h (x : ℝ) : (x : ℂ) + Complex.I ≠ 0 := by
    intro e
    have he := congrArg Complex.im e
    simp at he
  have hi : Function.Injective f := by
    intro x y he
    have he' := (div_eq_div_iff (h x) (h y)).mp he
    have hn : (2 * Complex.I) * ((x : ℂ) - y) = 0 := by linear_combination he'
    exact Complex.ofReal_injective
      (sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left (by simp)))
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨x,rfl⟩
  have hc : (x : ℂ) - Complex.I = conj ((x : ℂ) + Complex.I) := by simp [sub_eq_add_neg]
  change ‖f x‖ = 1
  unfold f
  rw [norm_div, hc, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (h x))]

private def reversed (p : ℂ[X]) (n : ℕ) := reflect n (p.map (starRingEnd ℂ))

private theorem reversed_eval {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (reversed p n).eval z * (conj z) ^ n = conj (p.eval z) := by
  have hn : conj z ≠ 0 := norm_ne_zero_iff.mp (by rw [Complex.norm_conj,hz]; norm_num)
  let _ := invertibleOfNonzero hn
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) (conj z) n (p.map (starRingEnd ℂ))
    (natDegree_map_le.trans hp)
  rw [invOf_eq_inv, ← Complex.inv_eq_conj hz,inv_inv,Complex.inv_eq_conj hz,
    eval₂_id,eval₂_id,eval_map_apply] at h
  exact h

private theorem reversed_zero (p : ℂ[X]) (n : ℕ) :
    (reversed p n).eval 0 = conj (p.coeff n) := by
  rw [← coeff_zero_eq_eval_zero,reversed,coeff_reflect,revAt_le (Nat.zero_le n),
    Nat.sub_zero,coeff_map]

/-- The highest coefficient vector is orthogonal to the constant coefficient vector. -/
theorem endpoints {n : ℕ} {p q : ℂ[X]} (h : Pair (n+1) p q) :
    conj (p.coeff 0) * p.coeff (n+1) + conj (q.coeff 0) * q.coeff (n+1) = 0 := by
  have he : reversed p (n+1) * p + reversed q (n+1) * q = X ^ (n+1) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply infinite_circle.mono
    intro z hz
    change ‖z‖ = 1 at hz
    change eval z _ = eval z _
    have hn : conj z ≠ 0 := norm_ne_zero_iff.mp (by rw [Complex.norm_conj,hz]; norm_num)
    apply mul_right_cancel₀ (pow_ne_zero (n+1) hn)
    rw [eval_add,eval_mul,eval_mul,eval_pow,eval_X,add_mul,mul_right_comm _ (p.eval z),
      mul_right_comm _ (q.eval z),reversed_eval h.1 hz,reversed_eval h.2.1 hz,
      ← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    simpa [UnitPair] using h.2.2 z hz
  have hz := congrArg (eval (0 : ℂ)) he
  rw [eval_add,eval_mul,eval_mul,reversed_zero,reversed_zero,eval_pow,eval_X,
    zero_pow (by omega : n+1 ≠ 0), ← coeff_zero_eq_eval_zero,
    ← coeff_zero_eq_eval_zero] at hz
  have he' := congrArg (starRingEnd ℂ) hz
  simpa only [map_add,map_mul,Complex.conj_conj,map_zero,mul_comm] using he'

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
