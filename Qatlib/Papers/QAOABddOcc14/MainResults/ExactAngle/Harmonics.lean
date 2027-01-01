/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Approximation
public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Encoding
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Integral conversion from power coefficients to cosine coefficients

For a fixed input degree, a constant integer matrix converts the
coefficient vector to a cosine series. Multiplication by a positive power
of two clears all halves in the product identities.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite

open Polynomial Real

/-- Negating a frequency does not affect its cosine. -/
theorem cosine_abs (j : ℤ) (θ : ℝ) :
    cos (j.natAbs * θ) = cos (j * θ) := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rcases le_total 0 (j : ℝ) with hp|hn
  · rw [abs_of_nonneg hp]
  rw [abs_of_nonpos hn, neg_mul, cos_neg]

private theorem harmonic (N n : ℕ) (j : ℤ) (hj : n + j.natAbs ≤ N) :
    ∃ a : Fin (N+1) → ℤ, ∀ θ : ℝ,
      cosineSum θ Fin.val a = (2 * cos θ)^n * cos (j * θ) := by
  induction n generalizing j with
  | zero =>
    let p : Fin (N+1) := ⟨j.natAbs,by omega⟩
    refine ⟨fun i => if i = p then 1 else 0, fun θ => ?_⟩
    simpa [cosineSum,ite_mul,p] using cosine_abs j θ
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih (j+1) (by omega)
    obtain ⟨b,hb⟩ := ih (j-1) (by omega)
    refine ⟨fun i => a i + b i, fun θ => ?_⟩
    have e : cosineSum θ Fin.val (fun i => a i + b i) =
        cosineSum θ Fin.val a + cosineSum θ Fin.val b := by
      simp only [cosineSum, Int.cast_add, add_mul, Finset.sum_add_distrib]
    rw [e,ha,hb,pow_succ]
    push_cast
    rw [add_mul (j : ℝ), sub_mul (j : ℝ), one_mul, cos_add, cos_sub]
    ring

/-- A fixed matrix of integer coefficients. -/
abbrev Coefficients (d : ℕ) := Fin (d+1) → Fin (d+1) → ℤ

/-- Ordinary integer matrix multiplication on the padded coefficients. -/
def transform {d : ℕ} (C : Coefficients d) (q : ℤ[X]) (j : Fin (d+1)) : ℤ :=
  ∑ i, C i j * q.coeff i.val

private theorem series {d : ℕ} (q : ℤ[X]) (hd : q.natDegree ≤ d) (x : ℝ) :
    (toReal q).eval x = ∑ i : Fin (d+1), (q.coeff i.val : ℝ) * x ^ i.val := by
  rw [← Finset.sum_range (fun i => (q.coeff i : ℝ) * x^i)]
  have h := congrArg (fun p => (toReal p).eval x)
    (q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd))
  simpa only [toReal,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_pow,Polynomial.map_X,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
    algebraMap_int_eq,Int.coe_castRingHom] using h

/-- Each degree has a fixed integer transform for every input polynomial
up to that degree, including smaller specialized degrees. -/
theorem conversion (d : ℕ) :
    ∃ C : Coefficients d, ∀ q : ℤ[X], q.natDegree ≤ d → ∀ θ : ℝ,
      cosineSum θ Fin.val (transform C q) = (2 : ℝ)^d * (toReal q).eval (cos θ) := by
  choose a ha using fun i : Fin (d+1) => harmonic d i.val 0 (by omega)
  refine ⟨fun i j => (2 : ℤ)^(d-i.val) * a i j, fun q hq θ => ?_⟩
  rw [series q hq, Finset.mul_sum]
  unfold cosineSum transform
  simp only [Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (2 : ℝ)^(d-i.val) * q.coeff i.val * cosineSum θ Fin.val (a i) := by
      rw [cosineSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    _ = _ := by
      rw [ha, mul_pow]
      simp only [Int.cast_zero,zero_mul,cos_zero,mul_one]
      conv_rhs => lhs; rw [← Nat.sub_add_cancel (show i.val ≤ d by omega), pow_add]
      ring

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Hermite
