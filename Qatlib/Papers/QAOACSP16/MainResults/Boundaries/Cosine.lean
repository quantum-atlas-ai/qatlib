/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Boundaries.Phase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A pointwise lower bound for the unchanged phase

The register average of the squared phase angle is a sum of coefficient
squares, for each individual input. A product of independent cosines
would in general be invalid at this stage.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Boundary

open Readout PredicateFour.Typicality PredicateFour.CSPModel Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype P] {m k D : ℕ}
variable (A : Drive V P m) (γ : ℝ) (I : Finset (Fin m)) (ω : Fin m → P)

/-- Signed angle before taking the complex exponential. -/
def argument (x : V → Bool) :=
  ∑ j ∈ I, 2*γ*A.amplitude j (ω j) * charFun (A.support j) x

/-- The full restricted phase is the exponential of its signed angle. -/
theorem plane_exp (x : V → Bool) :
    plane A γ I ω x = Complex.exp (Complex.I * (argument A γ I ω x : ℂ)) := by
  simp only [argument, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum, plane, Drive.turn]

/-- The real component of the restricted phase is a cosine. -/
theorem plane_real (x : V → Bool) :
    (plane A γ I ω x).re = Real.cos (argument A γ I ω x) := by
  simp [plane_exp,Complex.exp_re]

variable [Fintype V] [DecidableEq V]

private theorem mixed (hi : Function.Injective A.support) (i j : Fin m) :
    uniformCube.expect (fun x =>
      (2*γ*A.amplitude i (ω i) * charFun (A.support i) x) *
      (2*γ*A.amplitude j (ω j) * charFun (A.support j) x)) =
    if i = j then (2*γ*A.amplitude i (ω i))^2 else 0 := by
  let a r := 2*γ*A.amplitude r (ω r)
  have h (x) :
      a i * charFun (A.support i) x * (a j * charFun (A.support j) x) =
        (a i * a j) * (charFun (A.support i) x * charFun (A.support j) x) := by ring
  unfold a at h
  rw [funext h,Avg.mul, Partition.normalized,
    show uniformExpect (fun x => charFun (A.support i) x * charFun (A.support j) x) =
      Walsh.coeff (charFun (A.support i)) (A.support j) from rfl,
    Walsh.orthogonal]
  simp only [hi.eq_iff]
  split
  next e => subst j; ring
  ring

/-- Orthogonality holds for the exact input coefficients, without
conditioning on a random law. -/
theorem argument_second (hi : Function.Injective A.support) :
    uniformCube.expect (fun x => argument A γ I ω x ^ 2) =
      ∑ j ∈ I, (2*γ*A.amplitude j (ω j))^2 := by
  simp only [argument,sq,Finset.sum_mul_sum,Avg.collect]
  apply Finset.sum_congr rfl
  intro i hi'
  simp only [mixed A γ ω hi, Finset.sum_ite_eq, ite_eq_left hi',sq]

/-- The average real phase is at least one half at a singleton scale. -/
theorem half (ha : A.bounded) (hi : Function.Injective A.support) (hγ : 0 ≤ γ)
    (hs : (I.card:ℝ) * γ^2 ≤ 1) :
    1/2 ≤ uniformCube.expect (fun x => (plane A γ I ω x).re) := by
  have e : uniformCube.expect (fun x => argument A γ I ω x ^ 2) ≤ 1 := by
    rw [argument_second A γ I ω hi]
    apply le_trans _ hs
    calc
      _ ≤ ∑ _ ∈ I, γ^2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*γ)]
        linarith [mul_le_mul_of_nonneg_left (ha j (ω j)) hγ]
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have h (x : V → Bool) :
      1 - (1/2:ℝ) * argument A γ I ω x ^ 2 ≤ (plane A γ I ω x).re := by
    rw [plane_real]
    linarith [Real.one_sub_sq_div_two_le_cos (x := argument A γ I ω x)]
  have m := Avg.mono uniformCube h
  rw [Avg.sub,Avg.constant,Avg.mul] at m
  linarith

end Qatlib.Papers.QAOACSP16.MainResults.Boundary
