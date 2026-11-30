/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CarlemanSim26.MainResults.Core.CarlemanObjects
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Rotating frames for oscillatory quadratic systems

The change of variables in [CarlemanSim26], Theorem 5.13
([arXiv v2](https://arxiv.org/abs/2509.07155v2)),
converts an oscillatory quadratic term into a time-independent one at the cost of
an imaginary shift of the linear matrix. Undoing this rotation preserves the
Euclidean error at every tensor level. The bound for the autonomous truncation
is a separate input to the error transport.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Papers.CarlemanSim26.MainResults

/-- The rotating frame of Theorem 5.13 preserves the initial data and takes
the oscillatory quadratic ODE to the autonomous ODE with linear part `F₁ + iωI`. -/
public theorem oscillatory_to_autonomous {n : ℕ} (ω : ℝ) (F₁ : CMat n n) (F₂ : F2Mat n)
    (x : ℝ → CVec n)
    (hx : ∀ t, HasDerivAt x
      (F₁.mulVec (x t) + Complex.exp ((ω * t : ℝ) * Complex.I) • F₂.mulVec (tensorPow2 (x t))) t) :
    let z : ℝ → CVec n := fun t => Complex.exp ((ω * t : ℝ) * Complex.I) • x t
    z 0 = x 0 ∧ IsQuadraticSolution 0 (F₁ + ((ω : ℂ) * Complex.I) • 1) F₂ z := by
  let p (t : ℝ) := Complex.exp ((ω * t : ℝ) * Complex.I)
  let c : ℂ := (ω : ℂ) * Complex.I
  change p 0 • x 0 = x 0 ∧ IsQuadraticSolution 0 (F₁ + c • 1) F₂ (fun t => p t • x t)
  refine ⟨by simp [p], ?_⟩
  intro t
  have hreal : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    simpa only [one_smul, RCLike.real_smul_eq_coe_mul, mul_one] using!
      (hasDerivAt_id' (x := t)).smul_const (1 : ℂ)
  have hp : HasDerivAt p (p t * c) t := by
    simpa [p, c, mul_assoc, mul_left_comm, mul_comm] using (hreal.const_mul c).cexp
  have h := hp.smul (hx t)
  have htensor : tensorPow2 (p t • x t) = (p t * p t) • tensorPow2 (x t) := by
    ext i
    simp [tensorPow2, Pi.smul_apply, smul_eq_mul]
    ring
  convert h using 1
  simp only [quadraticField, zero_add, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    htensor, Matrix.mulVec_smul, smul_add, smul_smul]
  change _ = p t • F₁.mulVec (x t) + (p t * p t) • F₂.mulVec (tensorPow2 (x t)) + (p t * c) • x t
  exact add_right_comm _ _ _

/-- Undoing the phase on level `j` is an isometry in the Euclidean tensor norm.
Thus an autonomous approximation error bound transfers with the same constant. -/
public theorem euclidean_tensor_error_eq_rotated {n : ℕ} (x : CVec n) (j : ℕ)
    (y : (Fin j → Fin n) → ℂ) (θ : ℝ) :
    ‖WithLp.toLp 2 (tensorPow j x - Complex.exp ((-(j : ℝ) * θ : ℝ) * Complex.I) • y)‖ =
      ‖WithLp.toLp 2 (tensorPow j (Complex.exp ((θ : ℂ) * Complex.I) • x) - y)‖ := by
  let p : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let q : ℂ := Complex.exp ((-(j : ℝ) * θ : ℝ) * Complex.I)
  have hp : p ^ j = Complex.exp (((j : ℝ) * θ : ℝ) * Complex.I) := by
    simp [p, ← Complex.exp_nat_mul, mul_assoc]
  have hqp : q * p ^ j = 1 := by
    unfold q
    rw [hp, ← Complex.exp_add]
    have hz : (((-(j : ℝ) * θ : ℝ) : ℂ) * Complex.I) +
        (((j : ℝ) * θ : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [hz, Complex.exp_zero]
  have htensor : tensorPow j (p • x) = p ^ j • tensorPow j x := by
    ext a
    simp [tensorPow, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  have hq : ‖q‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  change ‖WithLp.toLp 2 (tensorPow j x - q • y)‖ = ‖WithLp.toLp 2 (tensorPow j (p • x) - y)‖
  have he : tensorPow j x - q • y = q • (tensorPow j (p • x) - y) := by
    rw [htensor, smul_sub, smul_smul, hqp, one_smul]
  rw [he]
  change ‖q • WithLp.toLp 2 (tensorPow j (p • x) - y)‖ = _
  rw [norm_smul, hq, one_mul]

end Qatlib.Papers.CarlemanSim26.MainResults
