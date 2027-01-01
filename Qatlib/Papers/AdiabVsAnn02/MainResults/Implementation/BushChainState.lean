/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushChainWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weighted eigenstate inequalities for both scalar and two-component chains

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X T₁ W : ℕ → ℝ} {C M : ℝ} {v w : ℝ × ℝ} {u₁ u₂ : ℕ → ℝ × ℝ}

/-- Common hypotheses of the scalar comparison and physical root chains.
The final inequality is the weighted eigenvalue identity after using a
linear lower bound for the site potentials. -/
structure ChainState (n : ℕ) (X T₁ : ℕ → ℝ) (u : ℕ → ℝ × ℝ) (d K : ℝ) : Prop where
  /-- The selected state has unit mass. -/
  unit : total n u = 1
  /-- The step is small. -/
  step : d ≤ 1
  /-- Coordinate increments are at most the common step. -/
  grid : ∀ i, i < n → |X (i+1)-X i| ≤ d
  /-- The edge weights already include the reciprocal squared mesh. -/
  links : ∀ i, i < n → 0 ≤ T₁ i ∧ T₁ i*d^2 ≤ 1
  /-- Weighted energy estimate before the choice of any moment order. -/
  energy : ∀ w : ℕ → ℝ,
    (∑ i ∈ range (n+1), weightAt (X i)*(w i^2*mass₂ (u i))) +
      (∑ i ∈ range n, T₁ i*mass₂ (w (i+1) • u (i+1)-w i • u i)) ≤
    K*(∑ i ∈ range (n+1), w i^2*mass₂ (u i)) +
      ∑ i ∈ range n, T₁ i*(w (i+1)-w i)^2*pair₂ (u i) (u (i+1))

/-- Absolute pair products on an edge are controlled by its two endpoint masses. -/
theorem pair_upper (v w : ℝ × ℝ) : pair₂ v w ≤ mass₂ v+mass₂ w := by
  have ht := mass₂_nonneg (v-w)
  have hv := mass₂_nonneg v
  have hw := mass₂_nonneg w
  simp only [mass₂,pair₂,Prod.fst_sub,Prod.snd_sub] at *
  linarith only [ht,hv,hw]

/-- Exact two-component version of the edge multiplier identity. -/
theorem edge_identity (x y : ℝ) (v w : ℝ × ℝ) :
    mass₂ (y • w-x • v) = pair₂ (w-v) (y^2 • w-x^2 • v)+(y-x)^2*pair₂ v w := by
  simp only [mass₂,pair₂,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

/-- Recover the weighted gradient from the gradient of the weighted vector. -/
theorem gradient_bound (x y : ℝ) (v w : ℝ × ℝ) :
    x^2*mass₂ (w-v) ≤ 2*mass₂ (y • w-x • v)+2*(y-x)^2*mass₂ w := by
  simp only [mass₂,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linarith only [sq_nonneg ((2*y-x)*w.1-x*v.1),sq_nonneg ((2*y-x)*w.2-x*v.2)]

/-- A power weight on the selected path. -/
def multiplier (X : ℕ → ℝ) (k i : ℕ) := weightAt (X i)^k

/-- Variation bound charged to one end of an edge. -/
theorem step_cost (ht : 0 ≤ T) (hc : T*d^2 ≤ 1) (hd : d ≤ 1) (hv : |y-x| ≤ d) (k : ℕ) :
    T*(weightAt y^k-weightAt x^k)^2 ≤ (3^k:ℝ)^2*(weightAt x^k)^2 := by
  have hl := pow_le_pow_left₀ (abs_nonneg _) (polynomial_step k (weight_ge x) (weight_ge y)
    (weight_step (by rw [abs_sub_comm];exact hv)) hd) 2
  rw [sq_abs,sub_sq_comm,mul_pow,mul_pow] at hl
  linarith only [mul_le_mul_of_nonneg_left hl ht,
    mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (3^k:ℝ)^2*(weightAt x^k)^2)]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
