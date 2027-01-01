/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Boundaries.Noise
public import Qatlib.Papers.QAOACSP16.MainResults.Estimate.Selected
public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Frozen
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fourier coordinates of a phase with arbitrary factors deleted

The response polynomial is evaluated at the true mixer weight. Its
tangent is evaluated before deletion, so one common function controls
all one-factor differences by Bessel's inequality.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Boundary

open Readout PredicateFour.Typicality PredicateFour.CSPModel Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype P] {m k D : ℕ}
variable (A : Drive V P m) (γ : ℝ) (I : Finset (Fin m)) (ω : Fin m → P)

/-- Cost phase restricted to a finite set of input terms. -/
def plane (x : V → Bool) := ∏ j ∈ I, A.turn j γ x (ω j)

/-- The restricted product has norm one at every input. -/
theorem plane_norm (x : V → Bool) : ‖plane A γ I ω x‖ = 1 := by
  simp only [plane, Drive.turn, norm_prod, Complex.norm_exp_I_mul_ofReal, Finset.prod_const_one]

/-- Removing j from a product already independent of j changes nothing. -/
theorem plane_fixed {j : Fin m} (hj : j ∉ I) (y : Fin m → P) (x : V → Bool) :
    plane A γ I (Dependence.patch {j} ω y) x = plane A γ I ω x := by
  apply Finset.prod_congr rfl
  intro i hi
  have hn : i ≠ j := by rintro rfl; exact hj hi
  simp [Dependence.patch,hn]

/-- Deletion can be viewed as multiplication by the inverse phase. -/
theorem plane_delete {j : Fin m} (hj : j ∈ I) (x : V → Bool) :
    plane A γ (I.erase j) ω x = plane A γ I ω x * A.turn j (-γ) x (ω j) := by
  have e : A.turn j γ x (ω j) * A.turn j (-γ) x (ω j) = 1 := by
    unfold Drive.turn
    rw [← Complex.exp_add]
    push_cast
    ring_nf
    exact Complex.exp_zero
  unfold plane
  rw [← Finset.prod_erase_mul _ _ hj, mul_assoc, e, mul_one]

variable [Fintype V] [DecidableEq V]

/-- Readout at character S for a single mixer coefficient. -/
def response (S : Finset V) (z : ℂ) := uniformCube.expect fun x =>
  charFun S x * (z * plane A γ I ω x).re

/-- Common real-valued tangent function for a row of deletions. -/
def tangent (S : Finset V) (z : ℂ) (x : V → Bool) :=
  charFun S x * (z * plane A γ I ω x * Complex.I).re

omit [Fintype V] [DecidableEq V] in
/-- The real tangent is bounded by the original mixer coefficient. -/
theorem tangent_le (S : Finset V) (z : ℂ) (x : V → Bool) :
    |tangent A γ I ω S z x| ≤ ‖z‖ := by
  rw [tangent,abs_mul,Walsh.abs_char,one_mul]
  exact (Complex.abs_re_le_norm _).trans_eq (by
    rw [norm_mul,norm_mul,plane_norm,Complex.norm_I,mul_one,mul_one])

/-- The real response agrees with the corresponding complex phase readout. -/
theorem response_mean (S : Finset V) (z : ℂ) :
    response A γ I ω S z =
      (z * mean uniformCube (fun x => (charFun S x : ℂ) * plane A γ I ω x)).re := by
  rw [← mean_mul, response, mean, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- At a coordinate which is not read, replacing that coordinate has no effect. -/
theorem response_ignores {j : Fin m} (hj : j ∉ I) (S : Finset V) (z : ℂ) :
    ignores {j} (fun x => response A γ I x S z) := by
  intro x y
  simp only [response, plane_fixed A γ I x hj y]

/-- A bounded function of one register projects onto distinct Pauli
supports with total squared coefficient at most one. -/
theorem bessel (hi : Function.Injective A.support) (f : (V → Bool) → ℝ)
    (hf : ∀ x, |f x| ≤ 1) :
    ∑ j ∈ I, (Walsh.coeff f (A.support j))^2 ≤ 1 := by
  calc
    _ = ∑ T ∈ I.image A.support, (Walsh.coeff f T)^2 :=
      (Finset.sum_image hi.injOn).symm
    _ ≤ ∑ T, (Walsh.coeff f T)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = uniformCube.expect (fun x => f x ^ 2) := by
      rw [← Arity.parseval, Partition.normalized]
      rfl
    _ ≤ 1 := by
      refine le_trans ?_ (Avg.constant (uniformCube (V := V)) 1).le
      apply Avg.mono
      intro x
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2

end Qatlib.Papers.QAOACSP16.MainResults.Boundary
