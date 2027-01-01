/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Fourier.Characters
public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Average
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite mean of a phase factor

The same finite distribution used by the CSP model is extended
to complex observables. In particular, the uniform register mean
agrees with the initial quantum density, and independent clause
parameters factor even for complex phases.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Readout

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Papers.QAOAOrig14.MainResults
open PredicateFour.Typicality PredicateFour.CSPModel

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ] (L : FinDist Ω)

/-- Finite expectation with complex values. -/
def mean (f : Ω → ℂ) := ∑ ω, (L.prob ω : ℂ) * f ω

/-- The real restriction is the finite expectation used for scores. -/
theorem mean_real (f : Ω → ℝ) :
    mean L (fun x => (f x : ℂ)) = (L.expect f : ℂ) := by
  simp only [mean,FinDist.expect,Complex.ofReal_sum,Complex.ofReal_mul]

/-- Constants pass through the normalized sum. -/
theorem mean_const (a : ℂ) : mean L (fun _ => a) = a := by
  rw [mean,← Finset.sum_mul,← Complex.ofReal_sum,L.sum_one,Complex.ofReal_one,one_mul]

/-- Scalar multiplication commutes with the mean. -/
theorem mean_mul (a : ℂ) (f : Ω → ℂ) : mean L (fun x => a*f x) = a * mean L f := by
  simp only [mean,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Addition commutes with the mean. -/
theorem mean_add (f g : Ω → ℂ) : mean L (fun x => f x + g x) = mean L f + mean L g := by
  simp only [mean,mul_add,Finset.sum_add_distrib]

/-- Subtraction commutes with the mean. -/
theorem mean_sub (f g : Ω → ℂ) : mean L (fun x => f x - g x) = mean L f - mean L g := by
  simp only [mean,mul_sub,Finset.sum_sub_distrib]

/-- An event-independent finite sum may be moved outside. -/
theorem mean_sum {I : Type} (s : Finset I) (f : I → Ω → ℂ) :
    mean L (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean L (f i) := by
  simp only [mean,Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Interchange the register average and the predicate average. -/
theorem mean_comm (M : FinDist Γ) (f : Ω → Γ → ℂ) :
    mean L (fun x => mean M (f x)) = mean M (fun y => mean L (fun x => f x y)) := by
  simp only [mean,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- A pointwise norm bound also bounds the complex expectation. -/
theorem norm_mean {f : Ω → ℂ} {B : ℝ} (h : ∀ ω, ‖f ω‖ ≤ B) : ‖mean L f‖ ≤ B := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ ω, L.prob ω * B := by
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (L.nonneg ω)]
      exact mul_le_mul_of_nonneg_left (h ω) (L.nonneg ω)
    _ = B := by rw [← Finset.sum_mul,L.sum_one,one_mul]

/-- The complex mean respects any uniform absolute error estimate. -/
theorem mean_error {f g : Ω → ℂ} {B : ℝ} (h : ∀ ω, ‖f ω - g ω‖ ≤ B) :
    ‖mean L f - mean L g‖ ≤ B := by
  rw [← mean_sub]
  exact norm_mean L h

/-- Product law for an arbitrary list of separate phase factors. -/
theorem mean_product [DecidableEq Ω] {m : ℕ} (p : Fin m → FinDist Ω)
    (f : Fin m → Ω → ℂ) :
    mean (independentSampleLaw p) (fun ω => ∏ i, f i (ω i)) =
      ∏ i, mean (p i) (f i) := by
  simp only [mean,independentSampleLaw,Complex.ofReal_prod,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i ω => ((p i).prob ω : ℂ) * f i ω)).symm

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Equality with the exact uniform density in the one-step circuit. -/
theorem register (f : (V → Bool) → ℂ) : OneStep.avg f = mean uniformCube f := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [plus_weight]
  simp only [Finset.prod_const,Finset.card_univ,uniformCube,Fintype.card_fun,Fintype.card_bool,
    Complex.ofReal_div,Complex.ofReal_one,Nat.cast_pow,Nat.cast_ofNat,Complex.ofReal_pow,Complex.ofReal_ofNat,
    div_pow,one_pow]

/-- On real functions this returns the ordinary uniform average. -/
theorem register_real (f : (V → Bool) → ℝ) :
    mean uniformCube (fun x => (f x : ℂ)) = (uniformExpect f : ℂ) := by
  rw [mean_real,uniformCube_expect,uniformExpect,one_div,mul_comm,← div_eq_mul_inv]

end Qatlib.Papers.QAOACSP16.MainResults.Readout
