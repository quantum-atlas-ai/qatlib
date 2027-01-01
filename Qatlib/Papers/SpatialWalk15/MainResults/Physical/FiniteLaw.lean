/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Linear estimates and independent edge factors

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r : ℕ} {p : unitInterval}

/-- A product of functions of distinct edge bits has factorized expectation. -/
theorem independent_edges (p : unitInterval) (f : EdgeIndex V → Bool → ℝ) :
    mean p (fun G => ∏ e, f e (bits G e)) =
      ∏ e, ((p:ℝ)*f e true + (1-p:ℝ)*f e false) := by
  have hu := Fintype.prod_sum (κ := fun _ : EdgeIndex V => Bool)
    (fun e b => weight p b * f e b)
  simp only [Fintype.sum_bool,show weight p true = (p:ℝ) from rfl,
    show weight p false = 1-p from rfl] at hu
  rw [hu,mean]
  apply Fintype.sum_equiv (edgeCode V)
  intro G
  rw [atom_product,Finset.prod_mul_distrib]
  rfl

/-- Monotonicity of finite expectation. -/
theorem mean_mono {f g : SimpleGraph V → ℝ} (p : unitInterval) (h : ∀ G, f G ≤ g G) :
    mean p f ≤ mean p g :=
  Finset.sum_le_sum fun G _ => mul_le_mul_of_nonneg_left (h G) (atom_nonneg _ _)

/-- Linearity over a deterministic scalar. -/
theorem mean_mul (p : unitInterval) (f : SimpleGraph V → ℝ) (a : ℝ) :
    mean p (fun G => a*f G) = a*mean p f := by
  simp only [mean,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Expectation commutes with a finite sum. -/
theorem mean_sum {ι : Type*} (p : unitInterval) (s : Finset ι) (f : SimpleGraph V → ι → ℝ) :
    mean p (fun G => ∑ i ∈ s, f G i) = ∑ i ∈ s, mean p (fun G => f G i) := by
  simp only [mean,Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Expectation of a constant. -/
theorem mean_const (V : Type) [Fintype V] [DecidableEq V] (p : unitInterval) (a : ℝ) :
    mean p (fun _ : SimpleGraph V => a) = a := by
  rw [mean,← Finset.sum_mul,atom_total,one_mul]

/-- Markov's inequality for an event controlled by a nonnegative test function. -/
theorem markov (p : unitInterval) (S : Set (SimpleGraph V)) (f : SimpleGraph V → ℝ)
    (hf : ∀ G, 0 ≤ f G) {b : ℝ} (hh : ∀ G ∈ S, b ≤ f G) :
    b*chance p S ≤ mean p f := by
  rw [chance_mean,← mean_mul]
  refine mean_mono p fun G => ?_
  by_cases h : G ∈ S
  · rw [ite_eq_left h,mul_one]
    exact hh G h
  simp [h,hf]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
