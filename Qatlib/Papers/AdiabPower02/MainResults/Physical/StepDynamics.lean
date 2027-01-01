/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.StepProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Dynamics of the actual sampled path, including its switch times

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I] {T t a b δ : ℝ}
variable {H G U V : ℝ → Matrix I I ℂ}


namespace Comparison

namespace Grid

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.LchsSimulation.TimeOrdered (orderedEvolution_constant_hamiltonian)
open Qatlib.Foundations.OperatorErrors.OperatorError
open scoped Topology
variable {A B : Matrix I I ℂ} {r j : ℕ}

open Theorem1

/-- The derivative may ignore a single prescribed real time. -/
theorem away (a : ℝ) : ∀ᵐ t : ℝ, t ≠ a := by
  rw [ae_iff]
  simp

/-- Before a new slice starts the previous propagator is unchanged. -/
theorem previous (A B : Matrix I I ℂ) (ht : 0 < T) (hs : t ≤ mark T r j) :
    stages A B T r (j+1) t = stages A B T r j t := by
  rw [stages]
  dsimp only
  rw [before _ (by rw [advance]; exact le_add_of_nonneg_right (by positivity)) hs,one_mul]

/-- Initial value of every truncated product. -/
theorem initial (A B : Matrix I I ℂ) (ht : 0 < T) (r j : ℕ) :
    stages A B T r j 0 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => exact (previous A B ht (by unfold mark; positivity)).trans ih

/-- During the newest slice the preceding product is constant and the
correct right-endpoint sample is the generator. -/
theorem latest (A B : Matrix I I ℂ) (ht : 0 < T) (hr : 0 < r)
    (hs : t ∈ Ioo (mark T r j) (mark T r (j+1))) :
    HasDerivAt (stages A B T r (j+1))
      (-(Complex.I • (ceilingGridPath A B T r t * stages A B T r (j+1) t))) t := by
  let w := slice (value A B r (j+1)) (mark T r j) (mark T r (j+1))
  have he (u : ℝ) (hu : mark T r j < u) :
      stages A B T r (j+1) u = w u * word A B T r j := by
    rw [stages]
    dsimp only
    rw [evaluate _ _ ht hu.le]
  have hh := (active (value A B r (j+1)) hs).mul (hasDerivAt_const t (word A B T r j))
  rw [sample A B ht hr hs,he t hs.1]
  refine (hh.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [mul_zero,add_zero,neg_mul,smul_mul_assoc,mul_assoc]
  · filter_upwards [lt_mem_nhds hs.1] with u hu
    exact he u hu

/-- The step-function ODE is valid off a finite set, even though no derivative
is imposed at individual grid boundaries. -/
theorem derivative (A B : Matrix I I ℂ) (ht : 0 < T) (hr : 0 < r) (j : ℕ) :
    ∀ᵐ t : ℝ, t ∈ Ioo 0 (mark T r j) → HasDerivAt (stages A B T r j)
      (-(Complex.I • (ceilingGridPath A B T r t * stages A B T r j t))) t := by
  induction j with
  | zero => simp [mark]
  | succ j ih =>
    filter_upwards [ih,away (mark T r j)] with t h hone
    intro hs
    rcases lt_or_gt_of_ne hone with hlt|hgt
    · rw [previous A B ht hlt.le]
      refine (h ⟨hs.1,hlt⟩).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hlt] with u hu
      exact previous A B ht (le_of_lt hu)
    · exact latest _ _ ht hr ⟨hgt,hs.2⟩

/-- Existence of the specific sampled solution, with its exact endpoint word. -/
theorem solves (ha : A.IsHermitian) (hb : B.IsHermitian) (ht : 0 < T) (hr : 0 < r) :
    Solves (ceilingGridPath A B T r) (stages A B T r r) T ∧
      stages A B T r r T = word A B T r r := by
  refine ⟨⟨initial _ _ ht _ _,continuous _ _ ht _ _,?_⟩,evaluate _ _ ht (stop T hr).le⟩
  filter_upwards [derivative A B ht hr r,away 0,away T] with t he h0 hT
  intro hs
  refine ⟨ceilingGridPath_isHermitian _ _ _ _ ha hb _,he ?_⟩
  rw [stop T hr]
  exact ⟨hs.1.lt_of_ne h0.symm,hs.2.lt_of_ne hT⟩

end Grid

end Comparison

end Qatlib.Papers.AdiabPower02.MainResults.Physical
