/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.StepWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Right-sampled steps on the original physical clock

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

/-- Time after j complete slices. -/
def mark (T : ℝ) (r j : ℕ) := (j:ℝ) * (T / r)

/-- The frozen Hamiltonian for the j-th right endpoint. -/
def value (A B : Matrix I I ℂ) (r j : ℕ) := (1-(j:ℝ)/r) • A + ((j:ℝ)/r) • B

/-- Partial propagation, with the most recent slice acting on the left. -/
def stages (A B : Matrix I I ℂ) (T : ℝ) (r : ℕ) : ℕ → ℝ → Matrix I I ℂ
  | 0 => fun _ => 1
  | k+1 => fun t => slice (value A B r (k+1)) (mark T r k) (mark T r (k+1)) t *
      stages A B T r k t

/-- The sampled exponential product from page 4. -/
def word (A B : Matrix I I ℂ) (T : ℝ) (r : ℕ) : ℕ → Matrix I I ℂ
  | 0 => 1
  | k+1 => HamiltonianEvolution (value A B r (k+1)) (T/r) * word A B T r k

/-- Consecutive endpoints are one slice apart. -/
theorem advance (T : ℝ) (r j : ℕ) : mark T r (j+1) = mark T r j + T/r := by
  rw [mark,mark,Nat.cast_succ]
  ring

/-- The last endpoint is the specified physical duration. -/
theorem stop (T : ℝ) (hr : 0 < r) : mark T r r = T :=
  mul_div_cancel₀ T (by positivity : (r:ℝ) ≠ 0)

/-- The ceiling convention selects one right endpoint, including at the end
of the slice. -/
theorem index (ht : 0 < T) (hr : 0 < r)
    (hs : t ∈ Ioc (mark T r j) (mark T r (j+1))) : ⌈(r:ℝ)*t/T⌉₊ = j+1 := by
  have h (k : ℕ) : mark T r k = (k:ℝ)*T/r := by rw [mark,mul_div_assoc]
  have h1 := (div_lt_iff₀ (by positivity : 0 < (r:ℝ))).mp ((h j) ▸ hs.1)
  have h2 := (le_div_iff₀ (by positivity : 0 < (r:ℝ))).mp ((h (j+1)) ▸ hs.2)
  rw [Nat.ceil_eq_iff (by omega),Nat.add_sub_cancel,lt_div_iff₀ ht,div_le_iff₀ ht]
  constructor <;> linarith

omit [Fintype I] [DecidableEq I] in
/-- The path gives exactly the chosen frozen value inside the active interval. -/
theorem sample (A B : Matrix I I ℂ) (ht : 0 < T) (hr : 0 < r)
    (hs : t ∈ Ioo (mark T r j) (mark T r (j+1))) :
    Theorem1.ceilingGridPath A B T r t = value A B r (j+1) := by
  have he := index ht hr (Ioo_subset_Ioc_self hs)
  rw [Theorem1.ceilingGridPath,he,value]

/-- Every finite product is absolutely continuous. -/
theorem continuous (A B : Matrix I I ℂ) (ht : 0 < T) (r j : ℕ) :
    AbsolutelyContinuousOnInterval (stages A B T r j) 0 T := by
  induction j with
  | zero =>
    rw [stages]
    exact (contDiffOn_const).absolutelyContinuousOnInterval
  | succ k ih =>
    rw [stages]
    exact multiply (regular _ (by rw [advance]; exact le_add_of_nonneg_right (by positivity)) _) ih

/-- Evaluate the exact product once every included slice has elapsed. -/
theorem evaluate (A B : Matrix I I ℂ) (ht : 0 < T) (hs : mark T r j ≤ t) :
    stages A B T r j t = word A B T r j := by
  induction j with
  | zero => rfl
  | succ k ih =>
    have hl : mark T r k ≤ t := by
      rw [advance] at hs
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ T/r)).trans hs
    rw [stages]
    dsimp only
    rw [finished _ hs,advance,add_sub_cancel_left,ih hl,word]

end Grid

end Comparison

end Qatlib.Papers.AdiabPower02.MainResults.Physical
