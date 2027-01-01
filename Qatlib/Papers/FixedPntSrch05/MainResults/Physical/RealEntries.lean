/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.CompiledLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The real operations used by directed search

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}

namespace RealCircuit

open PolymorphicPartialTrace

/-- Fixed by complex conjugation in the stated computational basis. -/
def realGate (U : Matrix I I ℂ) : Prop := ∀ i j, star (U i j) = U i j

/-- The computational coordinates of a real input. -/
def realState (v : QState I) : Prop := ∀ i, star (v i) = v i

/-- A real flag and a real data vector give a real joint input. -/
theorem joint_real (r : ℝ) {v : QState I} (h : realState v) :
    realState (joint (coin r) v) := by
  rintro ⟨a,i⟩
  have hc : star (coin r a) = coin r a := by cases a <;> simp [coin]
  change star (coin r a * v i) = _
  rw [star_mul,h i,hc,mul_comm]
  rfl

/-- The reversible test uses only zero and unit entries. -/
theorem permutation [DecidableEq I] (σ : I → I) : realGate (permMatrix σ) := by
  intro i j
  by_cases h : i = σ j <;> simp [permMatrix,h]

/-- No operation. -/
theorem idle [DecidableEq I] : realGate (1 : Matrix I I ℂ) := permutation id

/-- Closure under products of local gates. -/
theorem product [Fintype I] {U V : Matrix I I ℂ} (h : realGate U) (g : realGate V) :
    realGate (U * V) := by
  intro i j
  simp only [Matrix.mul_apply,star_sum,star_mul,h _ _,g _ _]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Real gates are closed under taking adjoints. -/
theorem adjoint {U : Matrix I I ℂ} (h : realGate U) : realGate Uᴴ := by
  intro i j
  simp only [conjTranspose_apply,h _ _]

/-- Closure under parallel tensor factors. -/
theorem tensor {U : Matrix I I ℂ} {V : Matrix J J ℂ} (h : realGate U) (g : realGate V) :
    realGate (TensorGate U V) := by
  rintro ⟨a,i⟩ ⟨b,j⟩
  rw [tensorGate_apply,star_mul,h _ _,g _ _,mul_comm]

/-- Real gates can be coherently controlled by computational labels. -/
theorem block [DecidableEq J] {A : J → Matrix I I ℂ} (h : ∀ j, realGate (A j)) :
    realGate (controlledBlock A) := by
  rintro ⟨a,i⟩ ⟨b,j⟩
  by_cases he : a = b
  · subst a
    simpa only [controlledBlock,ite_true] using h b i j
  · simp [controlledBlock,he]

/-- Multiplication on a real vector produces real amplitudes. -/
theorem apply_real [Fintype I] {U : Matrix I I ℂ} (h : realGate U)
    {v : QState I} (g : realState v) : realState (U *ᵥ v) := by
  intro i
  simp only [mulVec_apply_eq_sum,star_sum,star_mul,h _ _,g _]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end RealCircuit

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
