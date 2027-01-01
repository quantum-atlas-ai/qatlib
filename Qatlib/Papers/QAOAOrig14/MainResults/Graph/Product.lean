/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.LocalRows
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Factorization in the all-plus state for disjoint wire supports

Exchange a block of wires between two independent product strings.
The row integrals then decouple without assuming positive entries or
commutativity of arbitrary intermediate circuit gates.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V : Type} [DecidableEq V] {p : ℕ} {u v : V}

namespace Graph




variable [Fintype V] {s t : Finset V} {A B : Matrix (V → Bool) (V → Bool) ℂ}

private def splice (s : Finset V) (x y : V → Bool) : V → Bool :=
  fun i => if i ∈ s then x i else y i

private def couple (s : Finset V) :
    ((V → Bool) × (V → Bool)) ≃ ((V → Bool) × (V → Bool)) where
  toFun z := (splice s z.1 z.2,splice s z.2 z.1)
  invFun z := (splice s z.1 z.2,splice s z.2 z.1)
  left_inv z := by
    ext i <;> by_cases hi : i ∈ s <;> simp [splice,hi]
  right_inv z := by
    ext i <;> by_cases hi : i ∈ s <;> simp [splice,hi]

private theorem split_sum (ha : ActsOn s A) (hb : ActsOn t B) (hd : Disjoint s t) :
    (∑ x, ∑ _y : V → Bool, row A x * row B x) =
      (∑ x, row A x) * ∑ y, row B y := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (fun x y => row A x * row B x),
    ← Fintype.sum_prod_type' (fun x y => row A x * row B y)]
  refine (Finset.sum_congr rfl ?_).trans ((couple s).sum_comp
    (fun z => row A z.1 * row B z.2))
  intro z _
  change row A z.1 * row B z.1 =
    row A (splice s z.1 z.2) * row B (splice s z.2 z.1)
  exact congrArg₂ (· * ·) (row_depends ha (fun i hi => by simp [splice,hi]))
    (row_depends hb (fun i hi => by
      have hn : i ∉ s := fun h => Finset.disjoint_left.mp hd h hi
      simp [splice,hn]))

/-- Expectation of a register operator on the uniform initial ket. -/
def vacuum (A : Matrix (V → Bool) (V → Bool) ℂ) : ℂ :=
  star (plus V) ⬝ᵥ (A *ᵥ plus V)

/-- The initial product expectation is the uniform average of row sums. -/
theorem vacuum_rows (A : Matrix (V → Bool) (V → Bool) ℂ) :
    vacuum A = OneStep.avg (row A) := by
  rw [vacuum,dotProduct,OneStep.avg]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [row,Pi.star_apply,Matrix.mulVec,dotProduct,Finset.mul_sum,plus]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Product-state expectations factor for operators acting on disjoint
sites, including the Heisenberg observables of Section III. -/
theorem vacuum_factor (ha : ActsOn s A) (hb : ActsOn t B) (hd : Disjoint s t) :
    vacuum (A * B) = vacuum A * vacuum B := by
  let c := star (plus V (fun _ => false)) * plus V (fun _ => false)
  have he (f : (V → Bool) → ℂ) : OneStep.avg f = c * ∑ x, f x := by
    rw [OneStep.avg,Finset.mul_sum]
    rfl
  have hc : c * ∑ _x : V → Bool, (1:ℂ) = 1 := by
    rw [← he,OneStep.avg_const]
  rw [vacuum_rows,vacuum_rows,vacuum_rows,he,he,he,mul_mul_mul_comm,
    ← split_sum ha hb hd]
  simp_rw [row_product ha hb hd]
  rw [show (∑ x, ∑ _y : V → Bool, row A x * row B x) =
      (∑ x, row A x * row B x) * (∑ _y : V → Bool, (1:ℂ)) by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum,mul_one],
    mul_mul_mul_comm,hc,mul_one]

end Graph

end Qatlib.Papers.QAOAOrig14.MainResults
