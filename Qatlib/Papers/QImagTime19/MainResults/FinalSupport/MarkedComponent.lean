/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.MarkedProjection
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Amplitudes discarded at one physical site

Projecting a site to its preferred direction keeps exactly those
product components whose bit there is false. Store the remaining
coefficients in a matrix with the same label and position indices.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator

namespace Encoding

variable {N t : ℕ} (E : Finset (Fin N)) (a : Fin N → State Bool)
  (f : Option ↥E × Fin t ↪ Rest E) (X : Matrix (E → Bool) (E → Bool) ℂ)

/-- The product term for one label in a fixed repetition, before summing over the encodings. -/
def component (j : (E → Bool) × Fin t) (x : Bits N) : ℂ :=
  (X * spread t (E → Bool)) (fun i => x i) j *
    word (fun i : Rest E => a i) (layout f j) (fun i => x i)

private theorem single_projection (ha : ∀ i, ‖a i‖ = 1)
    (i : Rest E) (j : (E → Bool) × Fin t) (x : Bits N) :
    ∑ b, ray (a i) (x i) b * component E a f X j (Function.update x i.val b) =
      if layout f j i then 0 else component E a f X j x := by
  have h₁ (b : Bool) : (fun k : E => Function.update x i.val b k.val) = fun k => x k.val := by
    funext k
    exact Function.update_of_ne (by
      intro he
      exact i.property (he ▸ k.property)) _ _
  have h₂ (b : Bool) : (fun k : Rest E => Function.update x i.val b k.val) =
      Function.update (fun k : Rest E => x k.val) i b := by
    funext k
    by_cases h : k = i
    · simp [h]
    · rw [Function.update_of_ne (show k.val ≠ i.val from fun e => h (Subtype.ext e)),
        Function.update_of_ne h]
  simp only [component,h₁,h₂]
  simp_rw [mul_left_comm (ray _ _ _) ((X * spread t (E → Bool)) _ _)]
  rw [← Finset.mul_sum,project_word (fun i : Rest E => ha i) i (layout f j) (fun k => x k),mul_ite,mul_zero]

/-- Explicit amplitude of the rejected part of the vector. -/
theorem rejected_entry (ha : ∀ i, ‖a i‖ = 1) (i : Rest E) (x : Bits N) :
    let χ := encode E a f X
    amp (χ - act (wire i.val (ray (a i))) χ) x =
      ∑ j, if layout f j i then component E a f X j x else 0 := by
  intro χ
  change amp χ x - amp (act (wire i.val (ray (a i))) χ) x = _
  rw [wire_entry]
  have h (z : Bits N) : amp χ z = ∑ j, component E a f X j z := encode_entry _ _ _ _ _
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Bool)),← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [single_projection _ _ _ _ ha]
    split <;> simp

/-- Keep a coefficient exactly when its string disagrees at i. -/
def rejected (i : Rest E) : Matrix (E → Bool) ((E → Bool) × Fin t) ℂ :=
  Matrix.of fun d j => if layout f j i then (X * spread t (E → Bool)) d j else 0

/-- The vector difference is an isometric image of the rejected
coefficient matrix on the complementary physical register. -/
theorem difference (ha : ∀ i, ‖a i‖ = 1) (i : Rest E) :
    let χ := encode E a f X
    χ - act (wire i.val (ray (a i))) χ =
      state (cut E) (rejected E f X i * rows (fun k : Rest E => a k) (layout f)) := by
  intro χ
  apply (EuclideanSpace.equiv _ ℂ).injective
  funext x
  refine (rejected_entry E a f X ha i x).trans ?_
  change _ = (rejected E f X i * rows (fun k : Rest E => a k) (layout f))
    (fun k => x k) (fun k => x k)
  simp only [Matrix.mul_apply,rejected,rows,Matrix.of_apply,ite_mul,zero_mul,component]

end Encoding

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
