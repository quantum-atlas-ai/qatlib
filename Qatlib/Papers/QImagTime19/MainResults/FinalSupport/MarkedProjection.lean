/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.SpreadState
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Action of a physical one-site projection on the encoding

Projecting onto a preferred direction discards the amplitudes whose
stored bit at that site is true. The calculation is on the actual
register in the given coordinates.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator

variable {N t : ℕ}

/-- A matrix acting on a single site changes only that input bit. -/
theorem wire_entry (i : Fin N) (A : Matrix Bool Bool ℂ) (ψ : State (Bits N)) (x : Bits N) :
    amp (act (wire i A) ψ) x = ∑ b, A (x i) b * amp ψ (Function.update x i b) := by
  let e := splitSites {i}
  have h (b : Bool) : e.symm ((e x).1,(oneSite i).symm b) = Function.update x i b := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · funext j
      change x j.val = Function.update x i b j.val
      rw [Function.update_of_ne (by simpa using j.property)]
    · apply (oneSite i).injective
      rw [Equiv.apply_symm_apply]
      exact (Function.update_self i b x).symm
  change (wire i A *ᵥ (amp ψ)) x = _
  rw [Matrix.mulVec,dotProduct,← e.symm.sum_comp,Fintype.sum_prod_type]
  have he (a : {j // j ∉ ({i} : Finset (Fin N))} → Bool)
      (b : ({i} : Finset (Fin N)) → Bool) :
      wire i A x (e.symm (a,b)) = if (e x).1 = a then A (x i) (oneSite i b) else 0 := by
    change lift e _ x (e.symm (a,b)) = _
    simp only [lift,Matrix.of_apply,Equiv.apply_symm_apply, Matrix.submatrix_apply]
    rfl
  rw [Finset.sum_comm]
  simp only [he,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [← (oneSite i).symm.sum_comp]
  simp only [Equiv.apply_symm_apply,h]

namespace Encoding

private theorem ray_row {u : State Bool} (hu : ‖u‖ = 1) (b t : Bool) :
    ∑ c, ray u b c * frame u c t = if t then 0 else frame u b t := by
  have h : (frame u)ᴴ * frame u = 1 := Unitary.star_mul_self_of_mem (frame_unitary hu)
  have he : (ray u * frame u) b t = _ := congrArg (fun M => M b t)
    (show ray u * frame u = frame u * Matrix.diagonal (fun r => if r then 0 else 1) by
      rw [ray_frame, Matrix.mul_assoc _ (frame u)ᴴ,h,Matrix.mul_one])
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at he
  simpa only [mul_ite, mul_zero, mul_one] using he

variable {G : Type} [Fintype G] [DecidableEq G]

/-- The selected column determines the projection on a product word. -/
theorem project_word {a : G → State Bool} (ha : ∀ i, ‖a i‖ = 1) (i : G) (j x : G → Bool) :
    ∑ b, ray (a i) (x i) b * word a j (Function.update x i b) =
      if j i then 0 else word a j x := by
  let p := ∏ k ∈ Finset.univ.erase i, frame (a k) (x k) (j k)
  have he (b : Bool) : word a j (Function.update x i b) =
      frame (a i) b (j i) * p := by
    rw [word,← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  simp only [he,← mul_assoc,← Finset.sum_mul,ray_row (ha i),ite_mul,zero_mul]
  have hz := he (x i)
  rw [Function.update_eq_self] at hz
  rw [hz]

end Encoding

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
