/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Invertible unit upper bidiagonal elimination

Row i subtracts a specified multiple of the next coordinate. Every
prescribed vector of eliminated coordinates has a real preimage.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia

variable {n : ℕ}

/-- Linear change of variables used to complete consecutive squares. -/
def eliminate (a : Fin n → ℝ) :
    (Fin (n+1) → ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) where
  toFun x i := if h : i.val < n then x i - a ⟨i,h⟩ * x ⟨i.val+1,by omega⟩ else x i
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' c x := by
    funext i
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
    split <;> ring

/-- The last position remains unchanged. -/
theorem last (a : Fin n → ℝ) (x : Fin (n+1) → ℝ) :
    eliminate a x (Fin.last n) = x (Fin.last n) := by
  simp [eliminate]

/-- Action at all earlier positions. -/
theorem earlier (a : Fin n → ℝ) (x : Fin (n+1) → ℝ) (i : Fin n) :
    eliminate a x i.castSucc = x i.castSucc - a i * x i.succ := by
  simp [eliminate,i.isLt]
  exact Or.inl rfl

/-- Back substitution gives a unique input for every eliminated vector. -/
theorem invertible (a : Fin n → ℝ) : Function.Bijective (eliminate a) := by
  have h : Function.Injective (eliminate a) := by
    intro x y he
    funext i
    induction i using Fin.reverseInduction with
    | last => simpa only [last] using congrFun he (Fin.last n)
    | cast i ih =>
      have hi := congrFun he i.castSucc
      rw [earlier,earlier,ih] at hi
      exact sub_left_inj.mp hi
  exact ⟨h,LinearMap.surjective_of_injective h⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia
