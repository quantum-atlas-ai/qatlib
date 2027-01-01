/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.BlockSquare
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Invertible triangular coordinates for all bush layers
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

open Matrix Finset Coherent Tunneling BushGap

namespace BlockTest

variable (C : BlockTest n)

/-- The next-layer amplitude times the physical bond. Missing neighbors
contribute zero on the final layer. -/
def future (v : Site n → ℝ) (j : Fin (n+1)) (a : Fin 2) :=
  if h : j.val < n then C.bond ⟨j.val,h⟩*v (a,⟨j.val+1,by omega⟩) else 0

/-- Additivity of the physical forward term. -/
theorem future_add (x y : Site n → ℝ) (j : Fin (n+1)) (a : Fin 2) :
    C.future (x+y) j a = C.future x j a+C.future y j a := by
  by_cases h : j.val < n <;> simp [future,h,mul_add]

/-- Homogeneity of the physical forward term. -/
theorem future_smul (c : ℝ) (x : Site n → ℝ) (j : Fin (n+1)) (a : Fin 2) :
    C.future (c • x) j a = c*C.future x j a := by
  simp only [future,Pi.smul_apply,smul_eq_mul]
  split <;> ring

/-- Simultaneous completion of both scalar squares in all layers. -/
def move : (Site n → ℝ) →ₗ[ℝ] (Site n → ℝ) where
  toFun v z :=
    let i := z.2
    let w := C.run i
    let U := C.future v i 0
    if z.1 = 0 then w.row₀ (v (0,i)) (v (1,i)) U
    else w.row₁ (v (1,i)) U (C.future v i 1)
  map_add' x y := by
    funext z
    simp only [Pi.add_apply,future_add,Front.row₀,Front.row₁]
    split <;> ring
  map_smul' c x := by
    funext z
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,future_smul,Front.row₀,Front.row₁]
    split <;> ring

/-- Equal transformed coordinates and matching future data imply matching
entries in the current layer, by subtraction in reverse root order. -/
theorem recover {x y : Site n → ℝ} (h : C.move x = C.move y) (i : Fin (n+1))
    (hf : ∀ a, C.future x i a = C.future y i a) :
    ∀ a : Fin 2, x (a,i) = y (a,i) := by
  have h₁ := congrFun h (1,i)
  simp only [move,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_right (by decide : (1:Fin 2) ≠ 0),
    Front.row₁,hf,sub_left_inj] at h₁
  intro a
  fin_cases a
  · have h₀ := congrFun h (0,i)
    simpa [move,Front.row₀,hf,h₁] using h₀
  exact h₁

/-- The triangular change of variables is a bijection, including when
there are no ordinary spins. -/
theorem bijective : Function.Bijective C.move := by
  have hi : Function.Injective C.move := by
    intro x y h
    suffices ∀ i : Fin (n+1), ∀ a : Fin 2, x (a,i) = y (a,i) by
      funext z
      exact this z.2 z.1
    intro i
    induction i using Fin.reverseInduction with
    | last => exact C.recover h _ (fun _ => by simp [future])
    | cast i ih =>
      apply C.recover h
      intro a
      have hx (v : Site n → ℝ) : C.future v i.castSucc a = C.bond i*v (a,i.succ) := by
        simp [future,i.isLt]
        exact Or.inl rfl
      rw [hx,hx,ih]
  exact ⟨hi,LinearMap.surjective_of_injective hi⟩

/-- A transformed coordinate is an ordinary Euclidean linear constraint. -/
theorem normal (z : Site n) : ∃ v : Site n → ℝ, ∀ x, v ⬝ᵥ x = C.move x z := by
  refine ⟨fun i => C.move (Pi.single i 1) z,fun x => ?_⟩
  have hx : (∑ i, x i • Pi.single i (1:ℝ)) = x := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = C.move (∑ i, x i • Pi.single i (1:ℝ)) z := by
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,dotProduct]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by rw [hx]

end BlockTest

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
