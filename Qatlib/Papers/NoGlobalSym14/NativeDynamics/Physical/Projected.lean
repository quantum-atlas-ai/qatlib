/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Degeneracy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact compression, effective frequency and leakage

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix ScalarModels

namespace Cells

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {γ : ℝ}

/-- The perturbation at unit overlap. -/
def strength (n k m : ℕ) := gammaC2 k n m*k / Real.sqrt n

/-- The off-diagonal magnitude of the actual two-dimensional compression. -/
def splitting (n k l m : ℕ) := strength n k m * axis k l m 0

/-- Finite compression with the order of columns r,c. -/
def compression (n k l m : ℕ) :=
  let H := model n k l m (gammaC2 k n m)
  let c := axis k l m
  !![restAxis ⬝ᵥ H *ᵥ restAxis,restAxis ⬝ᵥ H *ᵥ c;
     c ⬝ᵥ H *ᵥ restAxis,c ⬝ᵥ H *ᵥ c]

/-- The vector r is sent towards w and hence need not stay in the
plane spanned by r and c. -/
theorem move_rest (n k l m : ℕ) :
    model n k l m (gammaC2 k n m) *ᵥ restAxis =
      (-(gammaC2 k n m)*k) • restAxis - strength n k m • ![1,0,0] := by
  funext i
  fin_cases i <;> simp [model,restAxis,strength,mulVec,dotProduct,Fin.sum_univ_three]
  ring

/-- The other direction is sent into the two-dimensional plane exactly. -/
theorem move_axis (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) :
    model n k l m (gammaC2 k n m) *ᵥ axis k l m =
      (-(gammaC2 k n m)*k) • axis k l m - splitting n k l m • restAxis := by
  rw [(splits _ _ _ _ _).2,add_mulVec,mode_eigen h hk hb hm]
  funext i
  fin_cases i <;> simp [principal,restAxis,splitting,strength,axis]
  ring

/-- Entries of the exact compression using equation (8) before the
asymptotic replacement of the numerator. -/
theorem compressed (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) :
    let E := -(gammaC2 k n m)*k
    let s := splitting n k l m
    compression n k l m = !![E,-s;-s,E] := by
  have hw : restAxis ⬝ᵥ (![1,0,0] : Fin 3 → ℝ) = 0 := by
    simp [restAxis,dotProduct,Fin.sum_univ_three]
  have hc : axis k l m ⬝ᵥ (![1,0,0] : Fin 3 → ℝ) = axis k l m 0 := by
    simp [dotProduct,Fin.sum_univ_three]
  obtain ⟨he,hr,hu⟩ := orthonormal hk l m
  have he' : axis k l m ⬝ᵥ restAxis = 0 := (dotProduct_comm _ _).trans he
  simp only [compression,move_rest,move_axis h hk hb hm,dotProduct_sub,dotProduct_smul,
    hw,hc,he,he',hr,hu,smul_eq_mul,mul_one,mul_zero,sub_zero,zero_sub,splitting]

/-- A unit direction in the w,e₃ plane perpendicular to c. -/
def outside (k l m : ℕ) : Fin 3 → ℝ :=
  ![coefficient k l m,0,-axis k l m 0]

/-- The discarded coordinate on applying the combined matrix to r
has a nonzero finite value. -/
theorem leakage (hn : 1 < n) (hk : 0 < k) (hm : 0 < m) (l : ℕ) :
    let d := outside k l m
    let H := model n k l m (gammaC2 k n m)
    d ⬝ᵥ restAxis = 0 ∧ d ⬝ᵥ axis k l m = 0 ∧
    d ⬝ᵥ d = 1 ∧ d ⬝ᵥ H *ᵥ restAxis = -(strength n k m * coefficient k l m) ∧
      d ⬝ᵥ H *ᵥ restAxis < 0 := by
  have hv := (orthonormal hk l m).2.2
  have hp := coefficient_pos hk l m
  have hs : (1:ℝ) < n := by exact_mod_cast hn
  have hz : 0 < strength n k m := by unfold strength gammaC2; positivity
  dsimp only
  rw [move_rest]
  simp [outside,axis,restAxis,dotProduct,Fin.sum_univ_three] at hv ⊢
  constructor
  · ring
  constructor
  · linarith only [hv]
  exact ⟨by ring,by nlinarith only [mul_pos hz hp]⟩

end Cells

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
