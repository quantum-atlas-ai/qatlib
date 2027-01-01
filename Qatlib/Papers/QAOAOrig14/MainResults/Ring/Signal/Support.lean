/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Components
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Inversion
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Frustration
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Fourier exclusion of multiple missed bonds

A supported string must miss some marked-ring reward. Move the
mark to such an edge by flipping a prefix. Then the corresponding
loss component is nonzero. Fourier inversion forces all the others
to be nonzero as well, so every other reward is satisfied.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal

open Signed
open Qatlib.Papers.QAOADepthCut22.MainResults.Hyper (spin)

variable {n : ℕ}

/-- Only the exceptional Fourier mode can appear in the loss amplitudes. -/
def filtered (ψ : Ket n) := ∀ x, ∀ k : Site n, k ≠ 0 → ∑ j, weight k j * loss j ψ x = 0

private theorem loss_ne (j : Site n) (ψ : Ket n) (x : Site n → Bool)
    (h : reward j j x = 0) (hψ : ψ (flip (mask j) x) ≠ 0) : loss j ψ x ≠ 0 := by
  apply mul_ne_zero _ hψ
  rw [reward_eq] at h
  cases he : x j <;> cases hf : x (j+1)
  · simp [he,hf] at h
  · norm_num [spin]
  · norm_num [spin]
  · simp [he,hf] at h

/-- Every supported label achieves the signed optimum N−1. -/
theorem supported (hn : Even (n+3)) {ψ : Ket n} (hψ : filtered ψ)
    {y : Site n → Bool} (hy : ψ y ≠ 0) : marked n y = ((n+2:ℕ):ℝ) := by
  obtain ⟨j,hj⟩ := missed y hn
  let x := (flip (mask j)).symm y
  have hx : flip (mask j) x = y := Equiv.apply_symm_apply _ _
  have ht (i : Site n) : reward (Fin.last (n+2)) i y = reward j i x := by
    rw [← hx]
    exact congrFun (move_reward j i) x
  have hl := loss_ne j ψ x ((ht j).symm.trans hj) (by rw [hx]; exact hy)
  have ho (i : Site n) (hi : i ≠ j) : reward (Fin.last (n+2)) i y = 1 := by
    have hne : x i ≠ x (i+1) := by
      intro hh
      exact hl (simultaneous (fun l => loss l ψ x) (hψ x) (i := i)
        (by simp only [loss,hh,sub_self,zero_mul]) j)
    rw [ht,reward_eq,ite_eq_left (by simp [hi,hne])]
  rw [marked,cost,← Finset.add_sum_erase _ _ (Finset.mem_univ j),hj,zero_add]
  rw [Finset.sum_congr rfl (fun i hi => ho i (Finset.mem_erase.mp hi).1),
    Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin]
  rfl

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal
