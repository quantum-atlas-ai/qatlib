/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Links
public import Qatlib.Papers.AdiabVsAnn02.MainResults.GroundForm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Positive ground amplitudes on both root branches

Within the connected driver region, zeros propagate from either chain
to the entire basis. Taking the componentwise absolute value preserves
the ground level. The second eigenvector is orthogonal to this positive
choice by the strictly positive finite gap.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

variable {x : Site n → ℝ}

private theorem no_zero (hd : 0 < d) (hs : s < 1) (hx : Ground (bushHLam n d s) x)
    (he : bushHLam n d s *ᵥ x = mean x (bushHLam n d s) • x) (z : Site n) :
    x z ≠ 0 := by
  have ha := bushHLam_isHermitian n d s
  have ho := off_sign n hd.le hs.le
  have sym (i j : Site n) : bushHLam n d s j i = bushHLam n d s i j := by
    simpa using ha.apply i j
  have h₀ : x (1,0) ≠ 0 := by
    intro h
    have h₁ (i : Fin (n+1)) : x (1,i) = 0 := by
      induction i using Fin.induction with
      | zero => exact h
      | succ i ih => exact propagate ha ho hx he ih (leaf_negative d hs i)
    have h₂ (i : Fin (n+1)) : x (0,i) = 0 :=
      propagate ha ho hx he (h₁ i) (root_negative hd hs i)
    have hm := hx.1
    simp [Fintype.sum_prod_type,Fin.sum_univ_two,h₁,h₂] at hm
  have hh (i : Fin (n+1)) : x (1,i) ≠ 0 := by
    induction i using Fin.induction with
    | zero => exact h₀
    | succ i ih =>
      intro h
      exact ih (propagate ha ho hx he h ((sym _ _).trans_lt (leaf_negative d hs i)))
  rcases z with ⟨a,i⟩
  fin_cases a
  · intro h
    exact hh i (propagate ha ho hx he h ((sym _ _).trans_lt (root_negative hd hs i)))
  · exact hh i

private theorem orthogonal {y : Site n → ℝ} {g : ℝ}
    (hx : bushHLam n d s *ᵥ x = E • x)
    (hy : bushHLam n d s *ᵥ y = (E+g) • y) (hg : 0 < g) : x ⬝ᵥ y = 0 := by
  have ht : (bushHLam n d s)ᵀ = bushHLam n d s := by
    ext i j
    simpa using (bushHLam_isHermitian n d s).apply i j
  have h : x ⬝ᵥ (bushHLam n d s *ᵥ y) = (bushHLam n d s *ᵥ x) ⬝ᵥ y := by
    rw [dotProduct_mulVec,← mulVec_transpose,ht]
  rw [hx,hy,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at h
  exact (mul_eq_zero.mp (by linarith only [h] : g*(x ⬝ᵥ y) = 0)).resolve_left hg.ne'

/-- The physical ordered gap is the energy difference for a positive
normalized ground eigenvector and an orthogonal unit competitor. -/
theorem pair (n : ℕ) (hd : 0 < d) (hs : s ∈ Set.Ico (0:ℝ) 1) :
    ∃ x y : Site n → ℝ, (∀ z, 0 < x z) ∧ Ground (bushHLam n d s) x ∧
      bushHLam n d s *ᵥ x = mean x (bushHLam n d s) • x ∧
      (∑ z, (y z)^2) = 1 ∧ x ⬝ᵥ y = 0 ∧
      mean y (bushHLam n d s) - mean x (bushHLam n d s) = bushLamGapAt n d s := by
  have ha := bushHLam_isHermitian n d s
  obtain ⟨u,y,hu,hy,_,he,hf⟩ := ground_pair ha (size n)
  let x := fun z => |u z|
  have hx : ∀ z, 0 < x z := fun z => abs_pos.mpr (no_zero hd hs.2 hu he z)
  have hm : ∑ z, (x z)^2 = 1 := by simp only [x,sq_abs,hu.1]
  have hz := abs_eigen ha (off_sign n hd.le hs.2.le) hu he
  have hv : mean x (bushHLam n d s) = mean u (bushHLam n d s) := mean_of_eigen hz hm
  have hp := positive n hd ⟨hs.1,hs.2.le⟩
  refine ⟨x,y,hx,⟨hm,fun z h => hv.trans_le (hu.2 z h)⟩,by rw [hv]; exact hz,hy,
    orthogonal hz hf hp,?_⟩
  rw [hv,mean_of_eigen hf hy,add_sub_cancel_left]
  rfl

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
