/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.PackedRadical
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The background and fully marked eigenvectors at the B.2 crossing

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {m k p : ℕ} {a b d t x g w γ u v : ℝ}


namespace Leading

/-- Equal couplings to the retained leaves. -/
def bright (k : ℕ) (x γ : ℝ) : Fin k → ℝ := fun _ => γ/x*Real.sqrt x

/-- Crossing involves the negative root of each star with its actual
number of retained arms. -/
theorem bright_mode (k : ℕ) (hx : 0 < x) (hg : 0 < γ) :
    let t := rootEnergy k x γ
    Mode (star (γ/x) (bright k x γ)) (spokes (bright k x γ) t) t := by
  apply star_mode
  · unfold rootEnergy radicalRoot
    exact ne_of_lt (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (neg_lt_zero.mpr (by positivity)) (by positivity)) (by norm_num))
  · simp only [bright,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_pow,Real.sq_sqrt hx.le]
    unfold rootEnergy radicalRoot
    linear_combination (γ/x)^2/4 * Real.sq_sqrt (by positivity : 0 ≤ 1+4*(k:ℝ)*x)

/-- The fully marked pair has a further shift of −1 on both colors.
Both displayed vectors are nonzero at the same physical energy. -/
theorem packed_modes (hx : 0 < x) :
    let γ := packedRate x
    let t := rootEnergy 2 x γ
    Mode (star (γ/x) (bright 2 x γ)) (spokes (bright 2 x γ) t) t ∧
    Mode (star (γ/x) (bright 1 x γ) - 1) (spokes (bright 1 x γ) (t+1)) t := by
  have hp : 0 < packedRate x := by unfold packedRate radicalRoot; positivity
  have h₁ := bright_mode 1 hx hp
  have h₂ := bright_mode 2 hx hp
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h₁ h₂
  refine ⟨h₂,?_⟩
  rw [(packed_crossing hx).mpr rfl,sub_add_cancel]
  refine ⟨h₁.1,?_⟩
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,h₁.2,sub_smul,one_smul]

/-- Rewriting the rationalized rate with the two square roots in
the denominator, using the original variable M. -/
theorem original_packed (hx : 0 < x) :
    packedRate (1/x) = 2/(Real.sqrt x*(Real.sqrt (x+8)-Real.sqrt (x+4))) := by
  have hs : ∀ d : ℝ, Real.sqrt x*radicalRoot d (1/x) = Real.sqrt (x+4*d) := by
    intro d
    rw [radicalRoot,← Real.sqrt_mul hx.le]
    congr 1
    field_simp
  have he := radical_difference (by positivity : 0 < 1/x)
  have hf : Real.sqrt x*(Real.sqrt (x+8)-Real.sqrt (x+4)) =
      x*(radicalRoot 2 (1/x)-radicalRoot 1 (1/x)) := by
    have h₁ := hs 1
    have h₂ := hs 2
    norm_num only [mul_one,show (4:ℝ)*2 = 8 by norm_num] at h₁ h₂
    rw [← h₁,← h₂,← mul_sub,← mul_assoc,← sq,Real.sq_sqrt hx.le]
  rw [hf]
  have hh : packedRate (1/x)*(x*(radicalRoot 2 (1/x)-radicalRoot 1 (1/x))) = 2 := by
    rw [mul_left_comm,he]
    field_simp
  exact (eq_div_iff (fun h => by rw [h,mul_zero] at hh; norm_num at hh)).mpr hh

end Leading

end Qatlib.Papers.WongMultimark16.Search.Physical
