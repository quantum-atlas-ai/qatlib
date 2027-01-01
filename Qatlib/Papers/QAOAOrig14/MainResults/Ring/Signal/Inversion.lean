/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Frequency
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A support consequence of finite Fourier inversion

If only the zero frequency survives, the underlying coefficients
are all equal. With the alternating signs absorbed in the weights
their zeros are therefore simultaneous.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal

variable {N : ℕ} [NeZero N]

private theorem orthogonal (i j : Fin N) :
    (∑ k : Fin N, ((root i)⁻¹)^k.val * root k ^ j.val) =
      if i = j then (N:ℂ) else 0 := by
  have he (k : Fin N) : ((root i)⁻¹)^k.val * root k ^ j.val =
      ((root i)⁻¹ * root j)^k.val := by rw [root_swap k j,mul_pow]
  simp only [he]
  have hi : root i ≠ 0 := wave_ne _
  by_cases h : i = j
  · subst j
    simp [hi]
  have hn : (root i)⁻¹ * root j ≠ 1 := by
    intro heq
    exact h (root_inj ((inv_mul_eq_one₀ hi).mp heq))
  rw [ite_eq_right h,Fin.sum_univ_eq_sum_range (fun k => ((root i)⁻¹ * root j)^k),
    geom_sum_eq hn,mul_pow,inv_pow,root_pow,root_pow,inv_one,mul_one,sub_self,zero_div]

private theorem recover (a : Fin N → ℂ) (i : Fin N)
    (ha : ∀ k : Fin N, k ≠ 0 → ∑ j, root k ^ j.val * a j = 0) :
    (N:ℂ) * a i = ∑ j, a j := by
  calc
    _ = ∑ j, (∑ k : Fin N, ((root i)⁻¹)^k.val * root k ^ j.val) * a j := by
      simp only [orthogonal]
      simp [ite_mul]
    _ = ∑ k : Fin N, ((root i)⁻¹)^k.val * (∑ j, root k ^ j.val * a j) := by
      simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_eq_single 0]
      · simp [root_eq]
      · exact fun k _ hk => by rw [ha k hk,mul_zero]
      · simp

/-- If all nonzero frequencies vanish then the zero of one
coefficient forces every coefficient to vanish. -/
theorem simultaneous (a : Fin N → ℂ)
    (ha : ∀ k : Fin N, k ≠ 0 → ∑ j, weight k j * a j = 0)
    {i : Fin N} (hi : a i = 0) (j : Fin N) : a j = 0 := by
  let b (l : Fin N) := (-1:ℂ)^l.val * a l
  have hb (k : Fin N) (hk : k ≠ 0) : ∑ l, root k ^ l.val * b l = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) (ha k hk)
    rw [weight,show -root k = (-1:ℂ)*root k by ring,mul_pow]
    unfold b
    ring
  have he := (recover b j hb).trans (recover b i hb).symm
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr NeZero.out
  simpa [b,hi,hn] using he

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal
