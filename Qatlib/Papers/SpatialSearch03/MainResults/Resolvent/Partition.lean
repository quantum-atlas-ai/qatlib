/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ContinuumError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Layer sums restricted to an arbitrary interval of momenta

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable {r R : ℕ} {S : Finset (V n d)}

theorem count_box (S : Finset (V n d)) {s : ℕ} (hs : 0 < s) :
    ((S.filter fun m => maxNorm n m ≤ s).card : ℝ) ≤ 3^d * (s : ℝ)^d := by
  have hu : S.filter (fun m => maxNorm n m ≤ s) ⊆
      univ.filter (fun m : V n d => maxNorm n m ≤ s) :=
    fun m hm => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2⟩
  have h := (card_le_card hu).trans (card_le_box s)
  rw [← mul_pow]
  exact_mod_cast h.trans (Nat.pow_le_pow_left (by omega : 2*s+1 ≤ 3*s) d)

omit [NeZero n] in
theorem layer_partition (h : ∀ m ∈ S, r ≤ maxNorm n m ∧ maxNorm n m ≤ R) :
    ∑ m ∈ S, gfun (maxNorm n m) =
      ∑ s ∈ Icc r R, dfun s * ((S.filter fun m => maxNorm n m ≤ s).card : ℝ) +
        (S.card : ℝ) * gfun (R+1) := by
  have hx : ∀ m ∈ S, gfun (maxNorm n m) =
      (∑ s ∈ Icc r R, if maxNorm n m ≤ s then dfun s else 0) + gfun (R+1) := by
    intro m hm
    obtain ⟨hl,hu⟩ := h m hm
    have he := telescope hu
    have hi : Icc (maxNorm n m) R = (Icc r R).filter (fun s => maxNorm n m ≤ s) := by
      ext s
      simp only [mem_Icc,mem_filter]
      omega
    rw [hi,sum_filter] at he
    linarith
  rw [sum_congr rfl hx,sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  congr 1
  apply sum_congr rfl
  intro s _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
