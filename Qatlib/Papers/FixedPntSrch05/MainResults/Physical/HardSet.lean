/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.SmallInputs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Extracting a physical error scale without a distributional assumption

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
An independent bound for the query model used here. The cited lower bound in
reference [6] of v1 is attributed separately by the authors.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
variable [DecidableEq I] {u v : Finset I → ℂ}

namespace Degree

variable [Fintype I]

/-- If f vanishes at the empty set and has modulus one at the full set,
then some nonempty input of weight at most d witnesses the degree bound. -/
theorem witness (hu : u ∈ level I n) (hz : u ∅ = 0) (ho : u Finset.univ = 1) :
    ∃ T : Finset I, 0 < T.card ∧ T.card ≤ n ∧
      1 ≤ (1 + 2*(Fintype.card I:ℝ))^n * ‖u T‖ := by
  let s := Finset.univ.filter (fun t : Finset I => t.card ≤ n)
  have hs : (∅ : Finset I) ∈ s := by simp [s]
  obtain ⟨T,ht,hmax⟩ := Finset.exists_max_image s (fun t => ‖u t‖) ⟨∅,hs⟩
  have hg := growth hu (norm_nonneg (u T))
    (fun t h => hmax t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)) Finset.univ
  rw [ho,norm_one] at hg
  refine ⟨T,Finset.card_pos.mpr ?_,(Finset.mem_filter.mp ht).2,hg⟩
  by_contra h
  have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  norm_num [he,hz] at hg

/-- Initial error in uniform database search for an unmarked set T. -/
def fraction (T : Finset I) := (T.card:ℝ) / Fintype.card I

/-- The constant in this lower bound depends on degree only, not the number
of items. The unmarked fraction is strictly positive and can be made small. -/
theorem hard (hu : u ∈ level I n) (hz : u ∅ = 0) (ho : u Finset.univ = 1) :
    ∃ T : Finset I, 0 < fraction T ∧ fraction T ≤ (n:ℝ) / Fintype.card I ∧
      fraction T ^ n ≤ (3*(n:ℝ)) ^ n * ‖u T‖ := by
  obtain ⟨T,hp,hl,hg⟩ := witness hu hz ho
  have hn := hp.trans_le T.card_le_univ
  have h₁ : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast hn
  have hh : 0 < fraction T := div_pos (by positivity) (by positivity)
  have hm : fraction T ≤ (n:ℝ)/Fintype.card I :=
    div_le_div_of_nonneg_right (by exact_mod_cast hl) (by positivity)
  let c := 1 + 2*(Fintype.card I:ℝ)
  have he : fraction T * c ≤ 3*(n:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hm (show 0 ≤ c by unfold c; positivity)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    unfold c
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) n)]
  refine ⟨T,hh,hm,?_⟩
  calc
    _ ≤ fraction T ^ n * (c^n * ‖u T‖) := le_mul_of_one_le_right (by positivity) hg
    _ = (fraction T * c)^n * ‖u T‖ := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hh.le (by unfold c; positivity)) he n) (norm_nonneg _)

end Degree

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
