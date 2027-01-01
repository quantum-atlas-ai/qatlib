/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitReport5
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitReport7
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitChartRate
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitUnits
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rate comparisons on a common even grid from 60 through 100

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Finset Real
variable {n m i j k q : ℕ} {a b c d s t x y z u v r p h l g ε δ : ℝ}

namespace TripleFit

variable {N H M J B L U : ℕ} {ξ η : ℝ}

/-- The regression has the same unique rate in both units for all three penalties. -/
theorem same_schedule :
    (∃ a p c, Optimal 3 sizes a p c ∧ PerBitOptimal 3 a (p-1) c ∧
      c ∈ Set.Icc (0.202057668:ℝ) 0.202058256) ∧
    (∃ a p c, Optimal 5 sizes a p c ∧ PerBitOptimal 5 a (p-1) c ∧
      c ∈ Set.Icc (0.495058485:ℝ) 0.495059072) ∧
    ∃ a p c, Optimal 7 sizes a p c ∧ PerBitOptimal 7 a (p-1) c ∧
      c ∈ Set.Icc (0.701348042:ℝ) 0.701348629 := by
  obtain ⟨a,p,c,h,hc⟩ := Data5.rate
  obtain ⟨u,v,w,k,hw⟩ := Data7.rate
  refine ⟨physical_and_scaled,⟨a,p,c,h,h.normalized (by decide),?_,?_⟩,
    u,v,w,k,k.normalized (by decide),?_,?_⟩
  · exact le_trans (by norm_num) hc.1
  · exact hc.2.trans_eq (by norm_num)
  · exact le_trans (by norm_num) hw.1
  exact hw.2.trans_eq (by norm_num)

private theorem same_rate (hq : 3 ≤ q) (h : Optimal q sizes x y z)
    (hk : Optimal q sizes a p c ∨ PerBitOptimal q a p c) : c = z := by
  rcases hk with hk | hk
  · exact (h _ _ _ (hk.le _ _ _)).2.2
  have hn : ∀ n ∈ sizes, 3 ≤ n := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hn
    omega
  apply Eq.symm
  refine (hk x (y-1) z ?_).2.2
  rw [per_bit_loss hq hn,per_bit_loss hq hn,sub_add_cancel]
  exact h.le _ _ _

/-- With equal log weights and all 21 even sizes, the first fitted value is
in the rounding bin of 0.2021. The other two are strictly beyond the bins of
0.4966 and 0.6930. The inputs of any historical fit are separate data. -/
theorem excluded_bins :
    (∀ a p c, Optimal 3 sizes a p c ∨ PerBitOptimal 3 a p c →
      c ∈ Set.Ioo (0.20205:ℝ) 0.20215) ∧
    (∀ a p c, Optimal 5 sizes a p c ∨ PerBitOptimal 5 a p c → c < 0.49655) ∧
    ∀ a p c, Optimal 7 sizes a p c ∨ PerBitOptimal 7 a p c → 0.69305 < c := by
  obtain ⟨⟨_,_,_,h₃,_,e₃⟩,⟨_,_,_,h₅,_,e₅⟩,_,_,_,h₇,_,e₇⟩ := same_schedule
  refine ⟨fun _ _ _ h => ?_,fun _ _ _ h => ?_,fun _ _ _ h => ?_⟩
  · rw [same_rate le_rfl h₃ h]
    exact ⟨lt_of_lt_of_le (by norm_num) e₃.1,lt_of_le_of_lt e₃.2 (by norm_num)⟩
  · rw [same_rate (by decide) h₅ h]
    exact lt_of_le_of_lt e₅.2 (by norm_num)
  rw [same_rate (by decide) h₇ h]
  exact lt_of_lt_of_le (by norm_num) e₇.1

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
