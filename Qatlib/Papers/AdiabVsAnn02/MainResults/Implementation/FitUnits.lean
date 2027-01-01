/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitReport3
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The fitted exponential coefficient is invariant under division by bit count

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

/-- The same regression on the gap divided by n. -/
def perBit (q : ℕ) (a p c : ℝ) : List ℕ → ℝ
  | [] => 0
  | n::ns => (log (symGap q n/n)-a-p*log n+c*n)^2+perBit q a p c ns

/-- Scaling a response by 1/n translates only the power parameter. -/
theorem per_bit_loss (hq : 3 ≤ q) {ns : List ℕ} (hn : ∀ n ∈ ns, 3 ≤ n) (a p c : ℝ) :
    perBit q a p c ns = loss q a (p+1) c ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have he := hn n List.mem_cons_self
    have hp := Tunneling.symmetric_positive hq he
    rw [perBit,loss,ih (fun m hm => hn m (List.mem_cons_of_mem _ hm)),
      log_div hp.ne' (by positivity)]
    ring

/-- No different triple gives as small a sum of squares in the scaled fit. -/
def PerBitOptimal (q : ℕ) (a p c : ℝ) :=
  ∀ x y z, perBit q x y z sizes ≤ perBit q a p c sizes → x = a ∧ y = p ∧ z = c

/-- Both optima use the identical rate parameter even before any decimal rounding. -/
theorem Optimal.normalized (hq : 3 ≤ q) (h : Optimal q sizes a p c) :
    PerBitOptimal q a (p-1) c := by
  have hn : ∀ n ∈ sizes, 3 ≤ n := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hn
    omega
  intro x y z he
  rw [per_bit_loss hq hn,per_bit_loss hq hn,sub_add_cancel] at he
  obtain ⟨h₁,h₂,h₃⟩ := h _ _ _ he
  exact ⟨h₁,by linarith only [h₂],h₃⟩

/-- The same exponential exponent is recovered in the proposed plotting units. -/
theorem physical_and_scaled :
    ∃ a p c, Optimal 3 sizes a p c ∧ PerBitOptimal 3 a (p-1) c ∧
      c ∈ Set.Icc (0.202057668:ℝ) 0.202058256 := by
  obtain ⟨a,p,c,h,hc⟩ := Data3.rate
  refine ⟨a,p,c,h,h.normalized le_rfl,?_,?_⟩
  · exact (by norm_num : (0.202057668:ℝ) = (202057668:ℕ)/1000000000).trans_le hc.1
  exact hc.2.trans_eq (by norm_num)

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
