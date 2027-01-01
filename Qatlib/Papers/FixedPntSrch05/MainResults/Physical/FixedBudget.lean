/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.ClassicalHard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common-cap separation on sufficiently large uniform databases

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

variable [Fintype I] [Fintype J] [Nonempty I]

/-- At a fixed positive common query cap, every finite randomized decision
tree has some input with higher failure than the balanced circuit.
The bad input may depend on that tree. -/
theorem separation (p : J → ℝ) (w : J → Tree I) (hp : ∀ j, 0 ≤ p j)
    (hs : ∑ j, p j = 1) (hw : ∀ j, tests (w j) ≤ q) (hq : 0 < q)
    (hn : ((q+1:ℕ):ℝ) * (3*((q+1:ℕ):ℝ))^(q+1) < Fintype.card I) :
    ∃ T : Finset I, 0 < fraction T ∧
      failure item (program I (Deferred.schedule q q)) (seed I q) T < risk p w T := by
  obtain ⟨T,ht,hb,he⟩ := classical_lower p w hp hs hw
  let c := (3*((q+1:ℕ):ℝ))^(q+1)
  have hc : 0 < c := by unfold c; positivity
  have hN : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have hx : fraction T * c < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb hc.le) ?_
    rw [div_mul_eq_mul_div,div_lt_iff₀ hN,one_mul]
    exact hn
  have hu : fraction T ≤ 1 := by
    rw [fraction,div_le_iff₀ hN,one_mul]
    exact_mod_cast T.card_le_univ
  have hl : fraction T ^ q ≤ fraction T := by
    simpa only [pow_one] using pow_le_pow_of_le_one ht.le hu (show 1 ≤ q from hq)
  have hg := (mul_le_mul_of_nonneg_right hl hc.le).trans_lt hx
  have ha := mul_lt_mul_of_pos_left hg (pow_pos ht (q+1))
  change fraction T ^ (q+1) ≤ c * risk p w T at he
  refine ⟨T,ht,?_⟩
  rw [(upper_bound _).2.2.2 T,show 2*q+1 = q+1+q by omega,pow_add]
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only [ha,he]

end Degree

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
