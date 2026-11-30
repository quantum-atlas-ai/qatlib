/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCircApprox95.MainResults.GateWordCover

/-!
# A nonuniform operator-norm budget for gate words

Each unitary replacement can have its own error budget. This supplies the full-norm
alternative to the restricted seminorm multiplication in [Knill1995], Lemma 2.3.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.QCircApprox95.MainResults

open Qatlib.Foundations.OperatorErrors.OperatorError

/-- Full operator-norm errors of paired unitary gates add across their ordered products. -/
theorem pair_list_prod_close_sum {n : ℕ}
    (l : List (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ))
    (hleft : ∀ p ∈ l, p.1 ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hright : ∀ p ∈ l, p.2 ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ‖(l.map Prod.fst).prod - (l.map Prod.snd).prod‖ ≤
      (l.map fun p => ‖p.1 - p.2‖).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hleft' : ∀ q ∈ l, q.1 ∈ Matrix.unitaryGroup (Fin n) ℂ :=
      fun q hq => hleft q (List.mem_cons_of_mem _ hq)
    have hright' : ∀ q ∈ l, q.2 ∈ Matrix.unitaryGroup (Fin n) ℂ :=
      fun q hq => hright q (List.mem_cons_of_mem _ hq)
    have htail : ‖(l.map Prod.fst).prod‖ ≤ 1 := by
      apply l2_norm_list_prod_le_one
      intro a ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      exact l2_norm_unitary_le_one (hleft' q hq)
    have hp : ‖p.2‖ ≤ 1 := l2_norm_unitary_le_one (hright p (by simp))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    calc
      _ ≤ ‖p.1 - p.2‖ * ‖(l.map Prod.fst).prod‖ +
          ‖p.2‖ * ‖(l.map Prod.fst).prod - (l.map Prod.snd).prod‖ :=
        l2_norm_rect_mul_sub_mul_le p.1 p.2 (l.map Prod.fst).prod (l.map Prod.snd).prod
      _ ≤ ‖p.1 - p.2‖ * 1 + 1 * (l.map fun q => ‖q.1 - q.2‖).sum := by
        gcongr
        exact ih hleft' hright'
      _ = _ := by simp

end Qatlib.Papers.QCircApprox95.MainResults
