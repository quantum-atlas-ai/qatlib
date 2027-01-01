/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Count alternating crossings between consecutive nodes of (39)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.GridBound

open Polynomial Polynomial.Chebyshev

variable {k : ℕ} {P : ℝ[X]}

/-- A sign change at adjacent nodes gives an interior root. -/
theorem crossing {i : ℕ} (hi : i < k)
    (h : P.eval (node k (i+1)) * P.eval (node k i) < 0) :
    ∃ x ∈ Set.Ioo (node k (i+1)) (node k i), P.eval x = 0 := by
  have hx := (node_lt hi (Nat.lt_succ_self i)).le
  have hc : Continuous (fun x => P.eval x) := P.continuous
  rcases mul_neg_iff.mp h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact intermediate_value_Ioo' hx hc.continuousOn ⟨hb,ha⟩
  · exact intermediate_value_Ioo hx hc.continuousOn ⟨ha,hb⟩

/-- An alternating polynomial at the k+1 Chebyshev nodes has degree
at least k. All k roots used here lie in pairwise disjoint open intervals. -/
theorem crossings (hk : 0 < k)
    (h : ∀ i < k, P.eval (node k (i+1)) * P.eval (node k i) < 0) :
    k ≤ P.natDegree := by
  have hn : P ≠ 0 := by
    intro he
    simpa [he] using h 0 hk
  have ht (i : Fin k) := crossing i.isLt (h i i.isLt)
  choose x hx hz using ht
  have hf : StrictAnti x := by
    intro i j hij
    have hle : node k j ≤ node k (i.val+1) := by
      rcases (show i.val+1 ≤ j.val from hij).eq_or_lt with e|e
      · rw [e]
      · exact (node_lt j.isLt.le e).le
    exact (hx j).2.trans (hle.trans_lt (hx i).1)
  have hs : Finset.univ.image x ⊆ P.roots.toFinset := by
    intro t he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr (hz i))
  have he := (Finset.card_le_card hs).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  rwa [Finset.card_image_of_injective _ hf.injective,Finset.card_univ,Fintype.card_fin] at he

end Qatlib.Papers.QAOABddOcc14.MainResults.GridBound
