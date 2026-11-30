/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.TrotterFormula.LocalClusters.ExtensiveSuzuki

/-!
# Local-cluster Suzuki consumer

Two generators on one site fail to commute and contribute a nonzero triple commutator.
A third generator commutes with them and is assigned to a disjoint site. The consumer applies
the order-two segment selection and checks the exact exponential count.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix Complex
open scoped Classical Finset Matrix.Norms.L2Operator
open Qatlib.Concepts.TrotterFormula.LocalClusters
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki

/-- The first two labels belong to site zero and the last label belongs to site one. -/
private def support (i : Fin 3) : Finset (Fin 2) :=
  if i = 2 then {1} else {0}

/-- Skew Pauli generators and a scalar phase generator on a disjoint support. -/
private noncomputable def H : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![I, 0; 0, -I], !![0, I; I, 0], I • (1 : Matrix (Fin 2) (Fin 2) ℂ)]

/-- The disjoint pairs commute because the third generator is scalar. -/
private theorem locality (i j : Fin 3) (hij : Disjoint (support i) (support j)) :
    H i * H j = H j * H i := by
  fin_cases i <;> fin_cases j <;> simp [support] at hij <;> simp [H]

/-- All three generators are skew-Hermitian. -/
private theorem skew (i : Fin 3) : (H i)ᴴ = -H i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [H, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply]

/-- Each declared support contains a site. -/
private theorem nonempty_support (i : Fin 3) : (support i).Nonempty := by
  fin_cases i <;> simp [support]

/-- Each support has size one. -/
private theorem support_size (i : Fin 3) : (support i).card ≤ 1 := by
  fin_cases i <;> simp [support]

/-- Site zero has two incident labels and site one has one. -/
private theorem occupancy (s : Fin 2) :
    #{i ∈ Finset.univ | s ∈ support i} ≤ 2 := by
  fin_cases s <;> decide

/-- A Euclidean operator norm bound valid for the entire family. -/
private noncomputable def J : ℝ := ‖H 0‖ + ‖H 1‖ + ‖H 2‖ + 1

/-- The chosen norm bound dominates each individual generator norm. -/
private theorem norm_bound (i : Fin 3) : ‖H i‖ ≤ J := by
  fin_cases i
  all_goals first | change ‖H 0‖ ≤ J | change ‖H 1‖ ≤ J | change ‖H 2‖ ≤ J
  all_goals
    unfold J
    linarith [norm_nonneg (H 0), norm_nonneg (H 1), norm_nonneg (H 2)]

/-- The triple commutator used in the order-two budget actually contributes. -/
private theorem triple_nonzero : tupleCommutator H ![0, 1, 0] ≠ 0 := by
  intro hz
  have hz' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hz
  have him := congrArg Complex.im hz'
  norm_num [tupleCommutator, List.ofFn_succ, Qatlib.Concepts.TrotterFormula.GeneralOrder.pfNestedCommList,
    Qatlib.Concepts.TrotterFormula.LieStrang.pfComm, H, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.mul_im, Complex.mul_re] at him

/-- The concrete triple participates in the support-chain count. -/
example : Qatlib.Concepts.TrotterFormula.GeneralOrder.TrotterCommutatorCoreDefs.SupportChain
    support ![0, 1, 0] :=
  support_chain_of_tuple_commutator_ne_zero support H locality ![0, 1, 0] triple_nonzero

/-- Replacing the outer generator by the disjoint one makes the triple vanish. -/
example : tupleCommutator H ![0, 1, 2] = 0 := by
  by_contra h
  rcases support_chain_of_tuple_commutator_ne_zero support H locality ![0, 1, 2] h 2 with
    hzero | ⟨i, hlt, hi⟩
  · exact (by decide : ¬ (2 : Fin 3).val = 0) hzero
  · fin_cases i <;> simp_all [support]

/-- The two-site Suzuki word reaches a positive tolerance at nonzero time with six macros
per selected segment. -/
example :
    let r := localSuzukiSegments 2 0 1 2 J 1 (1 / 10)
    let word := recursiveSuzukiWord ((List.finRange 3).map H) 0 1 r
    0 < r ∧
      ‖word.prod - NormedSpace.exp ((1 : ℝ) • ((List.finRange 3).map H).sum)‖ ≤ 1 / 10 ∧
      word.length = 6 * r := by
  have hJ : 0 ≤ J := by unfold J; positivity
  obtain ⟨hr, herr, hlen, _, _⟩ := recursive_suzuki_selected_error_and_cost support H locality
    skew 0 1 2 nonempty_support support_size occupancy J hJ norm_bound 1 (1 / 10) (by norm_num)
  simp only [Fintype.card_fin] at hr herr hlen
  exact ⟨hr, herr, by simpa [slotsPerTerm, Nat.mul_comm] using hlen⟩

#print axioms support_chain_of_tuple_commutator_ne_zero
#print axioms nonzero_tuple_count_le
#print axioms tuple_commutator_sum_le
#print axioms term_count_le_volume_mul
#print axioms recursive_suzuki_commutator_budget_le
#print axioms recursive_suzuki_error_le_of_locality
#print axioms recursive_suzuki_selected_error_and_cost
