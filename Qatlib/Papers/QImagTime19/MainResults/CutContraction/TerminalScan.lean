/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.Input
public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.PurityTest
public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.TerminalTables
public import Qatlib.Papers.QImagTime19.MainResults.Resource.DenseInputs

@[expose] public section

/-!
# Selecting the joint region from single-site data

In the local output problem of arXiv:1901.07653v3, Eqs. (37)–(38),
the joint region need not be prespecified. First compute four Pauli
values per site and perform a scalar test on the reconstructed qubit.
The test costs a constant number of exact real operations.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Finset Matrix LocalSupport LocalFilter LatticeSupport LocalSolver
open LatticeEvolution (index)
open scoped Matrix.Norms.L2Operator

variable {N L m n w r : ℕ} [NeZero m] {S : Fin m → Finset (Fin N)}

open Resource.DenseElimination Resource.PauliTable
open LayerColoring (Incidence)

open FinalSupport

variable (h : ∀ j, (S j).Nonempty) (a : Fin N → State Bool) (A : Filters S) (τ : ℝ)

open Resource.DenseInputs

/-- A finite arithmetic test on the four measured moments. After the
reconstruction, 32 operations cover four complex squared norms, their
sum, both thresholds and two real comparisons. -/
def checkQubit (i : Fin N) (η : ℝ) (t : Label {i} → ℂ) : Run Bool := by
  classical
  exact (words {i}).bind fun P =>
    (read {i} P t).bind fun M =>
      ⟨decide (passes η (M.submatrix (oneSite i).symm (oneSite i).symm)),32⟩

/-- Constant operation count, including the Pauli reconstruction. -/
theorem checkQubit_work (i : Fin N) (η : ℝ) (t : Label {i} → ℂ) :
    (checkQubit i η t).work = 281 := by
  simp only [checkQubit, Run.bind, words_work, read_work, card_singleton]
  norm_num

/-- On a physical singleton table the decision is exactly the
near-purity criterion from the output construction. -/
theorem checkQubit_value {ψ : State (Bits N)} (hψ : ‖ψ‖ = 1) (i : Fin N) (η : ℝ) :
    (checkQubit i η (table ψ {i})).value = true ↔ PureEnough η ψ i := by
  classical
  simp only [checkQubit, Run.bind, words_value, read_value, table, recovery,
    decide_eq_true_eq]
  exact passes_iff hψ i η

/-- Retain the four moments and a test result for every qubit. -/
abbrev Survey (N : ℕ) := (i : Fin N) → (Label {i} → ℂ) × Bool

/-- Collect all singleton tables and compute the selection flags. -/
def scan (L : ℕ) (η : ℝ) : Run (Survey N) :=
  let sample (i : Fin N) := (acquire h a A τ L {i}).bind fun t =>
    (checkQubit i η t).bind fun ok => (⟨(t,ok),0⟩ : Run ((Label {i} → ℂ) × Bool))
  ⟨fun i => (sample i).value, ∑ i, (sample i).work⟩

/-- The sites failing the computable purity test form the joint region. -/
def jointSites (d : Survey N) : Finset (Fin N) := univ.filter fun i => !(d i).2

/-- Scan work includes computing each singleton's complete table once. -/
theorem scan_work (hw : Width S w) (hr : Incidence S r) (hL : L ≤ n*m) (η : ℝ) :
    (scan h a A τ L η).work ≤ N * (readoutWork N w (n*r) 1 + 281) := by
  simp only [scan, Run.bind, Nat.add_zero, checkQubit_work]
  refine (sum_le_sum fun i _ => Nat.add_le_add_right
    (acquire_work h a A τ hw hr hL {i} (card_singleton _).le) 281).trans_eq ?_
  simp

/-- The singleton tables obtained from physical input are the exact
terminal tables, regardless of whether a site passes the test. -/
theorem scan_values (ha : ∀ i, ‖a i‖ = 1) (L : ℕ) (η : ℝ) :
    (fun i => ((scan h a A τ L η).value i).1) =
      fun i => table (trotterSeq (embedded A) τ (tensor a) L) {i} := by
  funext i
  exact acquire_value h a A τ ha L {i}

/-- The joint region is found from the input data alone. This proof
also handles a test exactly on the threshold. -/
theorem joint_sites_eq (ha : ∀ i, ‖a i‖ = 1) (L s : ℕ) (ε : ℝ) :
    jointSites (scan h a A τ L (copies s ε : ℝ)⁻¹).value =
      selected s ε (trotterSeq (embedded A) τ (tensor a) L) := by
  let ψ := trotterSeq (embedded A) τ (tensor a) L
  let η := (copies s ε : ℝ)⁻¹
  have hψ : ‖ψ‖ = 1 := trotterSeq_norm_eq_one _ _ (tensor_unit ha) _
  ext i
  rw [jointSites, mem_filter, mem_selected]
  change (i ∈ univ ∧ (!(checkQubit i η (acquire h a A τ L {i}).value).value) = true) ↔
    ¬ PureEnough η ψ i
  have he : (acquire h a A τ L {i}).value = table ψ {i} := acquire_value h a A τ ha _ _
  rw [he, ← checkQubit_value hψ i η]
  simp

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
