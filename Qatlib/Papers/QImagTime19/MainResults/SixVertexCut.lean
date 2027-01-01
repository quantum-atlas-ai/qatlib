/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.Statistics.BornMetrics.EventProbability
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Tactic.IntervalCases

/-!
# The six-site MAXCUT example

Equations (57) and (58), arXiv:1901.07653v3, pp. 11–12.
A basis outcome has energy minus the number of crossing edges.
The absolute value in the readout therefore gives the reported cut
weight. Only the initial, unevolved measurement is evaluated here.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Qatlib.Papers.QImagTime19.MainResults.SixVertexCut

open Qatlib.Foundations.PureStateMath Qatlib.Foundations.BornMetrics.EventProbability
open Matrix

/-- The six edges in the order of Eq. (57), with one copy per undirected edge. -/
def edges : Fin 6 → Fin 6 × Fin 6 := ![(0,3),(1,4),(2,3),(2,4),(2,5),(4,5)]

/-- Number of edges crossing the partition encoded by the six bits. -/
def cut (z : Reg 6) : ℕ :=
  ∑ i, if z (edges i).1 = z (edges i).2 then 0 else 1

/-- Pauli Z on vertex i in the computational basis. -/
def site (i : Fin 6) : Matrix (Reg 6) (Reg 6) ℂ :=
  diagonal (fun z => PauliZ (z i) (z i))

/-- The negative sum of disagreement projectors from Eq. (58). -/
def cost : Matrix (Reg 6) (Reg 6) ℂ :=
  -∑ i, (1 / 2 : ℂ) • (1 - site (edges i).1 * site (edges i).2)

private theorem edge (i j : Fin 6) (z : Reg 6) :
    ((1 / 2 : ℂ) • (1 - site i * site j)) z z =
      ((if z i = z j then 0 else 1 : ℕ) : ℂ) := by
  rw [site, site, diagonal_mul_diagonal]
  cases hi : z i <;> cases hj : z j <;> norm_num [Matrix.smul_apply,PauliZ,hi,hj]

/-- The complete diagonal, including the minus sign on the cut value. -/
theorem cost_diagonal : cost = diagonal (fun z => -(cut z : ℂ)) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp only [cost, Matrix.neg_apply, Matrix.sum_apply, diagonal_apply_eq, cut, Nat.cast_sum, edge]
  · simp [cost, site, diagonal_mul_diagonal, Matrix.sum_apply, Matrix.smul_apply, h]

/-- Each measured label is an eigenstate with the signed energy. -/
theorem basis_energy (z : Reg 6) :
    Module.End.HasEigenvector cost.toLin' (-(cut z : ℂ)) (Pi.basisFun ℂ (Reg 6) z) := by
  rw [cost_diagonal]
  exact hasEigenvector_toLin'_diagonal _ _

/-- The three labels listed under Eq. (57), followed by their complements. -/
def winners : Finset (Reg 6) :=
  {![true,false,true,false,true,false], ![true,true,true,false,false,false],
   ![false,false,false,true,true,false], ![false,true,false,true,false,true],
   ![false,false,false,true,true,true], ![true,true,true,false,false,true]}

private theorem table : ∀ a b c d e f : Bool,
    let z : Reg 6 := ![a,b,c,d,e,f]
    cut z ≤ 5 ∧ (cut z = 5 ↔ z ∈ winners) := by
  decide

/-- The maximum cut has weight five and exactly the six specified labels attain it. -/
theorem optimal (z : Reg 6) : cut z ≤ 5 ∧ (cut z = 5 ↔ z ∈ winners) := by
  have h : ![z 0,z 1,z 2,z 3,z 4,z 5] = z := by
    funext i
    fin_cases i <;> rfl
  exact h ▸ table (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)

private theorem realizes (k : ℕ) (hk : k ≤ 5) : ∃ z, cut z = k := by
  interval_cases k
  · exact ⟨![false,false,false,false,false,false], by decide⟩
  · exact ⟨![false,true,false,false,false,false], by decide⟩
  · exact ⟨![false,false,false,false,false,true], by decide⟩
  · exact ⟨![false,false,false,false,true,false], by decide⟩
  · exact ⟨![false,false,false,true,false,true], by decide⟩
  · exact ⟨![false,false,false,true,true,false], by decide⟩

/-- The exact spectrum is the negative integer interval from zero to minus five. -/
theorem cost_spectrum (μ : ℂ) :
    μ ∈ spectrum ℂ cost ↔ ∃ k : ℕ, k ≤ 5 ∧ -(k : ℂ) = μ := by
  rw [cost_diagonal, spectrum_diagonal, Set.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨cut z, (optimal z).1, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨z, rfl⟩ := realizes k hk
    exact ⟨z, rfl⟩

/-- The nonnegative spectrum stated just below Eq. (58) excludes an actual eigenvalue. -/
theorem signed_counterexample :
    (-5 : ℂ) ∈ spectrum ℂ cost ∧ ¬ ∃ k : ℕ, k ≤ 6 ∧ (k : ℂ) = -5 := by
  refine ⟨(cost_spectrum _).2 ⟨5, le_rfl, by norm_num⟩, ?_⟩
  rintro ⟨k, hk, he⟩
  interval_cases k <;> norm_num at he

/-- Filtering the basis by its minimum energy gives the six solutions of Eq. (57). -/
theorem ground_labels :
    Finset.univ.filter (fun z => cost z z = -5) = winners ∧ winners.card = 6 := by
  refine ⟨?_, by decide⟩
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, cost_diagonal, diagonal_apply_eq,
    neg_inj, ← (optimal z).2]
  norm_cast

/-- The unevolved six-qubit plus input has optimal-label probability six out of 64. -/
theorem initial_probability :
    MeasureProb (ApplyGate (HadamardN 6) (Ket (ZeroStr 6)))
      (Finset.univ.filter (fun z => cut z = 5)) = 3 / 32 := by
  have he : Finset.univ.filter (fun z => cut z = 5) = winners := by
    ext z
    simp [(optimal z).2]
  rw [he, applyGate_hadamardN_ket_zero, measureProb_uniform, ground_labels.2, card_reg]
  norm_num

end Qatlib.Papers.QImagTime19.MainResults.SixVertexCut
