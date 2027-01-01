/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ChangeDirection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Measurement of the first-order search parameters on the graph

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

variable {G : SimpleGraph V} [DecidableRel G.Adj]

variable {l i j : V} {D : Finset V}

/-- Detuning measured by counting internal directed edges in the
unmarked vertices. The returned parameter is half the signed difference. -/
def measuredShift (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (d : ℝ) :=
  (1 - d⁻¹ * internalCount G {i} / ({i} : Finset V)ᶜ.card)/2

/-- Coupling measured by the actual degree of the target. -/
def measuredRate (G : SimpleGraph V) (i : V) (d : ℝ) :=
  ρ (Fintype.card V - 1) * d⁻¹ * valence G i

/-- Perturbation relative to the exactly unmarked direction. -/
def offPlane (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (d : ℝ) :=
  remainder (scaledGraph G d) (outside {i})

/-- The physical Hamiltonian, with the change in principal direction
accounted for inside the perturbation. -/
theorem measured_matrix (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (d : ℝ) :
    graphWalk G i (1/d) = -(twoPlane (ket i) (outside {i}) + offPlane G i d) := by
  rw [graphWalk,one_div,neg_smul,twoPlane,target_ket,offPlane,remainder,scaledGraph]
  abel

omit [Fintype V] [DecidableEq V] in
/-- Entry formula in the real adjacency normalization. -/
theorem real_entry (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) (d : ℝ) :
    scaledGraph G d i j = ((d⁻¹:ℝ):ℂ) * (G.adjMatrix ℝ i j:ℂ) := by
  rw [graph_entry,adjMatrix_apply]
  by_cases he : G.Adj i j <;> simp [he]

/-- Off-diagonal entry of the free term. -/
theorem measured_cross (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (d : ℝ) :
    ⟪ket i,op (scaledGraph G d) (outside {i})⟫_ℂ = (measuredRate G i d:ℂ) := by
  rw [measuredRate,← singleton_card i]
  refine central_row ?_ (fun k _ => real_entry G i k d)
  intro j hj
  rw [Finset.mem_singleton] at hj
  subst j
  simp

/-- Difference of the diagonal terms calculated before measuring. -/
theorem measured_diagonal (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (d : ℝ) :
    ⟪outside {i},op (scaledGraph G d) (outside {i})⟫_ℂ =
      ((1-2*measuredShift G i d:ℝ):ℂ) := by
  have he := central_diagonal (H := -scaledGraph G d) (D := {i}) (d := d) (G := G)
    (by intro k _ j _; rw [Matrix.neg_apply,real_entry,neg_mul])
  rw [map_neg,_root_.neg_apply,inner_neg_right,neg_eq_iff_eq_neg] at he
  rw [he,← Complex.ofReal_neg,measuredShift]
  congr 1
  ring

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
