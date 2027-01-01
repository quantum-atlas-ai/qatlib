/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Middle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact coupling to the three-site complement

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

/-- Weight of an edge from k into the unmarked complement, including
the modification at the sender and the sign of the Hamiltonian. -/
def incidentWeight (G : SimpleGraph V) (l k : V) (d : ℝ) :=
  if k = l then -(Real.sqrt 2 / valence G l) else -d⁻¹

/-- The end opposite k lies outside the three sites, so only k can
trigger the modified weight. -/
theorem triple_entry (G : SimpleGraph V) [DecidableRel G.Adj] (hd : 0 < d)
    (k : V) {q : V} (hq : q ∈ ({l,i,j} : Finset V)ᶜ) :
    bellMatrix G l i j d k q =
      (incidentWeight G l k d:ℂ) * (G.adjMatrix ℝ k q:ℂ) := by
  have hn : q ≠ l ∧ q ≠ i ∧ q ≠ j := by simpa using hq
  rw [bellMatrix,Matrix.neg_apply,Matrix.add_apply,star_entry G _ _ _ hd,threeSites,
    Matrix.add_apply,Matrix.add_apply,mark,mark,mark,Matrix.diagonal_apply,
    Matrix.diagonal_apply,Matrix.diagonal_apply,adjMatrix_apply]
  by_cases he : k = q
  · subst k
    simp [hn.1,hn.2.1,hn.2.2]
  simp only [ite_eq_right he]
  by_cases ha : G.Adj k q
  · rw [ite_eq_left ha,ite_eq_left ha]
    by_cases hu : k = l <;> simp [incidentWeight,hu,hn.1]
  rw [ite_eq_right ha,ite_eq_right ha]
  simp

/-- Diagonal at the central direction of the Bell protocol. -/
theorem triple_center (G : SimpleGraph V) [DecidableRel G.Adj] (l i j : V) (hd : 0 < d) :
    let S : Finset V := {l,i,j}
    ⟪outside S,op (bellMatrix G l i j d) (outside S)⟫_ℂ =
      ((-d⁻¹ * internalCount G S / Sᶜ.card:ℝ):ℂ) := by
  apply central_diagonal
  intro k hk q hq
  have hn : k ≠ l ∧ k ≠ i ∧ k ≠ j := by simpa using hk
  rw [triple_entry G hd k hq,incidentWeight,ite_eq_right hn.1,Complex.ofReal_neg]

/-- The three modified rows for an arbitrary eligible triple. -/
theorem Triple.rows (ht : Triple G l i j) (hd : 0 < d) (hw : 0 < valence G l) :
    let H := bellMatrix G l i j d
    let u := outside {l,i,j}
    let a := ρ (Fintype.card V - 3)
    ⟪ket l,op H u⟫_ℂ = ((-a * Real.sqrt 2:ℝ):ℂ) ∧
    ⟪ket i,op H u⟫_ℂ = ((a * (-d⁻¹) * valence G i:ℝ):ℂ) ∧
    ⟪ket j,op H u⟫_ℂ = ((a * (-d⁻¹) * valence G j:ℝ):ℂ) := by
  have he (k : V) (hk : k ∈ ({l,i,j} : Finset V)) : ∀ q ∈ ({l,i,j} : Finset V), ¬ G.Adj k q := by
    have h₁ := ht.2.2.2.1
    have h₂ := ht.2.2.2.2.1
    have h₃ := ht.2.2.2.2.2
    intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk hq
    rcases hk with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first | assumption | exact fun h => h₁ h.symm | exact fun h => h₂ h.symm |
        exact fun h => h₃ h.symm | simp
  have hr (k : V) (hk : k ∈ ({l,i,j} : Finset V)) :=
    central_row (he k hk) (fun _ hq => triple_entry G hd k hq)
  have hl := hr l (by simp)
  have hi := hr i (by simp)
  have hj := hr j (by simp)
  simp only [ht.remaining,incidentWeight,ite_true,ite_eq_right ht.1.symm,
    ite_eq_right ht.2.1.symm] at hl hi hj
  refine ⟨?_,hi,hj⟩
  rw [hl]
  congr 1
  field_simp

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
