/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ComponentMass
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Gap
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Second-largest and second-smallest levels of the normalized matching Laplacian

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

namespace Components

open Regular

/-- Label and endpoint of an edge of a perfect matching. -/
abbrev Point (m : ℕ) := Fin m × Fin 2

/-- The degree-one normalized Laplacian is the identity minus adjacency. -/
def matching (m : ℕ) : Matrix (Point m) (Point m) ℂ :=
  1-(boxes m 1).adjMatrix ℂ

/-- This is precisely D^(-1/2) L D^(-1/2) at the actual degrees. -/
theorem matching_normalized (m : ℕ) :
    normalized (matching m) (fun i => valence (boxes m 1) i) = matching m := by
  have hv (i) : valence (boxes m 1) i = 1 := by
    rw [valence_eq,boxes_degree,Nat.cast_one]
  simp [Qatlib.Papers.Connectivity14.MainResults.Physical.normalized,hv,Matrix.diagonal_one]

/-- The matching sends each basis vector to the other endpoint. -/
theorem swap_ends (i : Fin m) (j k : Fin 2) (hne : j ≠ k) :
    op ((boxes m 1).adjMatrix ℂ) (ket (i,j)) = ket (i,k) := by
  ext1 p
  obtain ⟨v,z⟩ := p
  rw [column_at,ket_at]
  have hz : z ≠ j ↔ z = k := by omega
  simp [boxes,hz]

/-- Symmetric and antisymmetric edge states, kept unnormalized. -/
def edgeState (i : Fin m) (a : ℝ) :=
  ket (i,(0:Fin 2)) + (a:ℂ) • ket (i,(1:Fin 2))

/-- Exact action at the two signs. -/
theorem matching_level (i : Fin m) (ha : a^2 = 1) :
    op (matching m) (edgeState i a) = ((1-a:ℝ):ℂ) • edgeState i a := by
  have he : (a:ℂ)^2 = 1 := by exact_mod_cast ha
  rw [matching,map_sub,map_one,_root_.sub_apply]
  change edgeState i a - op ((boxes m 1).adjMatrix ℂ) (edgeState i a) = _
  rw [edgeState,map_add,map_smul,
    swap_ends i 0 1 (by decide),swap_ends i 1 0 (by decide),Complex.ofReal_sub,
    Complex.ofReal_one]
  rw [sub_smul,one_smul,smul_add,← mul_smul,← sq,he,one_smul]
  module

/-- The same eigenvalue occurs independently on distinct edges. -/
theorem separate_states (i j : Fin m) (h : i ≠ j) (a : ℝ) :
    edgeState i a ≠ 0 ∧ edgeState j a ≠ 0 ∧ ⟪edgeState i a,edgeState j a⟫_ℂ = 0 := by
  have hn (u : Fin m) : edgeState u a ≠ 0 := by
    intro he
    have ht := congrArg (fun x : EuclideanSpace ℂ (Point m) => x (u,0)) he
    simp [edgeState,ket_at] at ht
  refine ⟨hn i,hn j,?_⟩
  simp [edgeState,read_ket,ket_at,h]

/-- Every normalized matching Laplacian level lies in [0,2]. -/
theorem matching_range {v : EuclideanSpace ℂ (Point m)} (hv : ‖v‖ = 1)
    (he : op (matching m) v = (a:ℂ) • v) : 0 ≤ a ∧ a ≤ 2 := by
  have ht := adjacency_bound (boxes_degree m 1) v
  rw [Nat.cast_one,hv,one_mul] at ht
  rw [matching,map_sub,map_one,_root_.sub_apply] at he
  change v-op ((boxes m 1).adjMatrix ℂ) v = _ at he
  have hs : op ((boxes m 1).adjMatrix ℂ) v = ((1-a:ℝ):ℂ) • v := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
    rw [← he]
    abel
  rw [hs,scale_norm,hv,mul_one,abs_le] at ht
  constructor <;> linarith

end Components

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
