/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.OrbitCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A single large orbit controls the reverse measurement vector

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
variable {V : Type} [Fintype V] [DecidableEq V] {u v w i j : V} {G : SimpleGraph V}
variable {n k r m : ℕ} {γ t a b c d ε δ η σ : ℝ}
variable {H : Matrix V V ℂ} {ψ x y s : EuclideanSpace ℂ V}
variable {S : Finset V} {z : EuclideanSpace ℂ V} {w₀ : ℂ}


namespace Orbit

/-- The stabilizer of the marked vertex acts transitively on the
complement of S. -/
def Outside (G : SimpleGraph V) (i : V) (S : Finset V) :=
  ∀ j ∈ Sᶜ, ∀ u ∈ Sᶜ, ∃ e : Equiv.Perm V, e i = i ∧ e j = u ∧ relabel e G = G

/-- The evolved ket reads the corresponding column of the propagator. -/
theorem evolve_ket (H : Matrix V V ℂ) (i j : V) (t : ℝ) :
    walk H t (ket i) j = HamiltonianEvolution H t j i := by
  rw [walk,at_vertex,mulVec,dotProduct]
  simp [ket_at,mul_ite]

/-- The return state is constant along the indicated orbit. -/
theorem Outside.constant (h : Outside G i S) (γ t : ℝ) :
    ∃ a : ℂ, ∀ j ∈ Sᶜ, walk (graphWalk G i γ) t (ket i) j = a := by
  by_cases hu : (Sᶜ).Nonempty
  · obtain ⟨u,hu⟩ := hu
    refine ⟨walk (graphWalk G i γ) t (ket i) u,?_⟩
    intro j hj
    obtain ⟨e,hi,he,hg⟩ := h u hu j hj
    have hv : walk (graphWalk (relabel e G) (e i) γ) t (ket (e i)) (e u) =
        walk (graphWalk G i γ) t (ket i) u := by
      rw [evolve_ket,evolve_ket,generator_relabel,evolution_relabel]
      simp [Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply]
    rwa [hg,hi,he] at hv
  exact ⟨0,fun j hj => (hu ⟨j,hj⟩).elim⟩

omit [Fintype V] in
/-- Both terms of the physical generator are Hermitian. -/
theorem hermitian (G : SimpleGraph V) (i : V) (γ : ℝ) :
    (graphWalk G i γ).IsHermitian := by
  rw [graphWalk,← Complex.ofReal_neg]
  exact ((graph_hermitian G).smul (show IsSelfAdjoint ((-γ:ℝ):ℂ) from
    Complex.conj_ofReal _)).sub (mark_hermitian i)

/-- At every time the arbitrary-input probability is bounded by the
uniform-input probability and the input contrast near the marked site. -/
theorem Outside.transfer (h : Outside G i S) (hs : S.card ≤ (Sᶜ).card)
    (hx : ‖ψ‖ = 1) (γ t : ℝ) :
    fromInput G i γ t ψ ≤ 2*hit G i γ t + 8*portion S (contrast ψ) := by
  have hn := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨i⟩)
  obtain ⟨a,ha⟩ := h.constant γ (-t)
  have hh := hermitian G i γ
  have he := compare hn hx ((walk_norm hh (-t) (ket i)).trans (ket_norm i)) hs ha
  rw [← backwards hh,← backwards hh,read_ket,read_ket] at he
  exact he

end Orbit

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
