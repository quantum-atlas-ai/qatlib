/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Relabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exchangeability of the full physical success event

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

/-- The evolution exponential commutes with the matrix reindexing
algebra equivalence. -/
theorem evolution_relabel (e : Equiv.Perm V) (H : Matrix V V ℂ) (t : ℝ) :
    HamiltonianEvolution (Matrix.reindexAlgEquiv ℂ ℂ e H) t =
      Matrix.reindexAlgEquiv ℂ ℂ e (HamiltonianEvolution H t) := by
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  have hc : Continuous f := f.toLinearMap.continuous_of_finiteDimensional
  unfold HamiltonianEvolution
  have ht := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) f hc ((-Complex.I*(t:ℂ)) • H)
    (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
  rw [map_smul] at ht
  exact ht.symm

/-- Relabeling the graph and the marked site together leaves the
success probability unchanged, at every time and every rate. -/
theorem hit_relabel (e : Equiv.Perm V) (G : SimpleGraph V) (i : V) (γ t : ℝ) :
    hit (relabel e G) (e i) γ t = hit G i γ t := by
  have he : (initial V).ofLp ∘ e = (initial V).ofLp := by
    funext i
    rw [Function.comp_apply,initial_at,initial_at]
  rw [hit,hit,walk,walk,at_vertex,at_vertex,generator_relabel,evolution_relabel,
    Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply,Matrix.submatrix_mulVec_equiv,
    Function.comp_apply,Equiv.symm_apply_apply,Equiv.symm_symm,he]

/-- A permutation-equivariant mark event has the same probability at
every predetermined vertex. -/
theorem same_mark (p : unitInterval) (P : SimpleGraph V → V → Prop)
    (h : ∀ (e : Equiv.Perm V) G i, P G i ↔ P (relabel e G) (e i)) (i j : V) :
    chance p {G | P G i} = chance p {G | P G j} := by
  refine chance_relabel p (Equiv.swap i j) _ _ ?_
  intro G
  simpa only [Equiv.swap_apply_left] using h (Equiv.swap i j) G i

/-- The chance of a fixed mark is the expected proportion of marks
whenever the event respects relabelings. -/
theorem fixed_mark_tally (p : unitInterval) (P : SimpleGraph V → V → Prop)
    (h : ∀ (e : Equiv.Perm V) G i, P G i ↔ P (relabel e G) (e i)) (i : V) :
    mean p (fun G => tally (P G)) =
      (Fintype.card V:ℝ)*chance p {G | P G i} := by
  rw [mean_tally]
  refine (Finset.sum_congr rfl (fun j _ => same_mark p P h j i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
