/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnitaryDigraph.MainResults.LineUnitary
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

@[expose] public section

/-!
# Vertex readout of a discrete walk on arcs

The introduction of [Severini2003] identifies arc states with positions and
coin labels. Measuring the head of the current arc gives a vertex distribution.
The paper uses a row-to-column adjacency convention. For column state vectors,
the adjoint of a matrix with that pattern transports an incoming arc to an
outgoing arc at the same vertex.
-/

set_option autoImplicit false
open scoped BigOperators
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.UnitaryDigraph.MainResults.LineUnitary

namespace Qatlib.Papers.UnitaryDigraph.MainResults.WalkReadout

variable {E V : Type} [Fintype E] [DecidableEq V]

/-- The probability of a vertex label obtained by measuring an arc state. -/
noncomputable def vertexMass (label : E → V) (ψ : QState E) (v : V) : ℝ :=
  MeasureProb ψ (Finset.univ.filter fun e => label e = v)

/-- Grouping normalized arc probabilities by their endpoint gives a probability
distribution on the vertices. -/
theorem endpoint_mass_law [Fintype V] (label : E → V) (ψ : QState E) (hψ : Normalized ψ) :
    (∀ v, 0 ≤ vertexMass label ψ v) ∧ ∑ v, vertexMass label ψ v = 1 := by
  refine ⟨fun v => measureProb_nonneg _ _, ?_⟩
  exact (Finset.sum_fiberwise (s := (Finset.univ : Finset E)) (g := label)
    (f := fun e => ‖ψ e‖ ^ 2)).trans hψ

private def restricted (label : E → V) (v : V) (ψ : QState E) (i : E) : ℂ :=
  if label i = v then ψ i else 0

private theorem sum_restricted (label : E → V) (v : V) (ψ : QState E) :
    ∑ i, Complex.normSq (restricted label v ψ i) = vertexMass label ψ v := by
  unfold vertexMass MeasureProb
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : label i = v <;> simp [restricted,h,Complex.normSq_eq_norm_sq,BornProb]

/-- A step with the forward arc pattern carries all head mass at a vertex to
tail mass at that vertex. The identity also holds for unnormalized vectors. -/
theorem forward_step_vertex_mass [DecidableEq E] (src dst : E → V) (U : Matrix E E ℂ)
    (hU : U ∈ Matrix.unitaryGroup E ℂ) (hstep : ∀ i j, U i j ≠ 0 → src i = dst j)
    (ψ : QState E) (v : V) :
    vertexMass src (ApplyGate U ψ) v = vertexMass dst ψ v := by
  have he : ApplyGate U (restricted dst v ψ) = restricted src v (ApplyGate U ψ) := by
    funext i
    by_cases hi : src i = v
    · simp only [restricted,hi,ite_true,ApplyGate,Matrix.mulVec,dotProduct]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : dst j = v
      · simp [hj]
      · have hz : U i j = 0 := by
          by_contra hn
          exact hj ((hstep i j hn).symm.trans hi)
        simp [hz]
    · simp only [restricted,hi,ite_false,ApplyGate,Matrix.mulVec,dotProduct]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : dst j = v
      · have hz : U i j = 0 := by
          by_contra hn
          exact hi ((hstep i j hn).trans hj)
        rw [hz, zero_mul]
      · simp [hj]
  rw [← sum_restricted src v, ← he, ← sum_restricted dst v]
  exact sum_normSq_mulVec_of_mem_unitaryGroup hU _

/-- On an arc-balanced finite graph there is a unitary forward walk whose
endpoint readout is normalized after every finite number of steps. -/
theorem exists_forward_walk [DecidableEq E] [Fintype V] (src dst : E → V)
    (hb : ∀ v, Nat.card {e : E // dst e = v} = Nat.card {e : E // src e = v}) :
    ∃ U : Matrix E E ℂ, U ∈ Matrix.unitaryGroup E ℂ ∧
      (∀ i j, U i j ≠ 0 ↔ src i = dst j) ∧
      ∀ (ψ : QState E), Normalized ψ → ∀ t : ℕ,
        (∀ v, 0 ≤ vertexMass dst (ApplyGate (U^t) ψ) v) ∧
        ∑ v, vertexMass dst (ApplyGate (U^t) ψ) v = 1 := by
  obtain ⟨A, hA, hpat⟩ := isUnitaryDigraph_lineOfArcs_of_arc_degree_balance src dst hb
  have hU : star A ∈ Matrix.unitaryGroup E ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_star]
    exact Matrix.mem_unitaryGroup_iff'.mp hA
  refine ⟨star A, hU, ?_, fun ψ hψ t => endpoint_mass_law _ _ (normalized_applyGate (pow_mem hU t) hψ)⟩
  intro i j
  have hp : A j i ≠ 0 ↔ dst j = src i := hpat j i
  simpa only [Matrix.star_apply, ne_eq, star_eq_zero] using hp.trans eq_comm

end Qatlib.Papers.UnitaryDigraph.MainResults.WalkReadout
