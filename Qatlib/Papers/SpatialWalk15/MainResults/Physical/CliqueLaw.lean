/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.NearClique
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full probability of the complete-graph event along the interior sequence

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

open ProbabilityTheory

/-- Failure of completeness forces some non-loop bit to be absent. -/
theorem incomplete_event :
    {G : SimpleGraph V | G ≠ ⊤} ⊆
      ⋃ e ∈ (Finset.univ : Finset (EdgeIndex V)), {G | bits G e = false} := by
  intro G hg
  by_contra hh
  apply hg
  ext i j
  constructor
  · exact fun he => he.ne
  intro he
  have hi : i ≠ j := he
  let e : EdgeIndex V := ⟨s(i,j),by simpa using hi⟩
  by_contra ha
  exact hh (Set.mem_iUnion₂.mpr ⟨e,Finset.mem_univ e,by simpa [bits,e] using ha⟩)

/-- Union bound over the possible missing edges. -/
theorem incomplete_bound (V : Type) [Fintype V] [DecidableEq V] (p : unitInterval) :
    chance p {G : SimpleGraph V | G ≠ ⊤} ≤
      ((Fintype.card V).choose 2:ℝ)*(1-(p:ℝ)) := by
  have ht (e : EdgeIndex V) (_ : e ∈ (Finset.univ : Finset (EdgeIndex V))) :
      chance p {G : SimpleGraph V | bits G e = false} ≤ 1-(p:ℝ) := by
    simpa using (absent_bits p ({e} : Finset (EdgeIndex V))).le
  have hu := chance_union p Finset.univ (fun e : EdgeIndex V => {G | bits G e = false}) ht
  rw [Finset.card_univ,edge_count] at hu
  exact (measureReal_mono (μ := binomialRandom V p) incomplete_event (measure_ne_top _ _)).trans hu

/-- At n⁻³ edge failure probability the graph is complete with high
probability, despite being sampled from an interior parameter. -/
theorem almostClique_complete :
    Whp almostClique (fun _ G => G = ⊤) := by
  rw [whp_iff]
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine (incomplete_bound (Fin n) (almostClique n)).trans ?_
  rw [Fintype.card_fin,Nat.cast_choose_two,almostClique_eq]
  field_simp
  linarith

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
