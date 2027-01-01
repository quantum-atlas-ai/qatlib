/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Parallel
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Coloring
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Parallel depth for the ring of disagrees

Each color occupies one phase slot per round. The mixer
requires just one more. The resulting lists implement the
full unitary of Eq. (6) on arbitrary input states.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open SimpleGraph Schedule
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit

variable {V K : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {p : ℕ}

section
variable [Fintype K] [DecidableEq K] (color : ↥G.edgeFinset → K)

/-- The complete execution schedule, consisting of all color slots
of each layer followed by that layer's mixer. -/
def program : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → List (List (Operation V))
  | 0, _, _ => []
  | p+1, β, γ =>
    (Parallel.slots color (Graph.instanceOf G) (γ 0) ++ mixing V (β 0)) ++
      program p (fun i => β i.succ) (fun i => γ i.succ)

/-- Original physical clause gates grouped according to any valid
coloring of the edge supports. -/
theorem program_runs (h : separated G color) (β γ : Fin p → ℝ) :
    Runs 2 (program color p β γ) (circuit p β γ (cut G.edgeFinset))
      (p * (Fintype.card K + 1)) (p * (G.edgeFinset.card + Fintype.card V)) := by
  induction p with
  | zero => simpa [program,circuit] using! Runs.empty (V := V) 2
  | succ p ih =>
    have hc := Parallel.slots_run color (Graph.instanceOf G) (γ 0) (Graph.width G) h
    rw [Graph.instance_cost,Fintype.card_coe] at hc
    have hm := mixing_runs (V := V) (show 1 ≤ 2 by decide) (β 0)
    rw [program,circuit,step,show (p+1)*(Fintype.card K+1) =
      Fintype.card K + 1 + p*(Fintype.card K+1) by ring,
      show (p+1)*(G.edgeFinset.card+Fintype.card V) =
      G.edgeFinset.card + Fintype.card V + p*(G.edgeFinset.card+Fintype.card V) by ring]
    exact (hc.append hm).append (ih _ _)

/-- Acting on the supplied product state, the same schedule
recovers every actual Born probability with zero oracle queries. -/
theorem program_output (h : separated G color) (β γ : Fin p → ℝ) :
    let W := word (program color p β γ)
    IsUnitaryCircuit W ∧ QueryCount W = 0 ∧
    Run 1 W (plus V) = state β γ (cut G.edgeFinset) ∧
    ∀ x, ‖Run 1 W (plus V) x‖^2 = probability β γ (cut G.edgeFinset) x := by
  have hr := program_runs color h β γ
  exact ⟨hr.physical.1,hr.physical.2,hr.run _,fun _ => by rw [hr.run]; rfl⟩

end

variable [G.LocallyFinite] (hd : G.IsRegularOfDegree 2) (hc : G.Connected)
include hd hc

/-- The depth 3p of Section IV on all even rings, using exactly
2pN elementary gates on N vertices. -/
theorem even_schedule (h : Even (Fintype.card V)) (β γ : Fin p → ℝ) :
    ∃ color : ↥G.edgeFinset → Bool, separated G color ∧
      Runs 2 (program color p β γ) (circuit p β γ (cut G.edgeFinset))
        (3*p) (2*p*Fintype.card V) := by
  obtain ⟨c,hc'⟩ := two_colors hd hc h
  refine ⟨c,hc',?_⟩
  rw [show 3*p = p*(Fintype.card Bool+1) by rw [Fintype.card_bool]; ring,
    show 2*p*Fintype.card V = p*(G.edgeFinset.card+Fintype.card V) by rw [edge_number hd]; ring]
  exact program_runs c hc' β γ

/-- Corrected odd-ring schedule with one extra phase slot per round.
A split of the original edge gates into two groups is impossible. -/
theorem odd_schedule (h : Odd (Fintype.card V)) (β γ : Fin p → ℝ) :
    (¬ ∃ color : ↥G.edgeFinset → Bool, separated G color) ∧
    ∃ color : ↥G.edgeFinset → Fin 3, separated G color ∧
      Runs 2 (program color p β γ) (circuit p β γ (cut G.edgeFinset))
        (4*p) (2*p*Fintype.card V) := by
  obtain ⟨c,hc'⟩ := three_colors hd hc
  refine ⟨no_two_colors hd hc h,c,hc',?_⟩
  rw [show 4*p = p*(Fintype.card (Fin 3)+1) by rw [Fintype.card_fin]; ring,
    show 2*p*Fintype.card V = p*(G.edgeFinset.card+Fintype.card V) by rw [edge_number hd]; ring]
  exact program_runs c hc' β γ

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
