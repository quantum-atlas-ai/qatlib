/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.ConeProgram
public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.MaxCut

@[expose] public section

/-!
# Finite QAOA values from the executed programs

The gate lists compiled from the graph implement the operator
and expectation identities of arXiv:2110.14206v3, Sects. 2 and
4.1. Gate counts use exact X and ZZ rotations and exclude the
preparation of the supplied plus state.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Definitions Message
open Matrix

variable {V : Type} [DecidableEq V] [Fintype V] {u v : V}
    {S T' : Finset V} {A B : Matrix (V → Bool) (V → Bool) ℂ}
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath (ApplyGate)
open SimpleGraph

variable {G : SimpleGraph V} [G.LocallyFinite] {p D : ℕ}

omit [Fintype V] in
/-- Substitute the exact graph counts in the effective circuit. -/
theorem coneCount_size (hg : LargeGirth G p) (hd : G.IsRegularOfDegree (D+1))
    (a : G.Adj u v) :
    coneCount G u v p = ∑ k ∈ Finset.range p,
      (2 * (∑ j ∈ Finset.range (k+2), D^j) - 1 + 2 * ∑ j ∈ Finset.range (k+1), D^j) := by
  refine Finset.sum_congr rfl fun k hk => ?_
  have h := Finset.mem_range.mp hk
  have h₁ := hg.mono (show k+1 ≤ p from h)
  have he := treeEdges_card h₁ a
  rw [sitesAt_card h₁ hd a] at he
  rw [sitesAt_card (hg.mono h.le) hd a, ← he, Nat.add_sub_cancel]

variable [Fintype G.edgeSet]

/-- The actual edge program on the uniform state leaves the two
path sums in Eq. (4.12). -/
theorem run_edge_value (β γ : Fin p → ℝ) (hg : LargeGirth G p)
    (hd : G.IsRegularOfDegree (D+1)) (a : G.Adj u v) :
    let ψ := Run 1 (coneWord G u v D p β γ) (plus V)
    star ψ ⬝ᵥ (bitZ u * bitZ v) *ᵥ ψ = rootSum β γ D p := by
  dsimp only
  rw [← run_cone_eq D β γ a, (fullWord_spec _ _ _ _).readout,← parity_driver,
    ← edge_formula β γ hg hd a, edgeMean_coe, heisenberg]
  rfl

/-- Execute the complete program, measure the bit string and count
the cut edges. Its expected cut fraction is Eq. (3.1). -/
theorem run_cut_fraction (β γ : Fin p → ℝ) (hD : 0 < D)
    (hg : LargeGirth G p) (hd : G.IsRegularOfDegree (D+1)) (a : G.Adj u v) :
    let ψ := Run 1 (fullWord D G.edgeFinset p β γ) (plus V)
    (∑ x, ‖ψ x‖^2 * cut G.edgeFinset x) / G.edgeFinset.card =
      1/2 + (nuPF β γ D).re / Real.sqrt D := by
  dsimp only
  rw [run_full]
  exact finite_fraction β γ hD hg hd a

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
