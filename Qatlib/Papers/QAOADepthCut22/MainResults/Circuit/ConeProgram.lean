/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Program
public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Cone

@[expose] public section

/-!
# A gate list for the edge light cone

Execute the retained two-site phases, then the single-site mixer
rotations needed at this layer. The support shrinks as the readout
approaches. The two programs agree on the edge observable, with
no claim of equality of their entire output states.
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

/-- Layers in order of execution, with a decreasing radius. -/
def coneWord (G : SimpleGraph V) [G.LocallyFinite] (u v : V) (D : ℕ) :
    (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → List (Step (V → Bool))
  | 0, _, _ => []
  | k+1, β, γ =>
    (edgeWord D (γ 0) (treeEdges G (k+1) u v) ++ mixerWord (β 0) (sitesAt G k u v)) ++
      coneWord G u v D k (fun r => β r.succ) (fun r => γ r.succ)

/-- Exact count, including all rotations even when an angle vanishes. -/
def coneCount (G : SimpleGraph V) [G.LocallyFinite] (u v : V) (p : ℕ) :=
  ∑ k ∈ Finset.range p, ((treeEdges G (k+1) u v).card + (sitesAt G k u v).card)

/-- The returned word is unitary, query-free and uses only one- and
two-site gates on the stated support. -/
theorem coneWord_spec (G : SimpleGraph V) [G.LocallyFinite] (u v : V) (D : ℕ)
    (β γ : Fin p → ℝ) :
    Implements (sitesAt G p u v) (coneWord G u v D p β γ) (cone G u v D p β γ)
      (coneCount G u v p) := by
  induction p with
  | zero => simpa [coneCount,coneWord,cone] using! Implements.empty (sitesAt G 0 u v)
  | succ k ih =>
    have hs : sitesAt G k u v ⊆ sitesAt G (k+1) u v :=
      fun x hx => sitesAt_mono (Nat.le_succ k) x hx
    have hd := edgeWord_spec D (γ 0) (E := treeEdges G (k+1) u v)
      (S := sitesAt G (k+1) u v) (fun _ _ h => tree_ends h)
    have hm := (mixerWord_spec (β 0) (sitesAt G k u v)).widen hs
    rw [coneWord,cone,localStep,coneCount,Finset.sum_range_succ,Nat.add_comm (Finset.sum _ _)]
    exact (hd.append hm).append ((ih _ _).widen hs)

/-- Pulling a compiled program back through an observable computes
its actual readout on any pure input. -/
theorem Implements.readout {W : List (Step (V → Bool))} {n : ℕ} (h : Implements S W A n)
    (O : Matrix (V → Bool) (V → Bool) ℂ) (ψ : (V → Bool) → ℂ) :
    star (Run 1 W ψ) ⬝ᵥ O *ᵥ Run 1 W ψ = star ψ ⬝ᵥ pull A O *ᵥ ψ := by
  rw [h.run,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,pull,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]

variable [Fintype G.edgeSet]

/-- Exact full-program and light-cone agreement for the `ZᵤZᵥ`
readout, on arbitrary inputs. This does not require a tree. -/
theorem run_cone_eq (D : ℕ) (β γ : Fin p → ℝ) (a : G.Adj u v) (ψ : (V → Bool) → ℂ) :
    let full := Run 1 (fullWord D G.edgeFinset p β γ) ψ
    let localState := Run 1 (coneWord G u v D p β γ) ψ
    star full ⬝ᵥ (bitZ u * bitZ v) *ᵥ full =
      star localState ⬝ᵥ (bitZ u * bitZ v) *ᵥ localState := by
  dsimp only
  rw [(fullWord_spec _ _ _ _).readout,(coneWord_spec _ _ _ _ _ _).readout,
    (edge_cone D β γ a).1]

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
