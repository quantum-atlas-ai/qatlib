/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Locality
public import Qatlib.Papers.QAOACSP16.TypicalQaoa.LocalVariance

@[expose] public section

/-!
# From a shared light cone to covariance of actual measurement outcomes

Apply product-state factorization to Heisenberg operators. The random
variables here are the scores on one measured output string, with no
averaging over graphs or problem instances.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V : Type} [DecidableEq V] {p : ℕ} {u v : V}

namespace Graph

variable {G : SimpleGraph V} [G.LocallyFinite]


open Qatlib.Papers.QAOACSP16.TypicalQaoa
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable [Fintype V] [Fintype G.edgeSet] (β γ : Fin p → ℝ)


private theorem joint_pull (A B U : Matrix (V → Bool) (V → Bool) ℂ)
    (h : U ∈ Matrix.unitaryGroup (V → Bool) ℂ) :
    pull U (A * B) = pull U A * pull U B := by
  have hu : U * Uᴴ = 1 := h.2
  unfold pull
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᴴ,hu,Matrix.one_mul]

omit [G.LocallyFinite] in
/-- The joint score reads the product of the same two Heisenberg
operators, because the full original circuit is unitary. -/
theorem joint (e f : Sym2 V) :
    (((distribution β γ G).expect fun x => score e x * score f x : ℝ) : ℂ) =
      vacuum (pulled β γ G.edgeFinset e * pulled β γ G.edgeFinset f) := by
  have he : driver (fun x => score e x * score f x) =
      driver (score e) * driver (score f) := by
    rw [driver,driver,driver,Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    exact Complex.ofReal_mul _ _
  rw [read,he,joint_pull _ _ _ (circuit_unitary _ _ _)]
  rfl

/-- Every covariance outside the counted set in Eq. (29) vanishes. -/
theorem covariance_zero (h : G.Adj u v) {e : Sym2 V} (he : e ∈ G.edgeFinset)
    (hn : e ∉ treeEdges G (2*p+1) u v) :
    scoreCovariance (distribution β γ G) (score s(u,v)) (score e) = 0 := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hab : G.Adj a b := by simpa using he
    have hd := separated (p := p) hab hn
    unfold scoreCovariance
    apply sub_eq_zero.mpr
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_mul,joint,read,read]
    exact vacuum_factor (local_wires β γ h) (local_wires β γ hab) hd

end Graph

end Qatlib.Papers.QAOAOrig14.MainResults
