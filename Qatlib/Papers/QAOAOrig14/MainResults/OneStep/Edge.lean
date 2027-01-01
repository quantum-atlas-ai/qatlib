/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Terms
public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.Angles
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Exact physical one-layer edge value, including triangles

Use the original unscaled cost, the full matrix mixer, and the Born
measurement on the complete graph register. Specialization to three
neighbors gives the three functions entering Eq. (32).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults

variable {V : Type} [DecidableEq V] [Fintype V] {u v : V}

namespace OneStep


open Cubic

/-- Depth-one score in terms of the two degrees and common neighbors.
Both degrees include the marked edge. -/
def formula (γ β : ℝ) (d e c : ℕ) : ℝ :=
  1/2 + Real.sin (4*β) * Real.sin γ *
      (Real.cos γ^(d-1) + Real.cos γ^(e-1)) / 4 -
    Real.sin (2*β)^2 * Real.cos γ^(d-1 + (e-1) - 2*c) *
      (1 - Real.cos (2*γ)^c) / 4

variable {G : SimpleGraph V} [G.LocallyFinite] [Fintype G.edgeSet]

/-- The actual expected single-edge cut for any finite simple graph. -/
theorem arbitrary_edge (γ β : ℝ) (h : G.Adj u v) :
    Graph.edgeScore G (single β) (single γ) s(u,v) =
      formula γ β (G.degree u) (G.degree v) (commonCount G s(u,v)) := by
  apply Complex.ofReal_inj.mp
  unfold Graph.edgeScore
  rw [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_ofNat,
    expansion _ β γ h.ne,identity_term _ _ h.ne,single_term γ h,
    term_swap _ γ u v (toggle v),single_term γ h.symm,double_term γ h]
  unfold formula
  rw [show (4:ℝ)*β = 2*(2*β) by ring,Real.sin_two_mul (2*β)]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The cubic instance depends only on the common-neighbor count of
the marked edge, even in a complete component. -/
theorem cubic_edge (hd : G.IsRegularOfDegree 3) (γ β : ℝ)
    (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    Graph.edgeScore G (single β) (single γ) e = edgeValue γ β (commonCount G e) := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    have h : G.Adj i j := by simpa using he
    rw [arbitrary_edge γ β h,hd i,hd j,formula,edgeValue]
    ring

/-- The tree term at one layer for degree two is exactly three
quarters at cost angle π/4 and mixer angle π/8. -/
theorem ring_edge (hd : G.IsRegularOfDegree 2) (h : G.Adj u v)
    (hc : commonCount G s(u,v) = 0) :
    Graph.edgeScore G (single (Real.pi/8)) (single (Real.pi/4)) s(u,v) = 3/4 := by
  rw [arbitrary_edge _ _ h,hd u,hd v,hc,formula,show (4:ℝ)*(Real.pi/8) = Real.pi/2 by ring,
    Real.sin_pi_div_two,Real.sin_pi_div_four,Real.cos_pi_div_four]
  norm_num
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end OneStep

end Qatlib.Papers.QAOAOrig14.MainResults
