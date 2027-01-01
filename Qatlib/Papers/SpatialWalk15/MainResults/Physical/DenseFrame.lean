/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SymmetricTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Resolving the two corrected directions on a dense graph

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

/-- Shift to the central energy while retaining the true marked
projector and the missing-diagonal correction. -/
theorem graph_frame (G : SimpleGraph V) [DecidableRel G.Adj] (i : V)
    (hd : 0 < scale (Fintype.card V) p) :
    shifted (graphWalk G i (1/scale (Fintype.card V) p))
      (1/(Fintype.card V:ℝ)-1) = pairFrame (perturb p G) (initial V) (ket i) := by
  rw [graphWalk_eq,plusOracle,Complex.ofReal_one,one_smul,← free,corrected_mean G hd]
  simp only [shifted,pairFrame,Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_one]
  module

/-- The true graph transition and the shifted exchange problem have the
same measured probability at every time. -/
theorem frame_hit (G : SimpleGraph V) [DecidableRel G.Adj] (i : V)
    (hd : 0 < scale (Fintype.card V) p) (t : ℝ) :
    hit G i (1/scale (Fintype.card V) p) t =
      ‖⟪ket i,walk (pairFrame (perturb p G) (initial V) (ket i)) t (initial V)⟫_ℂ‖^2 := by
  rw [hit,← read_ket i,phase_read _ _ _ _ (1/(Fintype.card V:ℝ)-1),graph_frame G i hd]

/-- Zero self-coupling at the marked site for the centered matrix. -/
theorem zero_self (p : unitInterval) (G : SimpleGraph V) (i : V) :
    ⟪ket i,op (perturb p G) (ket i)⟫_ℂ = 0 := by
  rw [read_ket,at_vertex,mulVec,dotProduct]
  simp [ket_at,mul_ite,perturb,liftC,centered,noise]

omit [DecidableRel G.Adj] in
/-- The first power at a vertex and its adjoint have the same small bound. -/
theorem Typical.cross (h : Typical p (depth (Fintype.card V)) G)
    (hd : 0 < scale (Fintype.card V) p) (hk : 0 < depth (Fintype.card V)) (i : V) :
    ‖⟪ket i,op (perturb p G) (initial V)⟫_ℂ‖ ≤ ρ (Fintype.card V)*spread (Fintype.card V) p ∧
    ‖⟪initial V,op (perturb p G) (ket i)⟫_ℂ‖ ≤ ρ (Fintype.card V)*spread (Fintype.card V) p := by
  have hu := h.coordinates hd i (by decide : 0 < 1) hk
  rw [pow_one,pow_one,mul_comm] at hu
  rw [← test_hermitian (perturb_hermitian p G) (ket i) (initial V),← inner_conj_symm
    (op (perturb p G) (initial V)) (ket i),Complex.norm_conj,read_ket]
  exact ⟨hu,hu⟩

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
