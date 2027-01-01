/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Holding
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From the lazy Hamiltonian back to the actual graph

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H A B : Matrix V V ℂ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d r t ε σ δ η : ℝ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}

/-- A common real shift does not affect any measured transition. -/
theorem phase_read (H : Matrix V V ℂ) (s w : EuclideanSpace ℂ V) (t b : ℝ) :
    ‖⟪w,walk H t s⟫_ℂ‖ = ‖⟪w,walk (shifted H b) t s⟫_ℂ‖ := by
  rw [shift_phase H b t,inner_smul_right,norm_mul,phase_norm,one_mul]

omit [Fintype V] in
/-- The actual generator on every original vertex is recovered by a scalar shift. -/
theorem restore_matrix (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (d a : ℝ) :
    shifted (((-1:ℝ):ℂ) • plusOracle (holding (scaledGraph G d)) a (ket i)) (-(a/2)) =
      graphWalk G i ((a/2)/d) := by
  rw [graphWalk_eq,shifted,plusOracle,plusOracle,holding,Complex.ofReal_neg,
    Complex.ofReal_one,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat]
  module

/-- Same probabilities and elapsed time, with the corresponding factor
in the true jumping rate. -/
theorem restore_probability (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (d a t : ℝ) :
    searchProb (holding (scaledGraph G d)) (initial V) (ket i) a t (-1) =
      hit G i ((a/2)/d) t := by
  rw [searchProb,phase_read _ _ _ _ (-(a/2)),restore_matrix,read_ket,hit]

/-- A degree-normalized adjacency level read on the same vector. -/
theorem normalize_level (G : SimpleGraph V) [DecidableRel G.Adj]
    (he : op (G.adjMatrix ℂ) x = (a:ℂ) • x) (d : ℝ) :
    op (scaledGraph G d) x = ((a/d:ℝ):ℂ) • x := by
  rw [scaledGraph,map_smul,_root_.smul_apply,he,← mul_smul,← Complex.ofReal_mul,
    ← div_eq_inv_mul]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
