/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.LocalPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local trials remain valid in the presence of distant marked sites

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

variable {G : SimpleGraph V} {i j : V}

/-- A single marked site away from all triangles has the required
short-walk return identities. -/
theorem single_local (hh : H.IsHermitian) (hs : Supported G H) (hi : TriangleFreeAt G i) :
    LocalPotential H (mark i) (ket i) := by
  refine ⟨mark_ket i,?_,?_,?_⟩
  · rw [mark_value,apply_column,hs.diagonal,zero_smul]
  · rw [mark_value,← read_ket i,return_two hh]
  rw [mark_value,apply_column,hs.triangle hi,zero_smul]

/-- A site at distance more than three is invisible to the trial.
The marked local energy is unchanged. -/
theorem LocalPotential.add_mark (h : LocalPotential H A (ket i))
    (hs : Supported G H) (hf : Far G i j) : LocalPotential H (A + mark j) (ket i) := by
  have hz := hf.symm
  refine ⟨?_,?_,?_,?_⟩
  · rw [map_add,_root_.add_apply,h.1,mark_value,ket_at,ite_eq_right hz.1,zero_smul,add_zero]
  · rw [map_add,_root_.add_apply,h.2.1,mark_value,apply_column,hs j i hz.2.1,
      zero_smul,zero_add]
  · rw [map_add,_root_.add_apply,h.2.2.1,mark_value,apply_column,hs.two hz,zero_smul,add_zero]
  rw [map_add,_root_.add_apply,h.2.2.2,mark_value,apply_column,hs.three hz.three,
    zero_smul,zero_add]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
