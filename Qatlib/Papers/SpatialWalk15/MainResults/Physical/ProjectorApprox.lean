/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Nearest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Principal levels near a rank-one projector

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

/-- Operator norm estimate used to test Lemma 2 on a concrete matrix. -/
def NearProjector (H : Matrix V V ℂ) (s : EuclideanSpace ℂ V) (b : ℝ) :=
  H.IsHermitian ∧ ‖s‖ = 1 ∧ 0 ≤ b ∧
    ∀ x, ‖op H x - ⟪s,x⟫_ℂ • s‖ ≤ b*‖x‖

/-- The trial vector s locates an actual eigenvalue near one. -/
theorem NearProjector.lower [Nonempty V] (h : NearProjector H s b)
    (hv : Principal H v a) : 1-b ≤ a := by
  have ht : ‖op (shifted H 1) s‖ ≤ b := by
    have he := h.2.2.2 s
    rw [unit_inner h.2.1,one_smul,h.2.1,mul_one] at he
    rwa [shifted_eval,Complex.ofReal_one,one_smul]
  obtain ⟨i,hi⟩ := nearest h.1 h.2.1 ht
  have hm := hv.2.2.2 _ _ (h.1.eigenvectorBasis.orthonormal.norm_eq_one i)
    (basis_level h.1 i)
  linarith [(abs_le.mp hi).1]

/-- For a unit eigenvector the absolute eigenvalue agrees with its
uniform overlap to within the operator error. -/
theorem NearProjector.match_level (h : NearProjector H s b)
    (hv : Principal H v a) : |(|a|) - ‖⟪s,v⟫_ℂ‖| ≤ b := by
  have he := (abs_norm_sub_norm_le _ _).trans (h.2.2.2 v)
  rwa [hv.2.2.1,scale_norm,hv.2.1,norm_smul,h.2.1,mul_one,mul_one,mul_one] at he

/-- The principal value is close to one, and the amplitude overlap
itself is at least 1−2b. -/
theorem NearProjector.overlap [Nonempty V] (h : NearProjector H s b)
    (hv : Principal H v a) :
    |a-1| ≤ b ∧ 1-2*b ≤ ‖⟪s,v⟫_ℂ‖ ∧ ‖⟪s,v⟫_ℂ‖ ≤ 1 := by
  have he := norm_inner_le_norm (𝕜 := ℂ) s v
  rw [h.2.1,hv.2.1,one_mul] at he
  have hd := (abs_le.mp (h.match_level hv)).2
  have hl := h.lower hv
  refine ⟨abs_le.mpr ⟨by linarith,by linarith [le_abs_self a]⟩,?_,he⟩
  linarith [le_abs_self a]

/-- Multiplying the top eigenvector by a phase leaves its eigenvalue
and the comparison with the other eigenvalues unchanged. -/
theorem Principal.phase {q : ℂ} (h : Principal H v a) (hq : ‖q‖ = 1) :
    Principal H (q • v) a := by
  refine ⟨h.1,by rw [norm_smul,hq,h.2.1,one_mul],?_,h.2.2.2⟩
  rw [map_smul,h.2.2.1,smul_comm]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
