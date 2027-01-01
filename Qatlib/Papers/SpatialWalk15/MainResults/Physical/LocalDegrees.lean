/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Powers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recovering the actual local degree from the first rooted test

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

omit [DecidableEq V] in
/-- The row sum of adjacency is the vertex degree. -/
theorem adjacency_row (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    ∑ j, G.adjMatrix ℝ i j = valence G i := by
  have he := SimpleGraph.adjMatrix_mulVec_apply (α := ℝ) G i (fun _ => 1)
  simpa [mulVec,dotProduct,valence_eq] using he

/-- Centering subtracts (n−1)p from each row sum. -/
theorem row_one (p : unitInterval) (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    rowSum p G i 1 = valence G i - scale (Fintype.card V) p + p := by
  have he : ∀ j : V, (if i = j then (0:ℝ) else p) =
      (p:ℝ) - if i = j then (p:ℝ) else 0 := by
    intro j
    split <;> ring
  simp only [rowSum,pow_one,mulVec,dotProduct,centered,Matrix.of_apply,mul_one,
    noise_entry p G,he,Finset.sum_sub_distrib,adjacency_row,Fintype.sum_ite_eq,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,scale]
  ring

/-- One simultaneous event controls all degree errors, including the
difference between np and the true expected degree. -/
theorem Typical.degree_bound (h : Typical p (depth (Fintype.card V)) G)
    (hk : 0 < depth (Fintype.card V)) (hd : 0 < scale (Fintype.card V) p) (i : V) :
    |valence G i - scale (Fintype.card V) p| ≤
      radius (Fintype.card V) p * scale (Fintype.card V) p := by
  have hv : (0:ℝ) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty V from ⟨i⟩))
  have ht := h.2 i 1 (by decide) hk
  rw [row_one,pow_one,abs_le] at ht
  have he : 1/(Fintype.card V:ℝ)*scale (Fintype.card V) p = (p:ℝ) := by
    rw [scale,← mul_assoc,div_mul_cancel₀ _ hv.ne',one_mul]
  rw [radius,spread,add_mul,div_mul_cancel₀ _ hd.ne',he,abs_le]
  constructor <;> linarith [p.2.1]

/-- The square of the local outgoing norm uses the actual degree. -/
theorem outgoing (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (d : ℝ) :
    ‖op (scaledGraph G d) (ket i)‖^2 = valence G i/d^2 := by
  rw [scaledGraph,map_smul,_root_.smul_apply,scale_norm,mul_pow,sq_abs,inv_pow,
    column_square,valence_eq,div_eq_inv_mul]

/-- The diagonal of the squared matrix agrees with this norm squared. -/
theorem return_two (hh : H.IsHermitian) (x : EuclideanSpace ℂ V) :
    ⟪x,op (H^2) x⟫_ℂ = ((‖op H x‖^2:ℝ):ℂ) := by
  rw [sq H,map_mul]
  change ⟪x,op H (op H x)⟫_ℂ = _
  rw [← test_hermitian hh,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
