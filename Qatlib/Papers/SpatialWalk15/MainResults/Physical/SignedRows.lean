/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ForestEvents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Signed degree fluctuations summed over a neighbor set

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory
open SimpleGraph hiding degree
open scoped Classical
namespace Forest
open Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k v w u z : V}
variable {G A : SimpleGraph V} {r n m R L : ℕ} {p : unitInterval}
variable {a b c d ε δ η σ : ℝ}
open Sparse (degree degree_pos small small_pos small_pow small_limit window)


omit [DecidableEq V] in
/-- Each adjacency row has exactly the actual degree as its support size. -/
theorem neighbor_count (G : SimpleGraph V) (i : V) :
    ((G.neighborFinset i).card:ℝ) = valence G i := by
  rw [card_neighborFinset_eq_degree,valence_eq]

/-- Sum of the first centered row coordinates. -/
theorem sum_row_one (p : unitInterval) (G : SimpleGraph V) :
    ∑ i, rowSum p G i 1 = totalNoise p G := by
  simp only [rowSum,pow_one,mulVec,dotProduct,centered,Matrix.of_apply,mul_one,totalNoise]

/-- Centering in the second power isolates the signed neighbor sum. -/
theorem row_two (p : unitInterval) (G : SimpleGraph V) (i : V) :
    rowSum p G i 2 = (∑ j ∈ G.neighborFinset i, rowSum p G j 1) -
      ((p:ℝ)*totalNoise p G - p*rowSum p G i 1) := by
  let x := fun j => rowSum p G j 1
  have he : rowSum p G i 2 = (centered p G *ᵥ x) i := by
    simp only [rowSum,sq,← Matrix.mulVec_mulVec,x,pow_one]
  rw [he,← sum_row_one,← adjMatrix_mulVec_apply]
  change (centered p G *ᵥ x) i = (G.adjMatrix ℝ *ᵥ x) i -
    ((p:ℝ)*(∑ j, x j) - p*x i)
  have hv (j : V) : centered p G i j * x j =
      G.adjMatrix ℝ i j * x j - ((p:ℝ)*x j - if i=j then (p:ℝ)*x j else 0) := by
    rw [centered,Matrix.of_apply,noise_entry]
    split <;> ring
  simp only [mulVec,dotProduct,hv,Finset.sum_sub_distrib,← Finset.mul_sum,Fintype.sum_ite_eq]

/-- Conversion from the centered row to the physical difference D−np. -/
theorem signed_neighbors (p : unitInterval) (G : SimpleGraph V) (i : V) :
    ∑ j ∈ G.neighborFinset i, (valence G j - scale (Fintype.card V) p) =
      rowSum p G i 2 + (p:ℝ)*totalNoise p G -
        (p:ℝ)*rowSum p G i 1 - (p:ℝ)*valence G i := by
  have he := row_two p G i
  have hv : (∑ j ∈ G.neighborFinset i, rowSum p G j 1) =
      (∑ j ∈ G.neighborFinset i, (valence G j - scale (Fintype.card V) p)) +
      valence G i * p := by
    simp_rw [row_one]
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,neighbor_count]
  rw [hv] at he
  linarith

/-- The drift estimate supplies the small global mean needed in the
neighbor sum. -/
theorem signed_mean (h : Tested p G) (hn : 0 < Fintype.card V)
    (hd : 0 < scale (Fintype.card V) p) :
    |(p:ℝ)*totalNoise p G| ≤ ρ (Fintype.card V)*spread (Fintype.card V) p *
      scale (Fintype.card V) p ^ 2 := by
  have hu := h.2
  rw [drift_eq,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_pos (by positivity : (0:ℝ)<(Fintype.card V:ℝ)*scale (Fintype.card V) p),
    div_le_iff₀ (by positivity)] at hu
  rw [abs_mul,abs_of_nonneg p.2.1]
  refine (mul_le_mul_of_nonneg_left hu p.2.1).trans_eq ?_
  unfold scale
  ring

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
