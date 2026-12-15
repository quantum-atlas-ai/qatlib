/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.InteractionEvo.SegmentProduct.SegmentProductPerturbation
public import Qatlib.Concepts.Dynamics.Evolution.TimeEvolution.TimeOrderedEvolution

@[expose] public section

/-!
# Accumulation of segment error in qHOP

[AnFangLin2022QHop], Eqs. (40)–(41), bounds the error of a time-ordered
product of projected segments. Here each projected segment is given as a
contraction with a uniform local approximation error. The exact propagator is
the ordered evolution for a continuous finite-dimensional Hermitian
Hamiltonian. The local approximation, block encoding, and probability of the
ancilla projections are separate obligations.
-/

set_option autoImplicit false

namespace Qatlib.Papers.QHop21.SegmentError

open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open scoped BigOperators Matrix.Norms.L2Operator

/-- Compose the first `segments` matrices in chronological order, with the earliest
matrix acting first. -/
def chronologicalProduct {I : Type} [Fintype I] [DecidableEq I]
    (segment : ℕ → Matrix I I ℂ) (segments : ℕ) : Matrix I I ℂ :=
  ((List.range segments).map (fun j => segment (segments - 1 - j))).prod

/-- Adding the last segment places its matrix on the left of the existing product. -/
private theorem chronological_product_succ {I : Type} [Fintype I] [DecidableEq I]
    (segment : ℕ → Matrix I I ℂ) (segments : ℕ) :
    chronologicalProduct segment (segments + 1) =
      segment segments * chronologicalProduct segment segments := by
  unfold chronologicalProduct
  rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
  simp only [Nat.add_sub_cancel, Nat.sub_zero]
  have horder : (fun j => segment (segments - j)) ∘ Nat.succ =
      fun j => segment (segments - 1 - j) := by
    funext j
    simp only [Function.comp_apply]
    congr 1
    omega
  rw [horder]

/-- The ordered product of the exact equal-step propagators is the full propagator. -/
private theorem exact_segment_product {I : Type} [Fintype I] [DecidableEq I]
    (A : ℝ → Matrix I I ℂ) (hA : Continuous A) (step : ℝ) (segments : ℕ) :
    chronologicalProduct (fun j => orderedEvolution A (j * step) ((j + 1) * step)) segments =
      orderedEvolution A 0 (segments * step) := by
  induction segments with
  | zero => simp [chronologicalProduct]
  | succ segments ih =>
    rw [chronological_product_succ, ih, Nat.cast_succ]
    exact orderedEvolution_cocycle A hA 0 (segments * step) ((segments + 1) * step)

/-- The error of the chronological product is bounded by the number of segments
times the uniform local error when every approximate segment is a contraction. -/
theorem projected_segment_error_le {I : Type} [Fintype I] [DecidableEq I]
    (H : ℝ → Matrix I I ℂ) (hH : Continuous H) (hHerm : ∀ t, (H t).IsHermitian)
    (W : ℕ → Matrix I I ℂ) (step δ : ℝ) (segments : ℕ)
    (hW : ∀ j < segments, ‖W j‖ ≤ 1)
    (hlocal : ∀ j < segments,
      ‖W j - orderedEvolution (fun t => Complex.I • H t) (j * step) ((j + 1) * step)‖ ≤ δ) :
    ‖chronologicalProduct W segments -
      orderedEvolution (fun t => Complex.I • H t) 0 (segments * step)‖ ≤ segments * δ := by
  let A : ℝ → Matrix I I ℂ := fun t => Complex.I • H t
  let U : ℕ → Matrix I I ℂ := fun j => orderedEvolution A (j * step) ((j + 1) * step)
  have hA : Continuous A := by
    dsimp [A]
    fun_prop
  have hU (j : ℕ) : ‖U j‖ ≤ 1 :=
    Qatlib.Foundations.OperatorErrors.OperatorError.l2_norm_unitary_le_one
      (ordered_evolution_hermitian_unitary I H hH hHerm (j * step) ((j + 1) * step))
  change ‖chronologicalProduct W segments - orderedEvolution A 0 (segments * step)‖ ≤
    segments * δ
  rw [← exact_segment_product A hA step segments]
  unfold chronologicalProduct
  refine (Qatlib.Concepts.InteractionEvo.SegmentProduct.segment_product_perturbation_contraction_sum
    I (fun j => W (segments - 1 - j)) (fun j => U (segments - 1 - j)) segments
    (fun j hj => hW _ (by omega)) (fun j _ => hU _)).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range segments, δ :=
      Finset.sum_le_sum fun j hj => hlocal _ (by have := Finset.mem_range.mp hj; omega)
    _ = _ := by simp

end Qatlib.Papers.QHop21.SegmentError
