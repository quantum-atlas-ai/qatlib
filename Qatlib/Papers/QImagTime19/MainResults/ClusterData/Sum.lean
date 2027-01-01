/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ClusterData.Mask

@[expose] public section

/-!
# Arithmetic of the signed sums over selected physical subsets
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.ClusterData

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.CutContraction
  (Filters embedded filterTable tensor_unit embedded_support embedded_norm)
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport (tensor)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)
open Qatlib.Papers.QImagTime19.MainResults.SupportSearch (clusters depth)
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.WindowData (Space)
open Qatlib.Papers.QImagTime19.MainResults.WindowWork (matrix matrixCost)

variable {N m n k r q l L : ℕ} {S T : Finset (Fin N)}
  {F : Fin m → Finset (Fin N)} {B : Finset (Fin m)}
  {a : Fin N → State Bool} {τ β : ℝ} {A : Filters F}

variable {I J : Type} [Fintype I] {R : Finset J} {b : ℕ}

/-- Evaluate each subproblem once, scale and accumulate its output.
The weight is supplied, so a Boolean sign can be read by a parity test. -/
def combine (R : Finset J) (w : J → ℂ) (v : J → Run (Matrix I I ℂ)) :
    Run (Matrix I I ℂ) :=
  ⟨∑ i ∈ R, w i • (v i).value, ∑ i ∈ R, ((v i).work + 8*(Fintype.card I)^2)⟩

theorem combine_work (w : J → ℂ) (v : J → Run (Matrix I I ℂ))
    (hv : ∀ i ∈ R, (v i).work ≤ b) :
    (combine R w v).work ≤ R.card * (b + 8*(Fintype.card I)^2) := by
  calc
    _ ≤ ∑ _i ∈ R, (b + 8*(Fintype.card I)^2) :=
      sum_le_sum fun i hi => Nat.add_le_add_right (hv i hi) _
    _ = _ := by simp

variable [NeZero m]

/-- A single subproblem. The vector index only runs over sites
belonging to the readout or to the currently selected terms. -/
def part (S : Finset (Fin N)) (a : Fin N → State Bool) (K : Filters F) (L : ℕ)
    (B : Finset (Fin m)) :=
  matrix a (mask K B) L (observed F S B)

/-- Signed sum for a single candidate support. -/
def difference (S : Finset (Fin N)) (a : Fin N → State Bool) (K : Filters F) (L : ℕ)
    (B : Finset (Fin m)) :=
  combine B.powerset (SupportSeries.sign B) (part S a K L)

/-- The complete matrix, with the same candidate list for every entry. -/
def acquire (S : Finset (Fin N)) (q k r l : ℕ) (a : Fin N → State Bool) (K : Filters F)
    (L : ℕ) :=
  combine (clusters F S q k r l) (fun _ => 1) (difference S a K L)

theorem part_value (S : Finset (Fin N)) (ha : ∀ i, ‖a i‖ = 1) (A : Filters F)
    (τ : ℝ) (L : ℕ) (B : Finset (Fin m)) :
    (part S a (filterTable A τ) L B).value =
      marginal S (trotterSeq (ClusterReadout.restrict (embedded A) B) τ (tensor a) L) := by
  rw [part,mask_eq,WindowWork.matrix_value ha,embedded_eq]

theorem acquire_value (S : Finset (Fin N)) (q k r l : ℕ) (ha : ∀ i, ‖a i‖ = 1)
    (A : Filters F) (τ : ℝ) (L : ℕ) :
    (acquire S q k r l a (filterTable A τ) L).value =
      ClusterReadout.estimate S (embedded A) τ (tensor a) L (clusters F S q k r l) := by
  simp only [acquire,difference,combine,one_smul,part_value _ ha,ClusterReadout.estimate]

end Qatlib.Papers.QImagTime19.MainResults.ClusterData
