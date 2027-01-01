/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.PolynomialPath.Trace
public import Qatlib.Papers.QImagTime19.MainResults.ClusterData.Acquire

@[expose] public section

/-!
# Transfer local block errors to active filter matrices on any containing register
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.TaylorData

open Matrix Finset LocalSupport LocalFilter FilterScale LatticeSupport
open scoped ComplexConjugate Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.CutContraction
  (Filters embedded filterTable tensor_unit embedded_support embedded_norm)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport (tensor)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)
open Qatlib.Papers.QImagTime19.MainResults.SupportSearch (clusters depth)
open Qatlib.Papers.QImagTime19.MainResults.ClusterData (mask sites part acquire)
open Qatlib.Papers.QImagTime19.MainResults.PolynomialPath (path selected Regular)
open Qatlib.Papers.QImagTime19.MainResults.WindowData (Space transition transitions)

variable {N m n k r q l L b h : ℕ} {S T : Finset (Fin N)} {B : Finset (Fin m)}
    {F : Fin m → Finset (Fin N)} {A K : Filters F} {a : Fin N → State Bool} {β τ δ : ℝ}

theorem difference (S : Finset (Fin N)) (X Y : Matrix (Space S) (Space S) ℂ) :
    lift (splitSites S) X - lift (splitSites S) Y = lift (splitSites S) (X-Y) := by
  ext i j
  simp only [Matrix.sub_apply,lift,of_apply]
  split <;> simp

/-- A local approximation for the small exponential block suffices on
the original full register. -/
theorem full (hK : ∀ j, ‖filterTable A τ j - K j‖ ≤ δ) (j : Fin m) :
    ‖filterOp (embedded A j) τ - embedded K j‖ ≤ δ := by
  rw [CutContraction.embedded_filter]
  change ‖lift (splitSites (F j)) _ - lift (splitSites (F j)) _‖ ≤ _
  rw [difference]
  exact (LocalSolver.lift_norm _ _).trans (hK j)

/-- The same error bound holds on every larger pulse domain. -/
theorem enlarged (hK : ∀ j, ‖filterTable A τ j - K j‖ ≤ δ) {j : Fin m} (hj : F j ⊆ T) :
    ‖transition T (filterTable A τ) j - transition T K j‖ ≤ δ := by
  let U := transition T (filterTable A τ) j - transition T K j
  have h := LocalSolver.block_norm (splitSites T) (fun _ => false) (lift (splitSites T) U)
  rw [LocalSolver.block_lift] at h
  refine h.trans ?_
  unfold U
  rw [←difference,transition,transition,dite_eq_left hj,dite_eq_left hj,
    WindowData.place_eq,WindowData.place_eq,difference]
  exact (LocalSolver.lift_norm _ _).trans (hK j)

variable [NeZero m]

/-- The actual small-register transition table lifts to the selected
full-register word, also when some terms are omitted. -/
theorem lifted (K : Filters F) (S : Finset (Fin N)) (B : Finset (Fin m)) (t : ℕ) :
    selected (embedded K) B t =
      lift (splitSites (sites F S B)) (transitions (sites F S B) (mask K B) t) := by
  let j := index m t
  change (if j ∈ B then embedded K j else 1) =
    lift _ (transition _ (mask K B) j)
  by_cases he : j ∈ B
  · have hu : F j ⊆ sites F S B := fun _ hx =>
      mem_union_right _ (mem_biUnion.mpr ⟨j,he,hx⟩)
    rw [ite_eq_left he,transition,dite_eq_left hu,WindowData.place_eq,mask,ite_eq_left he]
    rfl
  rw [ite_eq_right he,transition]
  split
  · rw [WindowData.place_eq,mask,ite_eq_right he,lift_one]
  rw [lift_one]

end Qatlib.Papers.QImagTime19.MainResults.TaylorData
