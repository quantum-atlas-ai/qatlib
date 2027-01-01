/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.WindowPulse.Table
public import Qatlib.Papers.QImagTime19.MainResults.WindowWork.Acquire

@[expose] public section

/-!
# Arithmetic for a local polar update with a separate small SVD call
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.WindowProgram

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep (Clustering)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence colors)
open Qatlib.Papers.QImagTime19.MainResults.LayerGrowth (width)
open Qatlib.Papers.QImagTime19.MainResults.LayerGeometry
open Qatlib.Papers.QImagTime19.MainResults.ReadoutCone
open Qatlib.Papers.QImagTime19.MainResults.ReadoutStep (factor factor_pos)
open Qatlib.Papers.QImagTime19.MainResults.LatticeKernel (mass mass_pos)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)

variable {N d m n k r w s b L : ℕ} {C v ε τ : ℝ}
  {p : Fin N ↪ (Fin d → ℤ)} {ψ : State (Bits N)}

variable [NeZero m] {F : Fin m → Finset (Fin N)}
    {H : Fin m → Matrix (Bits N) (Bits N) ℂ}

open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource.AssembleFit (product product_value product_work)
open Qatlib.Papers.QImagTime19.MainResults.WindowData (Space transition)
open Qatlib.Papers.QImagTime19.MainResults.WindowWork (domain matrixCost)
open Qatlib.Papers.QImagTime19.MainResults.CutContraction
  (Filters embedded filterTable tensor_unit embedded_support embedded_norm)
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport (tensor)

variable {S T : Finset (Fin N)} {a : Fin N → State Bool} {A : Filters F}
    {q l : ℕ} {β : ℝ}

variable {I : Type} [Fintype I]

/-- A dense product with a conjugate transpose. The negation of the
imaginary component is charged at every entry. -/
def rightStar (M K : Matrix I I ℂ) : Run (Matrix I I ℂ) :=
  (⟨Kᴴ, Fintype.card I ^ 2⟩ : Run (Matrix I I ℂ)).bind fun D => product M D

omit [NeZero m] in
theorem rightStar_value (M K : Matrix I I ℂ) : (rightStar M K).value = M * Kᴴ :=
  product_value _ _

/-- Cost per product on a space of dimension D. -/
def scalarCost (D : ℕ) := D^2 + 8*D^3

omit [NeZero m] in
theorem rightStar_work (M K : Matrix I I ℂ) :
    (rightStar M K).work = scalarCost (Fintype.card I) := by
  simp only [rightStar,Run.bind,product_work,scalarCost]

variable [DecidableEq I]

/-- One invocation of the exact singular vector primitive. Only the
arithmetic outside the primitive is included in the work field. -/
def solve (X : Matrix I I ℂ) :=
  let h := Matrix.exists_svd_sqrt_eigenvalues X
  rightStar h.choose_spec.choose.val h.choose.val

omit [NeZero m] in
theorem solve_work (X : Matrix I I ℂ) :
    (solve X).work = scalarCost (Fintype.card I) := rightStar_work _ _

omit [NeZero m] in
theorem solve_value (H ρ : Matrix I I ℂ) (τ : ℝ) :
    (solve (LocalSolver.cross H τ ρ)).value = (LocalSolver.gate H τ ρ).val :=
  rightStar_value _ _

omit [NeZero m] in
/-- On a containing domain, the supplied small filter block can be
used directly to prepare the local objective matrix. -/
theorem filter_block (A : Filters F) (τ : ℝ) (j : Fin m) (h : F j ⊆ T) :
    transition T (filterTable A τ) j =
      FilterScale.filterOp (LocalSolver.localTerm T (embedded A j)) τ := by
  have he := WindowData.transition_eq T A τ j
  rw [FilterWindow.restrict,ite_eq_left h,
    ← LocalSolver.recover (embedded_support A j) h,LocalFilter.filter_lift] at he
  have hh := congrArg (LocalSolver.domainBlock (splitSites T) (fun _ => false)) he
  rwa [LocalSolver.block_lift,LocalSolver.block_lift,eq_comm] at hh

end Qatlib.Papers.QImagTime19.MainResults.WindowProgram
