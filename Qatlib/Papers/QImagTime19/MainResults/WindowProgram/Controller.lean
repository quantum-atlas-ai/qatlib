/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.WindowProgram.Product

@[expose] public section

/-!
# A polar controller that consumes the product input and the original small filter blocks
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

/-- One supplied filter table is shared by all gate times. -/
def input (p : Fin N ↪ (Fin d → ℤ)) (T : Finset (Fin N)) (q w l : ℕ)
    (a : Fin N → State Bool) (K : Filters F) (t : ℕ) :=
  WindowWork.matrix a K t (WindowWork.region_contains p T q w l)

/-- The readout table generated from the product input. -/
def data (p : Fin N ↪ (Fin d → ℤ)) (T : ℕ → Finset (Fin N)) (q w l : ℕ)
    (a : Fin N → State Bool) (K : Filters F) : LocalSolver.Table T :=
  fun t => (input p (T t) q w l a K t).value

/-- Cross matrix for a single local pulse. -/
def objective (p : Fin N ↪ (Fin d → ℤ)) (T : Finset (Fin N)) (q w l : ℕ)
    (a : Fin N → State Bool) (K : Filters F) (t : ℕ) :=
  (input p T q w l a K t).bind fun ρ => rightStar ρ (transition T K (index m t))

/-- Exact local selection with one SVD on the pulse domain. -/
def pulse (p : Fin N ↪ (Fin d → ℤ)) (T : Finset (Fin N)) (q w l : ℕ)
    (a : Fin N → State Bool) (K : Filters F) (t : ℕ) :=
  (objective p T q w l a K t).bind solve

/-- The full-register map used solely to specify physical execution. -/
def controller (p : Fin N ↪ (Fin d → ℤ)) (v : ℝ) (q w l : ℕ)
    (a : Fin N → State Bool) (K : Filters F) (t : ℕ) :=
  let T := gates p F v t
  lift (splitSites T) (pulse p T q w l a K t).value

theorem objective_eq (h : F (index m L) ⊆ T) (A : Filters F) (τ : ℝ)
    (a : Fin N → State Bool) (p : Fin N ↪ (Fin d → ℤ)) (q w l : ℕ) :
    (objective p T q w l a (filterTable A τ) L).value =
      LocalSolver.cross (LocalSolver.localTerm T (embedded A (index m L))) τ
        (input p T q w l a (filterTable A τ) L).value := by
  simp only [objective,Run.bind,rightStar_value,filter_block A τ _ h,LocalSolver.cross]

theorem controller_eq (hv : 0 ≤ v) (A : Filters F) (τ : ℝ) (a : Fin N → State Bool)
    (p : Fin N ↪ (Fin d → ℤ)) (q w l : ℕ) :
    let T := gates p F v
    controller p v q w l a (filterTable A τ) =
      LocalSolver.gates T (LocalSolver.terms T (embedded A)) τ (data p T q w l a (filterTable A τ)) := by
  intro T
  funext t
  have h : F (index m t) ⊆ T t := subset_neighborhood p _ hv
  dsimp only [controller,pulse,Run.bind]
  rw [objective_eq h,solve_value]
  rfl

end Qatlib.Papers.QImagTime19.MainResults.WindowProgram
