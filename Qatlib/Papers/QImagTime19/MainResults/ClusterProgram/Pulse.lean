/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ClusterProgram.Solver
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# A finite-precision pulse from signed support data and a local solver
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.ClusterProgram

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.CutContraction
  (Filters embedded filterTable tensor_unit embedded_support embedded_norm)
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport (tensor)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.WindowData (Space transition)
open Qatlib.Papers.QImagTime19.MainResults.WindowProgram (rightStar scalarCost)
open Qatlib.Papers.QImagTime19.MainResults.ClusterData (acquire cost)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)
open Qatlib.Papers.QImagTime19.MainResults.ReadoutCone (gates)
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep (Clustering)
open Qatlib.Papers.QImagTime19.MainResults.PulseTolerance (Near)

variable {N d m n k r q l L : ℕ} {S T : Finset (Fin N)}
    {F : Fin m → Finset (Fin N)} {p : Fin N ↪ (Fin d → ℤ)}
    {a : Fin N → State Bool} {A : Filters F} {τ β C v ε : ℝ}

variable [NeZero m] {s : Solver N} {h : ℕ}

/-- Reconstruct the marginal and form one cross matrix with the small
filter placed on the same physical domain. -/
def objective (T : Finset (Fin N)) (q k r l : ℕ) (a : Fin N → State Bool)
    (K : Filters F) (t : ℕ) :=
  (acquire T q k r l a K t).bind fun ρ => rightStar ρ (transition T K (index m t))

/-- Prepare the local unitary and record all scalar work. -/
def pulse (s : Solver N) (T : Finset (Fin N)) (q k r l : ℕ) (a : Fin N → State Bool)
    (K : Filters F) (t : ℕ) :=
  (objective T q k r l a K t).bind fun X => s T X l

/-- Embed the selected gates for the execution specification. -/
def controller (s : Solver N) (p : Fin N ↪ (Fin d → ℤ)) (v : ℝ) (q k r l : ℕ)
    (a : Fin N → State Bool) (K : Filters F) (t : ℕ) :=
  let T := gates p F v t
  lift (splitSites T) (pulse s T q k r l a K t).value.val

theorem supported (s : Solver N) (p : Fin N ↪ (Fin d → ℤ)) (v : ℝ) (q k r l : ℕ)
    (a : Fin N → State Bool) (K : Filters F) (t : ℕ) :
    LocalUnitary (splitSites (gates p F v t)) (controller s p v q k r l a K t) ∧
      controller s p v q k r l a K t ∈ Matrix.unitaryGroup (Bits N) ℂ := by
  let U := (pulse s (gates p F v t) q k r l a K t).value
  exact ⟨⟨_,U.property,rfl⟩,lift_unitary _ U.property⟩

theorem objective_eq (hs : F (index m L) ⊆ T) (A : Filters F) (τ : ℝ)
    (a : Fin N → State Bool) (q k r l : ℕ) :
    (objective T q k r l a (filterTable A τ) L).value =
      LocalSolver.cross (LocalSolver.localTerm T (embedded A (index m L))) τ
        (acquire T q k r l a (filterTable A τ) L).value := by
  simp only [objective,Run.bind,WindowProgram.rightStar_value,
    WindowProgram.filter_block A τ _ hs,LocalSolver.cross]

/-- One pulse consumes one readout, a right adjoint product and a solve. -/
theorem pulse_work (he : ∀ i, (F i).Nonempty) (hF : Incidence F r) (hf : ∀ i, (F i).card ≤ k)
    (hL : L ≤ n*m) (hq : T.card ≤ q) (a : Fin N → State Bool) (K : Filters F)
    (hs : Charge s q l h) :
    (pulse s T q k r l a K L).work ≤ cost q k l n r + scalarCost (2^q) + h := by
  rw [pulse,Run.bind]
  refine Nat.add_le_add ?_ (hs T hq _)
  simp only [objective,Run.bind,WindowProgram.rightStar_work,WindowWork.count]
  refine Nat.add_le_add (ClusterData.work he hF hf hL hq a K l) ?_
  unfold scalarCost
  gcongr

end Qatlib.Papers.QImagTime19.MainResults.ClusterProgram
