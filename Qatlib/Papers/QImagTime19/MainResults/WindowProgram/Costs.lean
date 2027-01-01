/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.WindowProgram.Controller
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Bound the arithmetic outside matrix exponential and singular vector calls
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

/-- Inclusive charge for both dense products and the input data path.
One local SVD and the initial family of small exponentials are separate. -/
def pulseCost (q w d l n r : ℕ) :=
  matrixCost (domain q w d l) q n r + scalarCost (2^q) + scalarCost (2^q)

theorem pulse_work (he : ∀ i, (F i).Nonempty) (hr : Incidence F r) (hL : L ≤ n*m)
    (p : Fin N ↪ (Fin d → ℤ)) (K : Filters F) (a : Fin N → State Bool)
    (hq : T.card ≤ q) (w l : ℕ) :
    (pulse p T q w l a K L).work ≤ pulseCost q w d l n r := by
  have hm := (WindowWork.matrix_work he hr hL a K
    (WindowWork.region_contains p T q w l)).trans
    (WindowWork.matrix_mono (WindowWork.region_size hq p w l) hq n r)
  have hs : scalarCost (Fintype.card (Space T)) ≤ scalarCost (2^q) := by
    rw [WindowWork.count]
    unfold scalarCost
    gcongr
  simp only [pulse,objective,input,Run.bind,solve_work,rightStar_work,pulseCost]
  exact Nat.add_le_add (Nat.add_le_add hm hs) hs

/-- Total arithmetic on the classical data before synthesis. -/
def work (p : Fin N ↪ (Fin d → ℤ)) (v : ℝ) (q w l : ℕ)
    (a : Fin N → State Bool) (K : Filters F) (L : ℕ) :=
  ∑ t ∈ range L, (pulse p (gates p F v t) q w l a K t).work

/-- Every pulse asks for one SVD, with the same uniform upper bound
on the dimension of the matrix sent to the primitive. -/
theorem work_le (he : ∀ i, (F i).Nonempty) (hr : Incidence F r)
    (K : Filters F) (a : Fin N → State Bool)
    (hq : ∀ t < n*m, (gates p F v t).card ≤ q) (w l : ℕ) :
    work p v q w l a K (n*m) ≤ n*m * pulseCost q w d l n r ∧
      ∀ t < n*m, Fintype.card (Space (gates p F v t)) ≤ 2^q := by
  constructor
  · calc
      _ ≤ ∑ _t ∈ range (n*m), pulseCost q w d l n r := by
        refine sum_le_sum fun t ht => ?_
        exact pulse_work he hr (mem_range.mp ht).le p K a (hq t (mem_range.mp ht)) w l
      _ = _ := by simp
  · intro t h
    rw [WindowWork.count]
    exact Nat.pow_le_pow_right (by decide) (hq t h)

end Qatlib.Papers.QImagTime19.MainResults.WindowProgram
