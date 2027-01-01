/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.TaylorData.Embedding
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Stability of the signed sums used by the cluster readout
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

open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.ClusterData (combine)

variable {I J : Type} [Fintype I] [DecidableEq I]

theorem triangle (X Y Z : Matrix I I ℂ) :
    traceDist X Z ≤ traceDist X Y + traceDist Y Z := by
  simp only [traceDist,RegisterAlignment.same_norm]
  have hh := Matrix.traceNorm_add_le (X-Y) (Y-Z)
  rwa [sub_add_sub_cancel] at hh

omit [DecidableEq I] in
private theorem summed {R : Finset J} {f : J → Matrix I I ℂ}
    (hf : ∀ j ∈ R, (f j).traceNorm ≤ δ) :
    (∑ j ∈ R, f j).traceNorm ≤ R.card*δ := by
  classical
  induction R using Finset.induction_on with
  | empty => simp [Matrix.traceNorm_zero]
  | @insert i R hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,add_comm _ δ]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add (hf _ (mem_insert_self _ _))
      (ih (fun j hj => hf j (mem_insert_of_mem hj))))

theorem combined (R : Finset J) (w : J → ℂ) (v z : J → Run (Matrix I I ℂ))
    (hw : ∀ j ∈ R, ‖w j‖ = 1) (hv : ∀ j ∈ R, traceDist (v j).value (z j).value ≤ δ) :
    traceDist (combine R w v).value (combine R w z).value ≤ R.card * δ := by
  simp only [combine,traceDist,RegisterAlignment.same_norm,←sum_sub_distrib,←smul_sub]
  apply summed
  intro j hj
  rw [Matrix.traceNorm_smul,hw j hj,one_mul]
  simpa only [traceDist,RegisterAlignment.same_norm] using hv j hj

theorem sign (B T : Finset (Fin m)) : ‖SupportSeries.sign B T‖ = 1 := by
  simp [SupportSeries.sign]

end Qatlib.Papers.QImagTime19.MainResults.TaylorData
