/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ClusterReadout.Labels

@[expose] public section

/-!
# Assemble an approximate Hermitian marginal from signed small-support trajectories
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.ClusterReadout

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion (Weak)
open Qatlib.Papers.QImagTime19.MainResults.FilterSupport (Op mean overlap)
open Qatlib.Papers.QImagTime19.MainResults.FilterWord
  (supports updates perturb order path keep not_update)
open Qatlib.Papers.QImagTime19.MainResults.FilterWindow (terms path_eq)
open Qatlib.Papers.QImagTime19.MainResults.CutContraction (schedule)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)
open Qatlib.Papers.QImagTime19.MainResults.SupportResponse (select profile)
open Qatlib.Papers.QImagTime19.MainResults.SupportSearch (clusters touching links)
open Qatlib.Papers.QImagTime19.MainResults.SupportSeries (coeff)

variable {N m n k r q l L : ℕ} {S T : Finset (Fin N)}
  {F : Fin m → Finset (Fin N)} {B : Finset (Fin m)}
  {A : Op N} {ψ : State (Bits N)} {τ β : ℝ} {H : Fin m → Op N}

variable [NeZero m]

/-- Evaluate the same truncated support series for every matrix entry.
Its output can have negative eigenvalues and needs no positivity promise. -/
def estimate (S : Finset (Fin N)) (H : Fin m → Op N)
    (τ : ℝ) (ψ : State (Bits N)) (L : ℕ) (R : Finset (Finset (Fin m))) :=
  ∑ B ∈ R, ∑ T ∈ B.powerset, SupportSeries.sign B T •
    marginal S (trotterSeq (restrict H T) τ ψ L)

omit [NeZero m] in
theorem hermitian (S : Finset (Fin N)) (ψ : State (Bits N)) :
    (marginal S ψ).IsHermitian := by
  rw [marginal_eq]
  exact Matrix.isHermitian_mul_conjTranspose_self _

theorem estimate_hermitian (S : Finset (Fin N)) (H : Fin m → Op N)
    (τ : ℝ) (ψ : State (Bits N)) (L : ℕ) (R : Finset (Finset (Fin m))) :
    (estimate S H τ ψ L R).IsHermitian := by
  rw [estimate,Matrix.IsHermitian,Matrix.conjTranspose_sum]
  refine sum_congr rfl fun B _ => ?_
  rw [Matrix.conjTranspose_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [Matrix.conjTranspose_smul,(hermitian S _).eq]
  simp [SupportSeries.sign]

omit [NeZero m] in
theorem expectation (S : Finset (Fin N)) (X : Matrix (S → Bool) (S → Bool) ℂ)
    (ψ : State (Bits N)) :
    (X * marginal S ψ).trace = mean ψ (lift (splitSites S) X) := by
  rw [marginal_eq]
  exact FilterIdentity.test ((splitSites S).trans (Equiv.prodComm _ _)) X ψ

theorem estimate_test (S : Finset (Fin N)) (H : Fin m → Op N)
    (τ : ℝ) (ψ : State (Bits N)) (L : ℕ) (R : Finset (Finset (Fin m)))
    (X : Matrix (S → Bool) (S → Bool) ℂ) :
    (X * estimate S H τ ψ L R).trace =
      ∑ B ∈ R, coeff (fun T =>
        mean (trotterSeq (restrict H T) τ ψ L) (lift (splitSites S) X)) B := by
  simp only [estimate,Matrix.mul_sum,Matrix.trace_sum,Matrix.mul_smul,Matrix.trace_smul,
    smul_eq_mul,expectation,coeff]

end Qatlib.Papers.QImagTime19.MainResults.ClusterReadout
