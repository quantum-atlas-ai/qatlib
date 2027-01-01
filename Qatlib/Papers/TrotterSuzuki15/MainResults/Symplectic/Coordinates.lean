/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Global
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite coefficient coordinates for algebraic observables
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {g : Flow D}


/-- The ordinary finite-dimensional real coefficient space. -/
abbrev Vector (J : Type) := J → ℝ

/-- The operator represented by a vector of coefficients, with no
operator norm on the algebraic endomorphisms of the domain. -/
def decode (H : J → Operator D) : Vector J →ₗ[ℝ] Operator D where
  toFun x := ∑ i, x i • H i
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

/-- The defining finite operator sum. -/
theorem decode_apply (H : J → Operator D) (x : Vector J) : decode H x = ∑ i, x i • H i := rfl

/-- Every decoded observable belongs to the finite Lie span. -/
theorem decode_mem (H : J → Operator D) (x : Vector J) : decode H x ∈ hull H :=
  (hull H).sum_mem fun i _ => (hull H).smul_mem _ (hull_mem H i)

/-- Every operator in the span is represented by real coefficients.
No independence of the chosen finite family is required. -/
theorem represented {A : Operator D} (ha : A ∈ hull H) : ∃ v, decode H v = A :=
  (Submodule.mem_span_range_iff_exists_fun ℝ).mp ha

/-- Coordinate vectors pick out the selected generators. -/
theorem decode_single [DecidableEq J] (H : J → Operator D) (i : J) :
    decode H (Pi.single i 1) = H i := by
  simp [decode_apply,Pi.single_apply]

/-- A real finite matrix encoded by its columns as a continuous
linear map on the coefficient space. -/
def columns (Y : J → Vector J) : Vector J →L[ℝ] Vector J :=
  ∑ i, (ContinuousLinearMap.proj i : Vector J →L[ℝ] ℝ).smulRight (Y i)

/-- Multiplication by the finite coefficient matrix. -/
theorem columns_apply (Y : J → Vector J) (v : Vector J) :
    columns Y v = ∑ i, v i • Y i := by
  simp only [columns,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]

/-- Real commutator closure gives a matrix for the infinitesimal
action of the pulse on coefficients. -/
theorem generator_matrix (h : Stable g H) :
    ∃ A : Vector J →L[ℝ] Vector J, ∀ x, decode H (A x) = ad g.gen (decode H x) := by
  choose Y hy using fun i => represented (h.closed i)
  refine ⟨columns Y,fun x => ?_⟩
  rw [columns_apply,map_sum,decode_apply H x,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,hy i]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
