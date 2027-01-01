/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Touched
public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Finite

@[expose] public section

/-!
# Packing with variable gate counts and arbitrary workspaces

Work qubits, gate locations, local matrices and lengths may all depend
on the input. Removing unused wires and padding with identities reduces
the count to the fixed-length argument.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.GateBound

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {n m g : ℕ} {W : Type} [Fintype W] [DecidableEq W]

open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.PureStateMath.BornBridge

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- A harmless two-qubit identity on the first two available work lines. -/
def idle (W : Type) {k : ℕ} (hk : 0 < k) : Step W (Fin (2*k)) where
  p := .inr ⟨0,by omega⟩
  q := .inr ⟨1,by omega⟩
  diff := by simp
  gate := 1
  legal := one_mem _

theorem idle_place {k : ℕ} (hk : 0 < k) : (idle W hk).place = 1 := by
  rw [Step.place]
  change Matrix.reindex _ _ ((1 : Local) ⊗ₖ (1 : Matrix _ _ ℂ)) = _
  rw [Matrix.one_kronecker_one]
  exact map_one (Matrix.reindexAlgEquiv ℂ ℂ (idle W hk).chart.symm)

theorem append_idle {k : ℕ} (hk : 0 < k) (u : Program W (Fin (2*k)) m) (d : ℕ) :
    ∃ v : Program W (Fin (2*k)) (m+d), matrix v = matrix u := by
  induction d with
  | zero => exact ⟨u,rfl⟩
  | succ d ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨Fin.cons (idle W hk) v,?_⟩
    simp only [matrix,Fin.cons_zero,Fin.cons_succ,idle_place,Matrix.one_mul,hv]

theorem canonical {k : ℕ} (u : Program W A g) (hg : g ≤ k) :
    ∃ v : Program W (Fin (2*k)) k, (realize u).map = (realize v).map := by
  obtain ⟨v,hv⟩ := compact u hg
  by_cases hk : 0 < k
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hg
    have hx : ∃ w : Program W (Fin (2*k)) k, matrix w = matrix v := by
      have hs := append_idle hk v d
      exact (congrArg (fun l => ∃ w : Program W (Fin (2*k)) l, matrix w = matrix v) hd).mpr hs
    obtain ⟨w,hw⟩ := hx
    refine ⟨w,hv.trans ?_⟩
    change Circuit.discard (clean v) = Circuit.discard (clean w)
    rw [clean,clean,hw]
  · have he : g = k := by omega
    subst g
    exact ⟨v,hv⟩

/-- Existence of ordinary circuits with the indicated gate budget is
expressed with no a priori restriction on the finite work-register size. -/
def Fits (f : Table n) (k : ℕ) : Prop :=
  ∃ a g : ℕ, g ≤ k ∧ ∃ u : Program (Sites n) (Fin a) g,
    finiteDiamondNorm ((realize u).map - target f) ≤ ENNReal.ofReal (accuracy n)

/-- Finite quantitative obstruction to Eq. (8). If every input table
fits a budget, that budget is at least 2ⁿ/(548+66n). -/
theorem table_lower {k : ℕ} (h : ∀ f : Table n, Fits f k) :
    2^n ≤ (548+66*n)*k := by
  have hs (f : Table n) : ∃ v : Program (Sites n) (Fin (2*k)) k,
      finiteDiamondNorm ((realize v).map - target f) ≤ ENNReal.ofReal (accuracy n) := by
    obtain ⟨a,g,hg,u,hu⟩ := h f
    obtain ⟨v,hv⟩ := canonical u hg
    exact ⟨v,by rw [← hv]; exact hu⟩
  choose u hu using hs
  exact fixed_bound u hu

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
