/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Basic

@[expose] public section

/-!
# Unitary synthesis for an arbitrary finite code space

Logical labels are injected into a bit register. The unused bit strings
can be completed arbitrarily because the prescribed columns are
orthonormal. All physical instructions are then charged.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Native

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {D n b g m q : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ↪ Reg n)

/-- Number of elementary gates for dense exact synthesis on n wires. -/
def denseCost (n : ℕ) := 768*(n+1)^3*4^n

/-- The native program matrix is determined by its execution on all
input states. -/
theorem matrix_eq {U : Matrix (Reg n) (Reg n) ℂ} {gs : List (ReflectionGate n)}
    (h : ∀ ψ : QState (Reg n), Run 1 (reflectionCompile gs) ψ = U *ᵥ ψ) :
    reflectionProgramMatrix gs = U := by
  ext x y
  have he := h (Ket y)
  rw [run_reflectionCompile,ApplyGate] at he
  simpa [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using congrFun he x

/-- An isometry indexed by I extends the selected columns of a unitary. -/
theorem extend {V : Matrix (Reg n) I ℂ} (h : Vᴴ * V = 1) :
    ∃ M : Matrix (Reg n) (Reg n) ℂ, M ∈ Matrix.unitaryGroup _ ℂ ∧ M * pack e = V := by
  let f := (Fintype.equivFin I).symm
  have hv : (V.submatrix id f)ᴴ * V.submatrix id f = 1 := by
    ext i j
    have hx := congrFun (congrFun h (f i)) (f j)
    simpa [Matrix.mul_apply,Matrix.one_apply,f.injective.eq_iff] using hx
  obtain ⟨M,ha,hb,hm⟩ := exists_unitary_extend_cols _ (e ∘ f)
    (e.injective.comp f.injective) hv
  refine ⟨M,⟨ha,hb⟩,?_⟩
  ext x i
  obtain ⟨j,rfl⟩ := f.surjective i
  rw [packed_column]
  exact hm x j

/-- Compile a dense logical gate using no additional work wires. -/
theorem dense (hn : 0 < n) {U : Matrix I I ℂ} (hu : U ∈ Matrix.unitaryGroup _ ℂ) :
    Compiles e U (denseCost n) := by
  have hv : (pack e * U)ᴴ * (pack e * U) = 1 := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (pack e)ᴴ,pack_iso,
      Matrix.one_mul]
    exact hu.1
  obtain ⟨M,hM,h⟩ := extend e hv
  obtain ⟨gs,hg,hb,_,_,hr⟩ := known_unitary_no_work_actual_local_synthesis n hn M hM
  exact ⟨gs,hg,hb,(congrArg (· * pack e) (matrix_eq hr)).trans h⟩

end Qatlib.Papers.LindbladSim16.MainResults.Native
