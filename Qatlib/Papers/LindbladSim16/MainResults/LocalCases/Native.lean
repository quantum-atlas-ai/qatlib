/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalCases.Linear
public import Qatlib.Papers.LindbladSim16.MainResults.NamedGates.Layout

@[expose] public section

/-!
# The local lower bound in the ordinary gate list model
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.LocalCases

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder Classical
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Papers.LindbladSim16.MainResults.SignLogic (Supported data Computes)
open Qatlib.Papers.LindbladSim16.MainResults.LocalBound (site localTarget)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (Spec)
open Qatlib.Papers.LindbladSim16.MainResults.LocalLists (Data)

variable {W : Type} [Fintype W] [DecidableEq W] {n m k w g : ℕ} {t : ℝ}

open Filter
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Papers.LindbladSim16.MainResults.Euler (Joint)

/-- Transfer the exact physical program without changing its system
outputs or allowing any free nonidentity operation. -/
theorem transfer (hn : 2 ≤ n) (w : ℕ)
    (gs : List (ReflectionGate (w+Fintype.card (Fin n)))) (hl : reflectionLegal gs) :
    ∃ k ≤ GateCount (reflectionCompile gs), ∃ u : Program (Fin n) (Fin w) k,
      (realize u).map = Circuit.discard (Native.output (data (Fin n)) w gs) := by
  have hw : 2 ≤ w+Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  exact NamedGates.transfer (Fintype.equivFin _).symm _ (fun _ _ => rfl) hw
    ⟨gs,hl,queryCount_reflectionCompile gs,le_rfl,rfl⟩

/-- Accuracy 1/(128n) at local norm and physical time one
requires at least n/2 ordinary gates. -/
theorem lower (hn : 2 ≤ n) (w : ℕ)
    (gs : List (ReflectionGate (w+Fintype.card (Fin n)))) (hl : reflectionLegal gs)
    (h : finiteDiamondNorm (Circuit.discard (Native.output (data (Fin n)) w gs) -
      (model (sites n)).spec.flow 1 zero_le_one) ≤ ENNReal.ofReal (1/(128*n))) :
    n ≤ 2*GateCount (reflectionCompile gs) := by
  obtain ⟨k,hk,u,he⟩ := transfer hn w gs hl
  rw [target] at h
  exact (LocalBound.local_lower (by omega) u (by rw [he]; exact h)).trans
    (Nat.mul_le_mul_left _ hk)

/-- Corollary 2 fails even on the explicit one-local interface.
Use the same zero-initialized one-qubit and CNOT model as in the
replacement upper bound. -/
theorem equation11 {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ k : ℕ in atTop,
      (model (sites (2^k))).size = 1 ∧
      ∀ (w : ℕ) (gs : List (ReflectionGate (w+Fintype.card (Fin (2^k))))),
        reflectionLegal gs →
        (GateCount (reflectionCompile gs):ℝ) ≤ C*LocalBound.localPrinted k →
        ∃ X : Joint (dim (Fin (2^k))) (dim (Fin (2^k))), X.traceNorm = 1 ∧
          accuracy k < (tensorLeft (Circuit.discard (Native.output (data (Fin (2^k))) w gs) -
            (model (sites (2^k))).spec.flow 1 zero_le_one) X).traceNorm := by
  filter_upwards [LocalBound.equation11_false hc,eventually_ge_atTop 1] with k hf hk
  refine ⟨local_size (by positivity),?_⟩
  intro w gs hl hg
  have hn : 2 ≤ 2^k := by have := Nat.lt_two_pow_self (n:=k); omega
  obtain ⟨r,hr,u,he⟩ := transfer hn w gs hl
  rw [←he,target]
  exact hf.2 _ r u ((Nat.cast_le.mpr hr).trans hg)

/-- For this one-local family, the exact upper bound and
the lower bound at accuracy 1/(128n) agree up to a constant.
Both use the same input data and the same physical gate model. -/
theorem matching (hn : 2 ≤ n) :
    (model (sites n)).size = 1 ∧
    Native.Realized (data (Fin n)) (2+4*n) ((model (sites n)).spec.flow 1 zero_le_one)
      (SignLogic.linearPrice*n) ∧
    ∀ (w : ℕ) (gs : List (ReflectionGate (w+Fintype.card (Fin n)))),
      reflectionLegal gs →
      finiteDiamondNorm (Circuit.discard (Native.output (data (Fin n)) w gs) -
        (model (sites n)).spec.flow 1 zero_le_one) ≤ ENNReal.ofReal (1/(128*n)) →
      n ≤ 2*GateCount (reflectionCompile gs) := by
  have hp : 0 < n := by omega
  exact ⟨local_size hp,by rw [target]; exact upper hp,lower hn⟩

end Qatlib.Papers.LindbladSim16.MainResults.LocalCases
