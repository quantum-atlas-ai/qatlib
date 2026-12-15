/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.GeneralAdversaryCoreDefs
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.LocalCapability
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.TensorOperatorNorm
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.PhyslibStates
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

@[expose] public section

/-!
# Clean register padding of query circuits

The initial state occupies one chosen ancilla basis sector. Fixed gates and the oracle are
tensored with the identity, and each effect in a finite output POVM is tensored with the
identity as well. The resulting circuit has the same output law and the same counts of
query instructions and fixed gates. These are circuit word counts, with no gate synthesis
or physical workspace implementation assumed.
-/

set_option autoImplicit false

namespace Qatlib.Concepts.QueryModelSpace.SpaceTransport

open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.ReferenceError.RefTraceError

variable {I J Y : Type} {X : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The rectangular inclusion of the original register into the ancilla basis sector `j₀`. -/
def cleanInclusion (j₀ : J) : Matrix (I × J) I ℂ :=
  Matrix.of fun p i => if p = (i, j₀) then 1 else 0

omit [Fintype J] in
/-- The inclusion implements initialization of the ancilla to the basis ket at `j₀`. -/
theorem cleanInclusion_mulVec (j₀ : J) (ψ : QState I) :
    cleanInclusion j₀ *ᵥ ψ = TensorState ψ (Ket j₀) := by
  funext p
  rcases p with ⟨i, j⟩
  by_cases h : j = j₀
  · subst j
    simp [cleanInclusion, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]
  · simp [cleanInclusion, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket, h]

/-- Different original basis vectors remain orthonormal in the clean sector. -/
theorem cleanInclusion_isometry (j₀ : J) :
    (cleanInclusion (I := I) j₀).Isometry := by
  change (cleanInclusion j₀ : Matrix (I × J) I ℂ)ᴴ * cleanInclusion j₀ = 1
  apply Matrix.ext
  intro i k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cleanInclusion,
    Matrix.of_apply, apply_ite, star_one, star_zero]
  rw [Finset.sum_eq_single (i, j₀)]
  · simp [Matrix.one_apply]
  · intro p _ hp
    simp [hp]
  · simp

/-- The embedding preserves Euclidean length of every vector, including unnormalized vectors. -/
theorem cleanInclusion_euclidean_norm (j₀ : J) (ψ : QState I) :
    ‖toEuclidean_fromVec (cleanInclusion j₀ *ᵥ ψ)‖ = ‖toEuclidean_fromVec ψ‖ := by
  rw [cleanInclusion_mulVec, tensorState_l2_norm,
    (normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_ket j₀), mul_one]

/-- The trace norm of any matrix, such as the difference of two states, is preserved
when the matrix is embedded in the clean sector. -/
theorem cleanInclusion_trace_norm (j₀ : J) (A : Matrix I I ℂ) :
    Matrix.traceNorm
      (cleanInclusion (I := I) j₀ * A * Matrix.conjTranspose (cleanInclusion (I := I) j₀)) =
    Matrix.traceNorm A := by
  let inclusion : Matrix (I × J) I ℂ := cleanInclusion (I := I) j₀
  have hgram : Matrix.conjTranspose inclusion * inclusion = (1 : Matrix I I ℂ) :=
    cleanInclusion_isometry (I := I) j₀
  let _ : DecidableEq I := Classical.decEq I
  have hisometry : inclusion.Isometry := by
    unfold Matrix.Isometry
    refine hgram.trans ?_
    apply Matrix.ext
    intro i k
    by_cases h : i = k <;> simp [Matrix.one_apply, h]
  change Matrix.traceNorm (inclusion * A * Matrix.conjTranspose inclusion) = Matrix.traceNorm A
  rw [Matrix.traceNorm_isometry_right hisometry, Matrix.traceNorm_isometry_left hisometry]

/-- Extend each output effect by the identity on the ancilla so that the readout ignores it. -/
noncomputable def spectatorPovm (J : Type*) [Fintype J] [DecidableEq J]
    (out : Y → Matrix I I ℂ) (y : Y) : Matrix (I × J) (I × J) ℂ :=
  TensorGate (out y) (1 : Matrix J J ℂ)

/-- The lifted effects are positive semidefinite and complete on the enlarged space. -/
theorem spectatorPovm_isPovm [Fintype Y] {out : Y → Matrix I I ℂ} (h : IsPovm out) :
    IsPovm (spectatorPovm J out) := by
  refine ⟨fun y => posSemidef_tensorGate (h.1 y) Matrix.PosSemidef.one, ?_⟩
  apply Matrix.ext
  rintro ⟨i, j⟩ ⟨k, l⟩
  have hsum : ∑ y, out y i k = if i = k then 1 else 0 := by
    have hentry := congrArg (fun M : Matrix I I ℂ => M i k) h.2
    by_cases hi : i = k <;> simpa [Matrix.sum_apply, Matrix.one_apply, hi] using hentry
  simp only [spectatorPovm, Matrix.sum_apply, tensorGate_apply, ← Finset.sum_mul,
    hsum, Matrix.one_apply, Prod.mk.injEq]
  by_cases hi : i = k <;> by_cases hj : j = l <;> simp [hi, hj]

/-- The lifted POVM gives the original outcome probability on states embedded in the clean
sector. -/
theorem spectatorPovm_prob (j₀ : J) (out : Y → Matrix I I ℂ) (y : Y) (ψ : QState I) :
    povmProb (spectatorPovm J out) y (TensorState ψ (Ket j₀)) = povmProb out y ψ := by
  have hgate : spectatorPovm J out y *ᵥ TensorState ψ (Ket j₀) =
      TensorState (out y *ᵥ ψ) (Ket j₀) := by
    change ApplyGate (TensorGate (out y) (1 : Matrix J J ℂ)) _ =
      TensorState (ApplyGate (out y) ψ) (Ket j₀)
    rw [applyGate_tensorGate, applyGate_one]
  have hgram : Matrix.conjTranspose (cleanInclusion (I := I) j₀) *
      cleanInclusion (I := I) j₀ = (1 : Matrix I I ℂ) :=
    cleanInclusion_isometry (I := I) j₀
  unfold povmProb
  rw [hgate, ← cleanInclusion_mulVec j₀ ψ, ← cleanInclusion_mulVec j₀ (out y *ᵥ ψ),
    inner_mulVec_left_rect, Matrix.mulVec_mulVec, hgram, Matrix.one_mulVec]

/-- Padding the same circuit word preserves unitarity, query and gate counts, and the
entire output law. The ancilla is returned in its original basis state, as witnessed by the
run equality. The word and the readout are chosen before the oracle input. -/
theorem clean_padding_preserves_run {out : Y → Matrix I I ℂ} [Fintype Y]
    (O : X → Matrix I I ℂ) (C : Circuit I) (ψ : QState I) (j₀ : J)
    (hC : IsUnitaryCircuit C) (hψ : Normalized ψ) (hout : IsPovm out) :
    IsUnitaryCircuit (LiftCircuitTo J C) ∧ Normalized (TensorState ψ (Ket j₀)) ∧
    IsPovm (spectatorPovm J out) ∧ QueryCount (LiftCircuitTo J C) = QueryCount C ∧
    GateCount (LiftCircuitTo J C) = GateCount C ∧
    ∀ x,
      let run := Run (TensorGate (O x) (1 : Matrix J J ℂ)) (LiftCircuitTo J C)
        (TensorState ψ (Ket j₀))
      run = TensorState (Run (O x) C ψ) (Ket j₀) ∧
        ∀ y, povmProb (spectatorPovm J out) y run = povmProb out y (Run (O x) C ψ) := by
  refine ⟨isUnitaryCircuit_liftCircuitTo hC, normalized_tensorState hψ (normalized_ket j₀),
    spectatorPovm_isPovm hout, queryCount_liftCircuitTo J C, gateCount_liftCircuitTo J C,
    fun x => ⟨run_liftCircuitTo_liftedOracle J (O x) C ψ (Ket j₀), ?_⟩⟩
  intro y
  rw [run_liftCircuitTo_liftedOracle]
  exact spectatorPovm_prob j₀ out y _

end Qatlib.Concepts.QueryModelSpace.SpaceTransport
