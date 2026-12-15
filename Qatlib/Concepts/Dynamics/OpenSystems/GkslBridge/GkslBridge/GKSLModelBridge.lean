/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.OpenSystems.LindbladFlow.GkslSemigroup.LindbladSemigroup
public import Qatlib.Concepts.Dynamics.OpenSystems.GkslBridge.GkslBridge.QuantumMixingSourceBoundsDefs
public import Qatlib.Concepts.Dynamics.OpenSystems.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
public import Qatlib.Concepts.Dynamics.OpenSystems.LindbladFlow.GkslSemigroup.LindbladSemigroupDirichlet
public import Qatlib.Concepts.Dynamics.OpenSystems.LindbladFlow.GkslSemigroup.LindbladSemigroupEntropy
public import Qatlib.Concepts.Dynamics.OpenSystems.LindbladFlow.GkslSemigroup.LindbladSemigroupKmsMixing

@[expose] public section

/-!
# Compatibility of two finite-dimensional GKSL models

The Hamiltonian and jump operators of a Lindblad generator are packaged as
thermal-model data. The two generator maps coincide, and their exponential
evolutions agree. This transports a trace-distance mixing estimate under a
faithful stationary-state KMS symmetry and spectral-gap hypothesis.

The generator form comes from [Lindblad1976] and
[Gorini, Kossakowski & Sudarshan][GoriniKossakowskiSudarshan1976]. Open-system
background is [BreuerPetruccione2007].
-/
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.DirichletForm.KmsDirichlet

open Qatlib.Concepts.LindbladFlow.GkslSemigroup

namespace Qatlib.Concepts.GkslBridge.GkslBridge
open Matrix Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

/--
error: The namespace `GkslBridge` is duplicated in the declaration `Qatlib.Concepts.GkslBridge.GkslBridge.thermalData`.

Note: This linter can be disabled with `set_option linter.dupNamespace false`
-/
#guard_msgs (whitespace := lax, ordering := sorted) in
/-- Regard a semigroup GKSL model as thermal-source data with the same Hamiltonian and `D * D`
jump operators. -/
def thermalData {D : ℕ} (G : GKSL D) : Qatlib.Concepts.GkslBridge.GkslBridge.GKSLData D (D * D) :=
  ⟨G.ham, G.jumps⟩

/--
error: The namespace `GkslBridge` is duplicated in the declaration `Qatlib.Concepts.GkslBridge.GkslBridge.generator_eq`.

Note: This linter can be disabled with `set_option linter.dupNamespace false`
-/
#guard_msgs (whitespace := lax, ordering := sorted) in
/-- The generator of the converted thermal data equals the original Lindblad linear map. -/
theorem generator_eq {D : ℕ} (G : GKSL D) :
    Qatlib.Concepts.GkslBridge.GkslBridge.gkslMap (thermalData G) = lindbladMap G := by
  apply LinearMap.ext
  intro X
  change Qatlib.Concepts.GkslBridge.GkslBridge.gkslMap (thermalData G) X = lindbladApply G X
  simp only [Qatlib.Concepts.GkslBridge.GkslBridge.gkslMap, thermalData, lindbladApply,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Matrix.mul_assoc]

/--
error: The namespace `GkslBridge` is duplicated in the declaration `Qatlib.Concepts.GkslBridge.GkslBridge.evolve_eq`.

Note: This linter can be disabled with `set_option linter.dupNamespace false`
-/
#guard_msgs (whitespace := lax, ordering := sorted) in
/-- The thermal-model exponential and the Lindblad semigroup give the same
evolution for the same Hamiltonian and jumps. Compare
[Lindblad, dynamical semigroup generators][Lindblad1976]. -/
theorem evolve_eq {D : ℕ} (G : GKSL D) (t : ℝ) (X : Operator D) :
    Qatlib.Concepts.GkslBridge.GkslBridge.evolveAt (thermalData G) t X = lindbladSemigroup G t X := by
  let : NormedAddCommGroup (Operator D) := Matrix.instL2OpNormedAddCommGroup
  let : NormedSpace ℂ (Operator D) := Matrix.instL2OpNormedSpace
  let : TopologicalSpace (Operator D) :=
    (inferInstance : NormedAddCommGroup (Operator D)).toUniformSpace.toTopologicalSpace
  let : Module ℂ (Operator D) := (inferInstance : NormedSpace ℂ (Operator D)).toModule
  let L : Operator D →L[ℂ] Operator D := LinearMap.toContinuousLinearMap (lindbladMap G)
  have hh := (ContinuousLinearMap.apply ℂ (Operator D) X).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • L))
  have ht (k : ℕ) :
      (ContinuousLinearMap.apply ℂ (Operator D) X)
          (((k.factorial : ℂ)⁻¹) • ((t : ℂ) • L) ^ k) =
        ((t : ℂ) ^ k / k.factorial) • ((lindbladMap G)^[k]) X := by
    change (((k.factorial : ℂ)⁻¹) • ((t : ℂ) • L) ^ k) X = _
    rw [_root_.smul_apply]
    have hpow (k : ℕ) : ((t : ℂ) • L) ^ k = (t : ℂ) ^ k • L ^ k := by
      induction k with
      | zero => simp only [pow_zero, one_smul]
      | succ k ih =>
        rw [pow_succ, ih]
        ext Y
        simp only [_root_.mul_apply_eq_comp, _root_.smul_apply,
          map_smul, smul_smul, pow_succ, mul_comm]
    rw [hpow k, _root_.smul_apply, smul_smul, FunLike.coe_pow_eq_iterate]
    change ((k.factorial : ℂ)⁻¹ * (t : ℂ) ^ k) • ((lindbladMap G)^[k]) X = _
    rw [div_eq_mul_inv, mul_comm]
  simp only [ht] at hh
  have heq := hh.unique (lindbladSemigroup_hasSum G t X)
  simpa only [Qatlib.Concepts.GkslBridge.GkslBridge.evolveAt, Qatlib.Concepts.GkslBridge.GkslBridge.gkslCLM,
    generator_eq] using! heq

/--
error: The namespace `GkslBridge` is duplicated in the declaration `Qatlib.Concepts.GkslBridge.GkslBridge.g1`.

Note: This linter can be disabled with `set_option linter.dupNamespace false`
-/
#guard_msgs (whitespace := lax, ordering := sorted) in
/-- Converting a GKSL model preserves both its generator and its exponential time evolution. -/
theorem g1 :
    ∀ (D : ℕ) (G : Qatlib.Concepts.LindbladFlow.GkslSemigroup.GKSL D),
      let T : Qatlib.Concepts.GkslBridge.GkslBridge.GKSLData D (D * D) := ⟨G.ham, G.jumps⟩
      Qatlib.Concepts.GkslBridge.GkslBridge.gkslMap T = Qatlib.Concepts.LindbladFlow.GkslSemigroup.lindbladMap G ∧
      ∀ (t : ℝ) (X : Operator D),
        Qatlib.Concepts.GkslBridge.GkslBridge.evolveAt T t X = Qatlib.Concepts.LindbladFlow.GkslSemigroup.lindbladSemigroup G t X := by
  intro D G
  exact ⟨generator_eq G, evolve_eq G⟩

/--
error: The namespace `GkslBridge` is duplicated in the declaration `Qatlib.Concepts.GkslBridge.GkslBridge.g2`.

Note: This linter can be disabled with `set_option linter.dupNamespace false`
-/
#guard_msgs (whitespace := lax, ordering := sorted) in
/-- Under the positive-definite reference-density, KMS self-adjointness, and KMS gap hypotheses,
the converted evolution satisfies the stated exponential trace-distance bound. -/
theorem g2 :
    ∀ (D : ℕ) (G : Qatlib.Concepts.LindbladFlow.GkslSemigroup.GKSL D) (ρ : Operator D),
      IsDensityOperator ρ → ρ.PosDef →
      KmsSelfAdjoint ρ (Qatlib.Concepts.LindbladFlow.GkslSemigroup.gkslHeisenbergMap G) →
      ∀ γ : ℝ, KmsGapAtLeast ρ (Qatlib.Concepts.LindbladFlow.GkslSemigroup.gkslHeisenbergMap G) γ →
      ∀ (σ : Operator D), IsDensityOperator σ → ∀ t : ℝ, 0 ≤ t →
      let T : Qatlib.Concepts.GkslBridge.GkslBridge.GKSLData D (D * D) := ⟨G.ham, G.jumps⟩
      Qatlib.Concepts.LindbladFlow.GkslSemigroup.traceDistance (Qatlib.Concepts.GkslBridge.GkslBridge.evolveAt T t σ) ρ ≤
        Real.exp (-γ * t) * kmsNorm ρ (Qatlib.Concepts.LindbladFlow.GkslSemigroup.kmsDensityRatio ρ (σ - ρ)) / 2 := by
  intro D G ρ hρ hfull hself γ hgap σ hσ t ht
  change traceDistance (Qatlib.Concepts.GkslBridge.GkslBridge.evolveAt (thermalData G) t σ) ρ ≤ _
  rw [evolve_eq]
  exact lindblad_traceDistance_le_of_heisenberg_kmsGap G hρ hfull hself γ hgap hσ t ht

end Qatlib.Concepts.GkslBridge.GkslBridge
