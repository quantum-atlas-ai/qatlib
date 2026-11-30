/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.PPTCompose26.Composition.QuantumAlgorithmBridge

@[expose] public section


/-!
# Strict Regression Tests for `PPTCompositionReconstruction`

Verifies:
1. Exact theorem signatures and types for the `2(d-1)` PPT composition bound and all corollaries
   in `Solution.lean`;
2. Bidirectional bridges and native `Qatlib` consumer theorems in
   `QuantumAlgorithmBridge.lean`;
3. Two-sided ideal closure, conic/convex closures, trace-replacement channels, depolarizing
   mixtures, arbitrary-basis pinching maps, Peres–Horodecki criterion, CP chain absorption,
   and all-power threshold theorems in `SpecialFamilies.lean`;
4. Bridge 9 native library consumers in `QuantumAlgorithmBridge.lean`;
5. Axiom hygiene (`{propext, Classical.choice, Quot.sound}`) via `#guard_msgs`.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.PPTCompositionRegression

open Matrix
open scoped Kronecker ComplexOrder
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Papers.PPTCompose26.Composition

/-! ## 1. Core Reconstruction Endpoints (`Solution.lean`) -/

/-- Strict consumer checking `compose_ppt_maps_entanglementBreaking` with its full hypotheses. -/
theorem regression_compose_ppt_maps_entanglementBreaking (d : ℕ) (hd : 2 ≤ d)
    (Φ : Fin (2 * (d - 1)) → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hΦ : ∀ i, IsPPTMap (Φ i)) :
    IsEntanglementBreaking (compList (List.ofFn Φ)) :=
  compose_ppt_maps_entanglementBreaking d hd Φ hΦ

/-- Strict consumer checking `ebIndex_le_of_isPPTMap` with its full hypotheses. -/
theorem regression_ebIndex_le_of_isPPTMap (d : ℕ) (hd : 2 ≤ d)
    (T : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)) (hT : IsPPTMap T) :
    ebIndex T ≤ ((2 * (d - 1) : ℕ) : ℕ∞) :=
  ebIndex_le_of_isPPTMap d hd T hT

/-- Strict consumer checking `compose_at_least_ppt_maps_entanglementBreaking` with its full hypotheses. -/
theorem regression_compose_at_least_ppt_maps_entanglementBreaking (d : ℕ) (hd : 2 ≤ d) (N : ℕ)
    (hN : 2 * (d - 1) ≤ N) (Φ : Fin N → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hΦ : ∀ i, IsPPTMap (Φ i)) :
    IsEntanglementBreaking (compList (List.ofFn Φ)) :=
  compose_at_least_ppt_maps_entanglementBreaking d hd N hN Φ hΦ

/-- Strict consumer checking `compose_ppt_map_interleaved_entanglementBreaking` with its full hypotheses. -/
theorem regression_compose_ppt_map_interleaved_entanglementBreaking (d : ℕ) (hd : 2 ≤ d)
    (T : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)) (hT : IsPPTMap T)
    (S : Fin (2 * (d - 1) - 1) → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hS : ∀ i, IsCompletelyPositive (S i)) :
    IsEntanglementBreaking (compList (T :: List.ofFn fun i => T ∘ₗ S i)) :=
  compose_ppt_map_interleaved_entanglementBreaking d hd T hT S hS

/-- Strict consumer checking `boundary_and_choi_checks` with its full hypotheses. -/
theorem regression_boundary_and_choi_checks (d p : ℕ) (hd : 2 ≤ d)
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin p) (Fin p) ℂ) :
    (¬ IsEntanglementBreaking (LinearMap.id : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))) ∧
    (ebIndex (LinearMap.id : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)) = ⊤) ∧
    (IsPPTMap (0 : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)) ∧
      ebIndex (0 : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)) = 1) ∧
    (IsCompletelyCopositive (Qatlib.Foundations.PPTMatrix.OperatorCones.transposeMap (Fin 2)) ∧
      ¬ IsCompletelyPositive (Qatlib.Foundations.PPTMatrix.OperatorCones.transposeMap (Fin 2))) ∧
    (IsEntanglementBreaking Φ ↔
      Qatlib.Foundations.PPTMatrix.OperatorCones.IsSeparable (refMap (Fin d) Φ
        (pureState (fun x : Fin d × Fin d => if x.1 = x.2 then (1 : ℂ) else 0)))) :=
  ⟨id_not_entanglementBreaking d hd,
   ebIndex_id_eq_top d hd,
   zero_map_isPPTMap_and_ebIndex_eq_one d,
   transposeMap_isCompletelyCopositive_not_isCompletelyPositive,
   choi_isEntanglementBreaking_iff Φ⟩

/-! ## 2. Bidirectional Bridges & Native `Qatlib` Consumers -/

/-- Strict consumer checking `bridges` with its full hypotheses. -/
theorem regression_bridges {d e : ℕ} (r : ℕ)
    (T : Operator d →ₗ[ℂ] Operator e)
    (X : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) :
    ((refMap (Fin r) T :
        Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ →
          Matrix (Fin r × Fin e) (Fin r × Fin e) ℂ) = ChannelAmplification T r) ∧
    (IsCompletelyPositive T ↔ CompletelyPositive T) ∧
    (ChoiMatrix T = refMap (Fin d) T (pureState (omegaVec d))) ∧
    (partialTransposeRef X = (PartialTranspose X).transpose) ∧
    (Qatlib.Foundations.PPTMatrix.OperatorCones.IsSeparable X ↔ IsSeparableSub X) ∧
    (IsEntanglementBreaking T ↔ IsSeparableSub (ChoiMatrix T)) :=
  ⟨refMap_eq_channelAmplification r T,
   isCompletelyPositive_iff_completelyPositive T,
   choiMatrix_eq_refMap_omegaVec T,
   partialTransposeRef_eq_partialTranspose_transpose X,
   isSeparable_iff_isSeparableSub X,
   isEntanglementBreaking_iff_choi_isSeparableSub T⟩

/-- Strict consumer checking `compose_ppt_maps_entanglementBreaking_lib` with its full hypotheses. -/
theorem regression_compose_ppt_maps_entanglementBreaking_lib (d : ℕ) (hd : 2 ≤ d)
    (Φ : Fin (2 * (d - 1)) → Module.End ℂ (Operator d))
    (hΦ : ∀ i, IsPPT (Φ i)) :
    IsSeparableSub (ChoiMatrix (compList (List.ofFn Φ))) ∧
    ∀ (r : ℕ) (X : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ),
      X.PosSemidef →
      IsSeparableSub (ChannelAmplification (compList (List.ofFn Φ)) r X) :=
  ⟨compose_ppt_maps_choi_isSeparableSub d hd Φ hΦ,
   compose_ppt_maps_entanglementBreaking_lib d hd Φ hΦ⟩

/-- Strict consumer checking `compose_quantumChannels_entanglementBreaking_lib` with its full hypotheses. -/
theorem regression_compose_quantumChannels_entanglementBreaking_lib (d : ℕ) (hd : 2 ≤ d)
    (Q : Fin (2 * (d - 1)) → QuantumChannel d d)
    (hQ_copos : ∀ i, CompletelyPositive (Qatlib.Foundations.PPTMatrix.OperatorCones.transposeMap (Fin d) ∘ₗ (Q i).map)) :
    ∀ (r : ℕ) (X : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ),
      X.PosSemidef →
      IsSeparableSub (ChannelAmplification (compList (List.ofFn fun i => (Q i).map)) r X) :=
  compose_quantumChannels_entanglementBreaking_lib d hd Q hQ_copos

/-- Strict consumer checking `special_families_bridge_consumers` with its full hypotheses. -/
theorem regression_special_families_bridge_consumers
    {d : ℕ} (hd : 2 ≤ d) (w : Fin d → ℝ) (hw : ∀ k, 0 ≤ w k)
    (σ : Operator d) (hσ : σ.PosSemidef)
    (U V : Operator d)
    {k : ℕ} (K : Fin k → Operator d) (σ_mp : Fin k → Operator d)
    (hσ_mp : ∀ i, (σ_mp i).PosSemidef)
    (Φ : Fin (2 * (d - 1)) → Module.End ℂ (Operator d))
    (hΦ : ∀ i, IsPPT (Φ i))
    (Ψ_post Ψ_pre : Module.End ℂ (Operator d))
    (hΨ_post : CompletelyPositive Ψ_post)
    (hΨ_pre : CompletelyPositive Ψ_pre) :
    (∀ (r : ℕ) (X : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ),
      X.PosSemidef →
      IsSeparableSub (ChannelAmplification (diagPinchMap w) r X)) ∧
    IsSeparableSub (ChoiMatrix (diagPinchMap w)) ∧
    (∀ (r : ℕ) (X : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ),
      X.PosSemidef →
      IsSeparableSub (ChannelAmplification (traceReplaceMap σ) r X)) ∧
    IsSeparableSub (ChoiMatrix (traceReplaceMap σ)) ∧
    (∀ (r : ℕ) (X : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ),
      X.PosSemidef →
      IsSeparableSub (ChannelAmplification (basisPinchMap U V w) r X)) ∧
    IsSeparableSub (ChoiMatrix (basisPinchMap U V w)) ∧
    (∀ (r : ℕ) (X : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ),
      X.PosSemidef →
      IsSeparableSub (ChannelAmplification (measurePrepareMap K σ_mp) r X)) ∧
    IsSeparableSub (ChoiMatrix (measurePrepareMap K σ_mp)) ∧
    (∀ (r : ℕ) (X : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ),
      X.PosSemidef →
      IsSeparableSub (ChannelAmplification ((Ψ_post ∘ₗ compList (List.ofFn Φ)) ∘ₗ Ψ_pre) r X)) ∧
    IsSeparableSub (ChoiMatrix ((Ψ_post ∘ₗ compList (List.ofFn Φ)) ∘ₗ Ψ_pre)) :=
  ⟨diagPinchMap_entanglementBreaking_lib w hw,
   diagPinchMap_choi_isSeparableSub_lib w hw,
   traceReplaceMap_entanglementBreaking_lib σ hσ,
   traceReplaceMap_choi_isSeparableSub_lib σ hσ,
   basisPinchMap_entanglementBreaking_lib U V w hw,
   basisPinchMap_choi_isSeparableSub_lib U V w hw,
   measurePrepareMap_entanglementBreaking_lib K σ_mp hσ_mp,
   measurePrepareMap_choi_isSeparableSub_lib K σ_mp hσ_mp,
   compose_ppt_maps_surrounded_entanglementBreaking_lib d hd Φ hΦ Ψ_post Ψ_pre hΨ_post hΨ_pre,
   compose_ppt_maps_surrounded_choi_isSeparableSub d hd Φ hΦ Ψ_post Ψ_pre hΨ_post hΨ_pre⟩

/-! ## 3. Special PPT Families & Two-Sided Ideal Strengthenings (`SpecialFamilies.lean`) -/

/-- Strict consumer checking `special_families` with its full hypotheses. -/
theorem regression_special_families {d : ℕ} (w : Fin d → ℝ) (hw : ∀ k, 0 ≤ w k)
    (T : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)) :
    (ebIndex T = 1 ↔ IsEntanglementBreaking T) ∧
    IsEntanglementBreaking (diagPinchMap w) ∧
    (IsPPTMap (diagPinchMap w) ∧ ebIndex (diagPinchMap w) = 1) :=
  ⟨ebIndex_eq_one_iff T,
   isEntanglementBreaking_diagPinchMap w hw,
   ebIndex_diagPinchMap_eq_one w hw⟩

/-- Strict consumer checking `conic_and_convex_closures` with its full hypotheses. -/
theorem regression_conic_and_convex_closures
    {n p : Type*}
    (Φ₁ Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ)
    (hCP₁ : IsCompletelyPositive Φ₁) (hCP₂ : IsCompletelyPositive Φ₂)
    (hCC₁ : IsCompletelyCopositive Φ₁) (hCC₂ : IsCompletelyCopositive Φ₂)
    (hPPT₁ : IsPPTMap Φ₁) (hPPT₂ : IsPPTMap Φ₂)
    (hEB₁ : IsEntanglementBreaking Φ₁) (hEB₂ : IsEntanglementBreaking Φ₂)
    {κ : Type*} (X : Matrix (κ × n) (κ × n) ℂ) (hX : IsSeparable X)
    (p₁ p₂ : ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) :
    IsCompletelyPositive (Φ₁ + Φ₂) ∧
    IsCompletelyPositive ((p₁ : ℂ) • Φ₁) ∧
    IsCompletelyPositive ((p₁ : ℂ) • Φ₁ + (p₂ : ℂ) • Φ₂) ∧
    IsCompletelyCopositive (Φ₁ + Φ₂) ∧
    IsCompletelyCopositive ((p₁ : ℂ) • Φ₁) ∧
    IsCompletelyCopositive ((p₁ : ℂ) • Φ₁ + (p₂ : ℂ) • Φ₂) ∧
    IsPPTMap (Φ₁ + Φ₂) ∧
    IsPPTMap ((p₁ : ℂ) • Φ₁) ∧
    IsPPTMap ((p₁ : ℂ) • Φ₁ + (p₂ : ℂ) • Φ₂) ∧
    IsSeparable ((p₁ : ℂ) • X) ∧
    IsEntanglementBreaking (Φ₁ + Φ₂) ∧
    IsEntanglementBreaking ((p₁ : ℂ) • Φ₁) ∧
    IsEntanglementBreaking ((p₁ : ℂ) • Φ₁ + (p₂ : ℂ) • Φ₂) :=
  ⟨IsCompletelyPositive.add hCP₁ hCP₂,
   IsCompletelyPositive.smul_of_nonneg hCP₁ p₁ hp₁,
   IsCompletelyPositive.convex_combination hCP₁ hCP₂ p₁ p₂ hp₁ hp₂,
   IsCompletelyCopositive.add hCC₁ hCC₂,
   IsCompletelyCopositive.smul_of_nonneg hCC₁ p₁ hp₁,
   IsCompletelyCopositive.convex_combination hCC₁ hCC₂ p₁ p₂ hp₁ hp₂,
   IsPPTMap.add hPPT₁ hPPT₂,
   IsPPTMap.smul_of_nonneg hPPT₁ p₁ hp₁,
   IsPPTMap.convex_combination hPPT₁ hPPT₂ p₁ p₂ hp₁ hp₂,
   IsSeparable.smul_of_nonneg hX p₁ hp₁,
   IsEntanglementBreaking.add hEB₁ hEB₂,
   IsEntanglementBreaking.smul_of_nonneg hEB₁ p₁ hp₁,
   IsEntanglementBreaking.convex_combination hEB₁ hEB₂ p₁ p₂ hp₁ hp₂⟩

/-- Strict consumer checking `trace_replace_and_pure_state_families` with its full hypotheses. -/
theorem regression_trace_replace_and_pure_state_families
    {d : ℕ} (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : σ.PosSemidef)
    (ψ : Fin d → ℂ) :
    IsEntanglementBreaking (traceReplaceMap σ) ∧
    IsPPTMap (traceReplaceMap σ) ∧
    (IsPPTMap (traceReplaceMap σ) ∧ ebIndex (traceReplaceMap σ) = 1) ∧
    IsPPTMap (traceReplaceMap (pureState ψ)) ∧
    (IsPPTMap (traceReplaceMap (pureState ψ)) ∧ ebIndex (traceReplaceMap (pureState ψ)) = 1) :=
  ⟨isEntanglementBreaking_traceReplaceMap σ hσ,
   isPPTMap_traceReplaceMap_of_posSemidef σ hσ,
   ebIndex_traceReplaceMap_of_posSemidef_eq_one σ hσ,
   isPPTMap_traceReplaceMap_pureState ψ,
   ebIndex_traceReplaceMap_pureState_eq_one ψ⟩

/-- Strict consumer checking `depolarizing_and_arbitrary_basis_pinching` with its full hypotheses. -/
theorem regression_depolarizing_and_arbitrary_basis_pinching
    {d : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Φ : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hPPT : IsPPTMap Φ) (hEB : IsEntanglementBreaking Φ)
    (U V : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℝ) (hw : ∀ k, 0 ≤ w k) :
    IsPPTMap (depolarizeMix p Φ (1 : Matrix (Fin d) (Fin d) ℂ)) ∧
    IsEntanglementBreaking (depolarizeMix p Φ (1 : Matrix (Fin d) (Fin d) ℂ)) ∧
    IsEntanglementBreaking (basisPinchMap U V w) ∧
    ebIndex (basisPinchMap U V w) = 1 :=
  ⟨isPPTMap_depolarizeMix_one hp0 hp1 hPPT,
   isEntanglementBreaking_depolarizeMix_one hp0 hp1 hEB,
   isEntanglementBreaking_basisPinchMap U V w hw,
   ebIndex_basisPinchMap_eq_one U V w hw⟩

/-- Strict consumer checking `section7_finite_sums` with its full hypotheses. -/
theorem regression_section7_finite_sums
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    {n p : Type*}
    (Φ : ι → Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ)
    (hCP : ∀ i ∈ s, IsCompletelyPositive (Φ i))
    (hCC : ∀ i ∈ s, IsCompletelyCopositive (Φ i))
    (hPPT : ∀ i ∈ s, IsPPTMap (Φ i))
    (hEB : ∀ i ∈ s, IsEntanglementBreaking (Φ i)) :
    IsCompletelyPositive (∑ i ∈ s, Φ i) ∧
    IsCompletelyPositive (∑ i ∈ s, (w i : ℂ) • Φ i) ∧
    IsCompletelyCopositive (∑ i ∈ s, Φ i) ∧
    IsCompletelyCopositive (∑ i ∈ s, (w i : ℂ) • Φ i) ∧
    IsPPTMap (∑ i ∈ s, Φ i) ∧
    IsPPTMap (∑ i ∈ s, (w i : ℂ) • Φ i) ∧
    IsEntanglementBreaking (∑ i ∈ s, Φ i) ∧
    IsEntanglementBreaking (∑ i ∈ s, (w i : ℂ) • Φ i) :=
  ⟨IsCompletelyPositive.sum s Φ hCP,
   IsCompletelyPositive.sum_smul_of_nonneg s w hw Φ hCP,
   IsCompletelyCopositive.sum s Φ hCC,
   IsCompletelyCopositive.sum_smul_of_nonneg s w hw Φ hCC,
   IsPPTMap.sum s Φ hPPT,
   IsPPTMap.sum_smul_of_nonneg s w hw Φ hPPT,
   IsEntanglementBreaking.sum s Φ hEB,
   IsEntanglementBreaking.sum_smul_of_nonneg s w hw Φ hEB⟩

/-- Strict consumer checking `section7_measure_prepare_and_transpose_depolarize` with its full hypotheses. -/
theorem regression_section7_measure_prepare_and_transpose_depolarize
    {d : ℕ} (hd : 2 ≤ d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : Matrix (Fin d) (Fin d) ℂ) (hσT : σᵀ.PosSemidef)
    {k : ℕ} (K : Fin k → Matrix (Fin d) (Fin d) ℂ) (σ_mp : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hσ_mp : ∀ i, (σ_mp i).PosSemidef) (hσT_mp : ∀ i, (σ_mp i)ᵀ.PosSemidef)
    (Φ : Fin (2 * (d - 1)) → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hΦ : ∀ i, IsPPTMap (Φ i))
    (Ψ_post Ψ_pre : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hΨ_post : IsCompletelyPositive Ψ_post)
    (hΨ_pre : IsCompletelyPositive Ψ_pre) :
    IsEntanglementBreaking (measurePrepareMap K σ_mp) ∧
    (ebIndex (measurePrepareMap K σ_mp) = 1) ∧
    IsPPTMap (measurePrepareMap K σ_mp) ∧
    IsPPTMap (measurePrepareMap K σ_mp) ∧
    (transposeMap (Fin d) ∘ₗ transposeDepolarizeMix p σ =
      depolarizeMix p LinearMap.id (σᵀ)) ∧
    IsCompletelyCopositive (transposeDepolarizeMix p σ) ∧
    IsCompletelyCopositive (transposeDepolarizeMix p (1 : Matrix (Fin d) (Fin d) ℂ)) ∧
    IsEntanglementBreaking ((Ψ_post ∘ₗ compList (List.ofFn Φ)) ∘ₗ Ψ_pre) ∧
    IsEntanglementBreaking (Ψ_post ∘ₗ compList (List.ofFn Φ) ∘ₗ Ψ_pre) :=
  ⟨isEntanglementBreaking_measurePrepareMap K σ_mp hσ_mp,
   ebIndex_measurePrepareMap_eq_one K σ_mp hσ_mp,
   isPPTMap_measurePrepareMap K σ_mp hσ_mp hσT_mp,
   isPPTMap_measurePrepareMap_of_posSemidef K σ_mp hσ_mp,
   transposeMap_comp_transposeDepolarizeMix p σ,
   isCompletelyCopositive_transposeDepolarizeMix hp0 hp1 hσT,
   isCompletelyCopositive_transposeDepolarizeMix_one hp0 hp1,
   compose_ppt_maps_surrounded_entanglementBreaking d hd Φ hΦ Ψ_post Ψ_pre hΨ_post hΨ_pre,
   compose_ppt_maps_surrounded_entanglementBreaking' d hd Φ hΦ Ψ_post Ψ_pre hΨ_post hΨ_pre⟩

/-- Strict consumer checking `section8_schmidt_and_heterogeneous` with its full hypotheses. -/
theorem regression_section8_schmidt_and_heterogeneous
    {κ n : Type*} [Fintype κ] [Fintype n] [DecidableEq n]
    {s : ℕ} (X Y : Matrix (κ × n) (κ × n) ℂ)
    (hX : HasSchmidtNumberLE s X) (hY : HasSchmidtNumberLE s Y)
    (c : ℝ) (hc : 0 ≤ c) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {ι : Type*} (s_idx : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s_idx, 0 ≤ w i)
    (Xs : ι → Matrix (κ × n) (κ × n) ℂ) (hXs : ∀ i ∈ s_idx, HasSchmidtNumberLE s (Xs i))
    (d j k : ℕ) (hk : 1 ≤ k) (hd : 2 ≤ d)
    (Φ_j : Fin (2 * j) → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)) (hΦ_j : ∀ i, IsPPTMap (Φ_j i))
    (X_kd : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ) (hX_kd : X_kd.PosSemidef)
    (Φ_k : Fin (2 * (k - 1)) → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)) (hΦ_k : ∀ i, IsPPTMap (Φ_k i))
    {s_init : ℕ} (hs_init : s_init ≤ j + 1) (hX_init : HasSchmidtNumberLE s_init X_kd)
    (Φ_het : Fin (2 * (d - 1)) → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hΦ_het : ∀ i, IsPPTMap (Φ_het i))
    (S : Fin (2 * (d - 1)) → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hS : ∀ i, IsCompletelyPositive (S i))
    (Ψ_post : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hpost : IsCompletelyPositive Ψ_post) :
    (Qatlib.Foundations.PPTMatrix.OperatorCones.IsSeparable X ↔ HasSchmidtNumberLE 1 X) ∧
    HasSchmidtNumberLE s ((c : ℂ) • X) ∧
    HasSchmidtNumberLE s ((a : ℂ) • X + (b : ℂ) • Y) ∧
    HasSchmidtNumberLE s (∑ i ∈ s_idx, (w i : ℂ) • Xs i) ∧
    HasSchmidtNumberLE (max (min k d - j) 1) (refMap (Fin k) (compList (List.ofFn Φ_j)) X_kd) ∧
    schmidtNumber (refMap (Fin k) (compList (List.ofFn Φ_j)) X_kd) ≤ max (min k d - j) 1 ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsSeparable (refMap (Fin k) (compList (List.ofFn Φ_j)) X_kd) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsSeparable (refMap (Fin k) (compList (List.ofFn Φ_k)) X_kd) ∧
    IsEntanglementBreaking (compList (List.ofFn fun i => Φ_het i ∘ₗ S i)) ∧
    IsEntanglementBreaking (Ψ_post ∘ₗ compList (List.ofFn fun i => Φ_het i ∘ₗ S i)) :=
  ⟨isSeparable_iff_hasSchmidtNumberLE_one,
   HasSchmidtNumberLE.smul_of_nonneg hX c hc,
   HasSchmidtNumberLE.convex_combination hX hY a b ha hb,
   HasSchmidtNumberLE.sum_smul_of_nonneg s_idx w hw Xs hXs,
   hasSchmidtNumberLE_refMap_comp_ppt_maps d j k Φ_j hΦ_j X_kd hX_kd,
   schmidtNumber_refMap_comp_ppt_maps_le d j k Φ_j hΦ_j X_kd hX_kd,
   isSeparable_refMap_comp_ppt_maps_of_hasSchmidtNumberLE d j k Φ_j hΦ_j hX_init hs_init,
   isSeparable_refMap_comp_ppt_maps_of_ref_le k d hk Φ_k hΦ_k X_kd hX_kd,
   compose_heterogeneous_ppt_interleaved_entanglementBreaking d hd Φ_het hΦ_het S hS,
   compose_heterogeneous_ppt_interleaved_post_entanglementBreaking d hd Φ_het hΦ_het S hS Ψ_post hpost⟩

/-- Strict consumer checking `bridge_schmidt_and_heterogeneous` with its full hypotheses. -/
theorem regression_bridge_schmidt_and_heterogeneous
    {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d)
    (X : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ) (hX : X.PosSemidef)
    (Φ_ref : Fin (2 * (k - 1)) → Module.End ℂ (Operator d))
    (hΦ_ref : ∀ i, IsPPT (Φ_ref i))
    (Φ_het : Fin (2 * (d - 1)) → Module.End ℂ (Operator d))
    (hΦ_het : ∀ i, IsPPT (Φ_het i))
    (S : Fin (2 * (d - 1)) → Module.End ℂ (Operator d))
    (hS : ∀ i, CompletelyPositive (S i)) :
    (IsSeparableSub X ↔ HasSchmidtNumberLE 1 X) ∧
    IsSeparableSub (ChannelAmplification (compList (List.ofFn Φ_ref)) k X) ∧
    (∀ (r : ℕ) (Y : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ),
      Y.PosSemidef →
      IsSeparableSub (ChannelAmplification (compList (List.ofFn fun i => Φ_het i ∘ₗ S i)) r Y)) ∧
    IsSeparableSub (ChoiMatrix (compList (List.ofFn fun i => Φ_het i ∘ₗ S i))) :=
  ⟨isSeparableSub_iff_hasSchmidtNumberLE_one X,
   isSeparableSub_amplification_comp_ppt_maps_of_ref_le_lib k d hk Φ_ref hΦ_ref X hX,
   compose_heterogeneous_ppt_interleaved_entanglementBreaking_lib d hd Φ_het hΦ_het S hS,
   compose_heterogeneous_ppt_interleaved_choi_isSeparableSub_lib d hd Φ_het hΦ_het S hS⟩

/-- Strict consumer checking `section9_peres_horodecki_and_absorption` with its full hypotheses. -/
theorem regression_section9_peres_horodecki_and_absorption
    {κ n p : Type*} [Fintype κ] [Fintype n] [Finite p]
    (A : Matrix κ κ ℂ) (B : Matrix n n ℂ)
    {ι : Type*} (s : Finset ι) (Xs : ι → Matrix (κ × n) (κ × n) ℂ)
    (X : Matrix (κ × n) (κ × n) ℂ) (hX : Qatlib.Foundations.PPTMatrix.OperatorCones.IsSeparable X)
    (Φ_eb : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ) (hΦ_eb : IsEntanglementBreaking Φ_eb)
    (L : List (Module.End ℂ (Matrix n n ℂ)))
    (hL_cp : ∀ φ ∈ L, IsCompletelyPositive φ)
    (hL_eb : ∃ ψ ∈ L, IsEntanglementBreaking ψ)
    {N : ℕ} (Φ_seq : Fin N → Module.End ℂ (Matrix n n ℂ))
    (hseq_cp : ∀ i, IsCompletelyPositive (Φ_seq i))
    (hseq_eb : ∃ i₀ : Fin N, IsEntanglementBreaking (Φ_seq i₀)) :
    (partialTransposeRef (A ⊗ₖ B) = Aᵀ ⊗ₖ B) ∧
    (partialTransposeRef (∑ i ∈ s, Xs i) = ∑ i ∈ s, partialTransposeRef (Xs i)) ∧
    Qatlib.Foundations.PPTMatrix.OperatorCones.IsSeparable (partialTransposeRef X) ∧
    (partialTransposeRef X).PosSemidef ∧
    IsCompletelyCopositive Φ_eb ∧
    IsPPTMap Φ_eb ∧
    IsEntanglementBreaking (compList L) ∧
    IsEntanglementBreaking (compList (List.ofFn Φ_seq)) ∧
    ebIndex (compList (List.ofFn Φ_seq)) = 1 :=
  ⟨partialTransposeRef_kronecker A B,
   partialTransposeRef_sum s Xs,
   IsSeparable.partialTransposeRef hX,
   IsSeparable.posSemidef_partialTransposeRef hX,
   IsEntanglementBreaking.isCompletelyCopositive hΦ_eb,
   IsEntanglementBreaking.isPPTMap hΦ_eb,
   isEntanglementBreaking_compList_of_mem L hL_cp hL_eb,
   isEntanglementBreaking_ofFn_of_exists Φ_seq hseq_cp hseq_eb,
   ebIndex_ofFn_of_exists_eq_one Φ_seq hseq_cp hseq_eb⟩

/-- Strict consumer checking `section9_power_threshold` with its full hypotheses. -/
theorem regression_section9_power_threshold
    {n : Type*} [Finite n]
    (T_cp : Module.End ℂ (Matrix n n ℂ)) (hT_cp : IsCompletelyPositive T_cp)
    (T_ppt : Module.End ℂ (Matrix n n ℂ)) (hT_ppt : IsPPTMap T_ppt)
    (m : ℕ) (hm : 1 ≤ m)
    (T_eb : Module.End ℂ (Matrix n n ℂ)) (hT_eb_cp : IsCompletelyPositive T_eb)
    {m_eb M_eb : ℕ} (hm_eb : IsEntanglementBreaking (T_eb ^ m_eb)) (hle : m_eb ≤ M_eb)
    (d : ℕ) (hd : 2 ≤ d)
    (T_d : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)) (hT_d : IsPPTMap T_d)
    (M : ℕ) (hM : 2 * (d - 1) ≤ M) :
    IsCompletelyPositive (T_cp ^ m) ∧
    IsPPTMap (T_ppt ^ m) ∧
    IsEntanglementBreaking (T_eb ^ M_eb) ∧
    IsEntanglementBreaking (T_d ^ M) ∧
    ebIndex (T_d ^ M) = 1 :=
  ⟨IsCompletelyPositive.pow hT_cp m,
   IsPPTMap.pow hT_ppt hm,
   IsEntanglementBreaking.pow_of_le hT_eb_cp hm_eb hle,
   isEntanglementBreaking_pow_of_le d hd T_d hT_d M hM,
   ebIndex_pow_of_le_eq_one d hd T_d hT_d M hM⟩

/-- Strict consumer checking `bridge9_consumers` with its full hypotheses. -/
theorem regression_bridge9_consumers
    {k d : ℕ} (hd : 2 ≤ d)
    (X : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ) (hX : IsSeparableSub X)
    (T : Operator d →ₗ[ℂ] Operator d)
    (hT_eb : CompletelyPositive T ∧
      ∀ (r : ℕ) (Y : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ),
        Y.PosSemidef → IsSeparableSub (ChannelAmplification T r Y))
    {N : ℕ} (Φ : Fin N → Module.End ℂ (Operator d))
    (hΦ_cp : ∀ i, CompletelyPositive (Φ i))
    (hΦ_eb : ∃ i₀ : Fin N, IsEntanglementBreaking (Φ i₀))
    (T_ppt : Module.End ℂ (Operator d)) (hT_ppt : IsPPT T_ppt)
    (M : ℕ) (hM : 2 * (d - 1) ≤ M) :
    (PartialTranspose X).PosSemidef ∧
    IsPPT T ∧
    (∀ (r : ℕ) (Y : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ),
      Y.PosSemidef →
      IsSeparableSub (ChannelAmplification (compList (List.ofFn Φ)) r Y)) ∧
    (∀ (r : ℕ) (Y : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ),
      Y.PosSemidef →
      IsSeparableSub (ChannelAmplification (T_ppt ^ M) r Y)) ∧
    IsSeparableSub (ChoiMatrix (T_ppt ^ M)) :=
  ⟨isSeparableSub_partialTranspose_posSemidef_lib X hX,
   isPPT_of_isEntanglementBreaking_lib T hT_eb,
   isEntanglementBreaking_ofFn_of_exists_lib Φ hΦ_cp hΦ_eb,
   isEntanglementBreaking_pow_of_le_lib d hd T_ppt hT_ppt M hM,
   choi_pow_isSeparableSub_of_le_lib d hd T_ppt hT_ppt M hM⟩

/-- A positive block matrix with zero lower corner has no off-diagonal action. -/
theorem regression_singular_zero_corner (A : Matrix (Fin 2) (Fin 2) ℂ)
    (B : Matrix (Fin 2) (Fin 3) ℂ)
    (h : (Matrix.fromBlocks A B Bᴴ (0 : Matrix (Fin 3) (Fin 3) ℂ)).PosSemidef)
    (z : Fin 3 → ℂ) : B *ᵥ z = 0 :=
  mulVec_eq_zero_of_posSemidef_fromBlocks h z (Matrix.zero_mulVec z)

/-- The unnormalized model admits the zero operator with Schmidt number zero. -/
theorem regression_zero_schmidt_number :
    schmidtNumber (0 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) = 0 :=
  schmidtNumber_zero

/-! ## 4. Axiom Hygiene Audit (`#guard_msgs`) -/

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_entanglementBreaking' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_entanglementBreaking

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_entanglementBreaking_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_entanglementBreaking_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isSeparable_iff_isSeparableSub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isSeparable_iff_isSeparableSub

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.ebIndex_diagPinchMap_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.ebIndex_diagPinchMap_eq_one

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.ebIndex_traceReplaceMap_of_posSemidef_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.ebIndex_traceReplaceMap_of_posSemidef_eq_one

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.ebIndex_traceReplaceMap_pureState_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.ebIndex_traceReplaceMap_pureState_eq_one

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isPPTMap_depolarizeMix_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isPPTMap_depolarizeMix_one

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.ebIndex_basisPinchMap_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.ebIndex_basisPinchMap_eq_one

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsCompletelyPositive.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsCompletelyPositive.sum

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsCompletelyPositive.sum_smul_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsCompletelyPositive.sum_smul_of_nonneg

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsCompletelyCopositive.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsCompletelyCopositive.sum

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsCompletelyCopositive.sum_smul_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsCompletelyCopositive.sum_smul_of_nonneg

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsPPTMap.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsPPTMap.sum

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsPPTMap.sum_smul_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsPPTMap.sum_smul_of_nonneg

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.sum

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.sum_smul_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.sum_smul_of_nonneg

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_measurePrepareMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_measurePrepareMap

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.ebIndex_measurePrepareMap_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.ebIndex_measurePrepareMap_eq_one

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isPPTMap_measurePrepareMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isPPTMap_measurePrepareMap

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isPPTMap_measurePrepareMap_of_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isPPTMap_measurePrepareMap_of_posSemidef

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.transposeMap_comp_transposeDepolarizeMix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.transposeMap_comp_transposeDepolarizeMix

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isCompletelyCopositive_transposeDepolarizeMix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isCompletelyCopositive_transposeDepolarizeMix

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isCompletelyCopositive_transposeDepolarizeMix_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isCompletelyCopositive_transposeDepolarizeMix_one

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_surrounded_entanglementBreaking' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_surrounded_entanglementBreaking

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.diagPinchMap_entanglementBreaking_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.diagPinchMap_entanglementBreaking_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.diagPinchMap_choi_isSeparableSub_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.diagPinchMap_choi_isSeparableSub_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.traceReplaceMap_entanglementBreaking_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.traceReplaceMap_entanglementBreaking_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.traceReplaceMap_choi_isSeparableSub_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.traceReplaceMap_choi_isSeparableSub_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.basisPinchMap_entanglementBreaking_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.basisPinchMap_entanglementBreaking_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.measurePrepareMap_entanglementBreaking_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.measurePrepareMap_entanglementBreaking_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_surrounded_entanglementBreaking_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.compose_ppt_maps_surrounded_entanglementBreaking_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isSeparable_iff_hasSchmidtNumberLE_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isSeparable_iff_hasSchmidtNumberLE_one

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.HasSchmidtNumberLE.smul_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.HasSchmidtNumberLE.smul_of_nonneg

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.HasSchmidtNumberLE.convex_combination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.HasSchmidtNumberLE.convex_combination

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.HasSchmidtNumberLE.sum_smul_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.HasSchmidtNumberLE.sum_smul_of_nonneg

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.hasSchmidtNumberLE_refMap_comp_ppt_maps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.hasSchmidtNumberLE_refMap_comp_ppt_maps

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.schmidtNumber_refMap_comp_ppt_maps_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.schmidtNumber_refMap_comp_ppt_maps_le

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isSeparable_refMap_comp_ppt_maps_of_hasSchmidtNumberLE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isSeparable_refMap_comp_ppt_maps_of_hasSchmidtNumberLE

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isSeparable_refMap_comp_ppt_maps_of_ref_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isSeparable_refMap_comp_ppt_maps_of_ref_le

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.compose_heterogeneous_ppt_interleaved_entanglementBreaking' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.compose_heterogeneous_ppt_interleaved_entanglementBreaking

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.compose_heterogeneous_ppt_interleaved_post_entanglementBreaking' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.compose_heterogeneous_ppt_interleaved_post_entanglementBreaking

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isSeparableSub_iff_hasSchmidtNumberLE_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isSeparableSub_iff_hasSchmidtNumberLE_one

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isSeparableSub_amplification_comp_ppt_maps_of_ref_le_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isSeparableSub_amplification_comp_ppt_maps_of_ref_le_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.compose_heterogeneous_ppt_interleaved_entanglementBreaking_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.compose_heterogeneous_ppt_interleaved_entanglementBreaking_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.compose_heterogeneous_ppt_interleaved_choi_isSeparableSub_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.compose_heterogeneous_ppt_interleaved_choi_isSeparableSub_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.partialTransposeRef_kronecker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.partialTransposeRef_kronecker

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.partialTransposeRef_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.partialTransposeRef_sum

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsSeparable.partialTransposeRef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsSeparable.partialTransposeRef

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsSeparable.posSemidef_partialTransposeRef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsSeparable.posSemidef_partialTransposeRef

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.isCompletelyCopositive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.isCompletelyCopositive

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.isPPTMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.isPPTMap

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_compList_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_compList_of_mem

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_ofFn_of_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_ofFn_of_exists

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.ebIndex_ofFn_of_exists_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.ebIndex_ofFn_of_exists_eq_one

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsCompletelyPositive.pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsCompletelyPositive.pow

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsPPTMap.pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsPPTMap.pow

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.pow_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.IsEntanglementBreaking.pow_of_le

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_pow_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_pow_of_le

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isSeparableSub_partialTranspose_posSemidef_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isSeparableSub_partialTranspose_posSemidef_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isPPT_of_isEntanglementBreaking_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isPPT_of_isEntanglementBreaking_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_ofFn_of_exists_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_ofFn_of_exists_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_pow_of_le_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.isEntanglementBreaking_pow_of_le_lib

/--
info: 'Qatlib.Papers.PPTCompose26.Composition.choi_pow_isSeparableSub_of_le_lib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qatlib.Papers.PPTCompose26.Composition.choi_pow_isSeparableSub_of_le_lib

end QatlibTests.PPTCompositionRegression
