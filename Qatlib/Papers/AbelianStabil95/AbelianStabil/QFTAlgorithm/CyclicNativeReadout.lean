/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.LocalReflectionGates
public import Qatlib.Concepts.Circuit.Words.CircuitLang.QueryWords

@[expose] public section

/-!
# Exact error transport in a native reversible phase readout

[Kitaev1995], Section 5, Theorem 2. The native circuit concatenates
a trial bank, the label copy, and the actual reversed adjoint bank.
The squared error after uncomputing equals the copy error with
the trial record still present.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- The forward bank, label copy and reverse bank on one physical register. -/
def cyclicNativeReadoutWord {N : ℕ} (gs : List (ReflectionGate N)) (C : Circuit (Reg N)) :
    Circuit (Reg N) :=
  reflectionCompile gs ++ C ++ reflectionCompile (reflectionAdjoint gs)

/-- A local reflection-gate word is a unitary circuit whenever its gates are legal. -/
private theorem cyclic_reflection_word_unitary {N : ℕ} (gs : List (ReflectionGate N))
    (hgs : reflectionLegal gs) : IsUnitaryCircuit (reflectionCompile gs) := by
  induction gs with
  | nil => simp [reflectionCompile]
  | cons g gs ih =>
    simp only [reflectionCompile,List.map_cons,isUnitaryCircuit_gate]
    exact ⟨reflectionGateMatrix_mem_unitary (hgs g List.mem_cons_self),
      ih (fun g hg => hgs g (List.mem_cons_of_mem _ hg))⟩

/-- The phased readout is unitary. Its only possible queries are
those already in the label copy, and it uses the counted bank twice. -/
theorem cyclic_native_readout_resources {N : ℕ} (gs : List (ReflectionGate N))
    (hgs : reflectionLegal gs) (C : Circuit (Reg N)) (hC : IsUnitaryCircuit C) :
    IsUnitaryCircuit (cyclicNativeReadoutWord gs C) ∧
    QueryCount (cyclicNativeReadoutWord gs C) = QueryCount C ∧
    GateCount (cyclicNativeReadoutWord gs C) = 2*gs.length+GateCount C := by
  refine ⟨?_,?_,?_⟩
  · simp only [cyclicNativeReadoutWord,isUnitaryCircuit_append]
    exact ⟨⟨cyclic_reflection_word_unitary gs hgs,hC⟩,
      cyclic_reflection_word_unitary _ (reflectionAdjoint_legal gs hgs)⟩
  · simp [cyclicNativeReadoutWord,queryCount_append,queryCount_reflectionCompile]
  · simp only [cyclicNativeReadoutWord,gateCount_append,gateCount_reflectionCompile,reflectionAdjoint_length]
    omega

/-- The computational-basis embedding specified by an injective address map. -/
def cyclicBasisState {I J : Type} [Fintype I] [DecidableEq J]
    (e : I ↪ J) (v : QState I) : QState J :=
  ∑ a, v a • Ket (e a)

/-- Squared distances are preserved by encoding both vectors in
the same injective physical basis. -/
theorem cyclic_basis_state_distance_sq {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (e : I ↪ J) (v w : QState I) :
    ∑ x, ‖cyclicBasisState e v x - cyclicBasisState e w x‖^2 =
      ∑ i, ‖v i - w i‖^2 := by
  classical
  have hAt (f : QState I) (i : I) : cyclicBasisState e f (e i) = f i := by
    simp [cyclicBasisState,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Qatlib.Foundations.PureStateMath.Ket,e.injective.eq_iff,mul_ite]
  have hOff (f : QState I) (j : J) (h : j ∉ (Finset.univ : Finset I).image e) :
      cyclicBasisState e f j = 0 := by
    have hn (i : I) : j ≠ e i := fun he => h (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he.symm⟩)
    simp [cyclicBasisState,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Qatlib.Foundations.PureStateMath.Ket,hn]
  let f := fun j => ‖cyclicBasisState e v j - cyclicBasisState e w j‖^2
  have hr : ∑ j ∈ (Finset.univ : Finset I).image e, f j = ∑ j, f j :=
    Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by simp [f,hOff v j hj,hOff w j hj])
  change ∑ j, f j = _
  rw [← hr,Finset.sum_image (fun _ _ _ _ he => e.injective he)]
  simp only [f,hAt]

/-- Undoing the bank after copying incurs exactly the copy distance
on the actual bank outputs of the input and ideal states. -/
theorem cyclic_native_readout_error_sq {N : ℕ} (gs : List (ReflectionGate N))
    (hgs : reflectionLegal gs) (C : Circuit (Reg N)) (x y : QState (Reg N)) :
    ∑ j, ‖Run 1 (cyclicNativeReadoutWord gs C) x j - y j‖^2 =
      ∑ j, ‖Run 1 C (Run 1 (reflectionCompile gs) x) j -
        Run 1 (reflectionCompile gs) y j‖^2 := by
  let B := reflectionProgramMatrix gs
  let u := Run 1 C (Run 1 (reflectionCompile gs) x)
  have hB := reflectionProgramMatrix_unitary gs hgs
  have hB' : Bᴴ ∈ Matrix.unitaryGroup (Reg N) ℂ := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem hB
  have hBB : Bᴴ*B = 1 := Matrix.mem_unitaryGroup_iff'.mp hB
  have hclear : ApplyGate Bᴴ (ApplyGate B y) = y := by
    rw [← applyGate_mul,hBB,applyGate_one]
  have herr : Run 1 (cyclicNativeReadoutWord gs C) x - y =
      ApplyGate Bᴴ (u-ApplyGate B y) := by
    rw [cyclicNativeReadoutWord,run_append,run_append,run_reflectionCompile,
      reflectionAdjoint_matrix gs hgs]
    change ApplyGate Bᴴ u-y = _
    calc
      _ = ApplyGate Bᴴ u - ApplyGate Bᴴ (ApplyGate B y) :=
        congrArg (fun v : QState (Reg N) => ApplyGate Bᴴ u-v) hclear.symm
      _ = _ := (Matrix.mulVec_sub Bᴴ u (ApplyGate B y)).symm
  change ∑ j, ‖(Run 1 (cyclicNativeReadoutWord gs C) x-y) j‖^2 = _
  rw [herr]
  simp_rw [← Complex.normSq_eq_norm_sq]
  change ∑ j, Complex.normSq ((Bᴴ *ᵥ (u-ApplyGate B y)) j) = _
  rw [sum_normSq_mulVec_of_mem_unitaryGroup hB' _,
    show Run 1 (reflectionCompile gs) y = ApplyGate B y from run_reflectionCompile gs y]
  rfl

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
