/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.MainResults.OracleLayout
import Qatlib.Concepts.Query.Oracles.QueryModelSpace.SpaceTransport.MaskedBitQueries
import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.AlphabetAdversary

@[expose] public section

/-!
# Exact query lower bounds for cyclic ordered search

[ChildsLee2008], Theorem 2 and Section 3
([arXiv:0708.3396v1](https://arxiv.org/abs/0708.3396v1)), apply the zero-error
adversary lower bound to identifying the cyclic input. The proof uses the
Public bit-oracle progress and the multioutput final progress. A basis
relabeling places the answer bit before the workspace without altering the
native query word, its exact readout, or its query count.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ENNReal

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

open Qatlib.Concepts.QueryModelSpace.SpaceTransport
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GramQueryCore.LowerBoundTools (sourceAdversary sourceAlphabetDelta)
open Qatlib.Concepts.QueryComplexity.AdversarySearch (workspaceBitOracle workspaceBitOracle_unitary)
open Qatlib.Concepts.QueryComplexity.DegreeMethod (multioutput_adversary_actual_final_progress)
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AdversarySrch07.MainResults (ospInput ospDelta ospAdvNeg ospAdvNonneg)
open Qatlib.Papers.AdversarySrch07.MainResults (circleBit)

/-- The Boolean and alphabet-valued versions of the cyclic oracle test the same equality. -/
private theorem circle_bit_eq_iff_input_eq {n : ℕ} (j x y : Fin (2 * n)) :
    circleBit x j = circleBit y j ↔ ospInput n x j = ospInput n y j := by
  unfold circleBit ospInput
  by_cases hx : (x.val + j.val) % (2 * n) < n <;>
    by_cases hy : (y.val + j.val) % (2 * n) < n <;>
    simp [hx, hy]

/-- The bit-oracle filter is the source alphabet difference mask. -/
theorem circle_adv_filter_eq {n : ℕ} (Γ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (j : Fin (2 * n)) :
    advFilter circleBit Γ j = Γ ⊙ ospDelta n j := by
  ext x y
  simp only [advFilter, Matrix.hadamard_apply, ospDelta, sourceAlphabetDelta]
  by_cases h : ospInput n x j = ospInput n y j
  · simp [h, (circle_bit_eq_iff_input_eq j x y).mpr h]
  · have hb : circleBit x j ≠ circleBit y j :=
      fun hEq => h ((circle_bit_eq_iff_input_eq j x y).mp hEq)
    simp [h, hb]

/-- A unit budget on every source mask bounds the maximum in the bit progress estimate. -/
private theorem circle_adv_filter_bound_le_one {n : ℕ}
    (Γ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (hfilter : ∀ j, ‖Γ ⊙ ospDelta n j‖ ≤ 1) :
    advFilterBound circleBit Γ ≤ 1 := by
  have hfold (l : List ℝ) (a : ℝ) (ha : a ≤ 1) (hl : ∀ b ∈ l, b ≤ 1) :
      l.foldl max a ≤ 1 := by
    induction l generalizing a with
    | nil => exact ha
    | cons b l ih =>
        exact ih (max a b) (max_le ha (hl b List.mem_cons_self))
          (fun c hc => hl c (List.mem_cons_of_mem _ hc))
  unfold advFilterBound
  apply hfold _ _ zero_le_one
  intro v hv
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
  rw [circle_adv_filter_eq]
  exact hfilter j

/-- An exact readout of the entire cyclic input bounds every admissible adversary matrix
by twice the actual query count of the workspace bit-oracle word. -/
theorem circle_adversary_witness_le_twice_workspace_count {n : ℕ} (hn : 0 < n)
    {W : Type} [Fintype W] [DecidableEq W]
    (Γ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) (hΓ : Γ.IsHermitian)
    (hzero : ∀ x y, x = y → Γ x y = 0) (hfilter : ∀ j, ‖Γ ⊙ ospDelta n j‖ ≤ 1)
    (C : Circuit ((Fin (2 * n) × Bool) × W)) (ψ : QState ((Fin (2 * n) × Bool) × W))
    (readout : ((Fin (2 * n) × Bool) × W) → Option (Fin (2 * n)))
    (hC : IsUnitaryCircuit C) (hψ : Normalized ψ)
    (hsuccess : ∀ x, MeasureProb (Run (workspaceBitOracle (W := W) (circleBit x)) C ψ)
      (Finset.univ.filter (fun z => readout z = some x)) = 1) :
    ‖Γ‖ ≤ 2 * (QueryCount C : ℝ) := by
  let : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  let states (x : Fin (2 * n)) :=
    Run (workspaceBitOracle (W := W) (circleBit x)) C ψ
  obtain ⟨weight, lam, hw, hlam, _, hstart⟩ :=
    negative_adversary_extreme_eigenvector_and_start (Fin (2 * n)) _ Γ ψ hΓ hψ
  have hrun := advProgress_run_bound (Fin (2 * n)) W (2 * n) circleBit Γ weight C hΓ hw hC
    (fun _ => ψ) (fun _ => hψ)
  change |advProgress Γ weight states - advProgress Γ weight (fun _ => ψ)| ≤ _ at hrun
  rw [hstart] at hrun
  have hout := multioutput_adversary_actual_final_progress (Fin (2 * n)) _
    (Option (Fin (2 * n))) Γ weight states some readout 0 hΓ hw
    (fun x => hC.normalized_run (workspaceBitOracle_unitary (circleBit x)) hψ)
    (fun x y heq => hzero x y (Option.some.inj heq)) (by norm_num) (by norm_num)
    (fun x => by
      have h : MeasureProb (states x) (Finset.univ.filter (fun z => readout z = some x)) = 1 :=
        hsuccess x
      simpa only [sub_zero] using h.ge)
  have hfinal : advProgress Γ weight states = 0 := by
    have hzero' : |advProgress Γ weight states| ≤ 0 := by simpa using hout
    exact abs_eq_zero.mp (le_antisymm hzero' (abs_nonneg _))
  rw [hfinal, zero_sub, abs_neg, hlam] at hrun
  calc
    ‖Γ‖ ≤ 2 * (QueryCount C : ℝ) * advFilterBound circleBit Γ := hrun
    _ ≤ 2 * (QueryCount C : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (circle_adv_filter_bound_le_one Γ hfilter)
        (show 0 ≤ 2 * (QueryCount C : ℝ) by positivity)
      simpa only [mul_one] using h

/-- Every exact workspace bit-oracle circuit bounds the signed source adversary value. -/
theorem osp_adv_neg_le_twice_workspace_query_count {n : ℕ} (hn : 0 < n)
    {W : Type} [Fintype W] [DecidableEq W]
    (C : Circuit ((Fin (2 * n) × Bool) × W)) (ψ : QState ((Fin (2 * n) × Bool) × W))
    (readout : ((Fin (2 * n) × Bool) × W) → Option (Fin (2 * n)))
    (hC : IsUnitaryCircuit C) (hψ : Normalized ψ)
    (hsuccess : ∀ x, MeasureProb (Run (workspaceBitOracle (W := W) (circleBit x)) C ψ)
      (Finset.univ.filter (fun z => readout z = some x)) = 1) :
    ospAdvNeg n ≤ ENNReal.ofReal (2 * (QueryCount C : ℝ)) := by
  unfold ospAdvNeg sourceAdversary
  refine iSup_le fun Γ => ENNReal.ofReal_le_ofReal ?_
  exact circle_adversary_witness_le_twice_workspace_count hn Γ.val Γ.property.1
    Γ.property.2.2.1 Γ.property.2.2.2 C ψ readout hC hψ hsuccess

/-- Every nonnegative witness is a signed witness with the same operator norm. -/
theorem osp_adv_nonneg_le_osp_adv_neg (n : ℕ) : ospAdvNonneg n ≤ ospAdvNeg n := by
  unfold ospAdvNonneg ospAdvNeg sourceAdversary
  refine iSup_le fun Γ => ?_
  exact le_iSup_of_le ⟨Γ.val, Γ.property.1, Γ.property.2.1, Γ.property.2.2.1,
    Γ.property.2.2.2.2⟩ le_rfl

/-- The signed source adversary value is at most twice the actual query count of every
exact circuit in the native circular bit-oracle model. -/
theorem osp_adv_neg_le_twice_native_query_count {n : ℕ} (hn : 0 < n)
    {W : Type} [Fintype W] [DecidableEq W]
    (C : Circuit ((Fin (2 * n) × W) × Bool)) (ψ : QState ((Fin (2 * n) × W) × Bool))
    (readout : ((Fin (2 * n) × W) × Bool) → Option (Fin (2 * n)))
    (hC : IsUnitaryCircuit C) (hψ : Normalized ψ)
    (hsuccess : ∀ x, MeasureProb
      (Run (BitOracleOn (fun z : Fin (2 * n) × W => circleBit x z.1)) C ψ)
      (Finset.univ.filter (fun z => readout z = some x)) = 1) :
    ospAdvNeg n ≤ ENNReal.ofReal (2 * (QueryCount C : ℝ)) := by
  let e := bitOracleWorkspaceEquiv (Fin (2 * n)) W
  let label := readout ∘ e.symm
  have hevent (x : Fin (2 * n)) :
      (Finset.univ.filter fun z => readout z = some x).map e.toEmbedding =
        Finset.univ.filter fun z => label z = some x := by
    ext z
    constructor
    · intro hz
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hz
      have hlabel := (Finset.mem_filter.mp hq).2
      simp [label, hlabel]
    · intro hz
      refine Finset.mem_map.mpr ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
  have hread (x : Fin (2 * n)) :
      MeasureProb (Run (workspaceBitOracle (W := W) (circleBit x)) (relabelCircuit e C)
        (relabelState e ψ)) (Finset.univ.filter (fun z => label z = some x)) = 1 := by
    have h := (run_relabelCircuit_readout e
      (BitOracleOn (fun z : Fin (2 * n) × W => circleBit x z.1)) C ψ
      (Finset.univ.filter (fun z => readout z = some x))).2
    rw [hevent, hsuccess x] at h
    have hm : relabelGate e (BitOracleOn (fun z : Fin (2*n) × W => circleBit x z.1)) =
        workspaceBitOracle (W := W) (circleBit x) := bitOracleOn_fst_reindex (circleBit x)
    simpa only [hm] using h
  have hresources := relabelCircuit_legality_resources e C
  have h := osp_adv_neg_le_twice_workspace_query_count hn (relabelCircuit e C)
    (relabelState e ψ) label (hresources.1.mpr hC) (normalized_relabelState e hψ) hread
  rwa [hresources.2.1] at h

end Qatlib.Papers.AdversarySrch07.AdversarySdp
