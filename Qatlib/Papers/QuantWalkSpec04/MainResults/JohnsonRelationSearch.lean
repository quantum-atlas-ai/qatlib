/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantWalkSpec04.MainResults.Applications
public import Qatlib.Papers.ClawFinding07.MainResults.Spectral.JohnsonSpectrum
public import Qatlib.Concepts.Dynamics.Thermal.QuantumGibbs.FormAlgebra.ExplicitNeighborSetupProgram

/-!
# Relation search on the concrete Johnson walk

The Johnson transition of [Szegedy2004], Section 9, Theorem 3, has the required spectral gap, and its
square-root rows admit a single explicit unitary preparation. Together these supply both
inputs of the corrected relation detector on k-subsets of a set of size N. The
query budget is the one in the relation machine.

## References

* [Szegedy, 2004][Szegedy2004]
-/

@[expose] public section
noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend (JohnsonVertex johnsonSubsetStep)
open Qatlib.Concepts.WalkSearch.ProjectorCS
open Qatlib.Concepts.WalkSearch.TwoLevelLower (SzegedyIsometry)
open Qatlib.Concepts.WalkSearch.CountedWalk (mulVec_ket_column)
open Qatlib.Concepts.QuantumGibbs.FormAlgebra.CertifiedStage.GraphAccessSetup
open Qatlib.Papers.QuantWalkSpec04.MainResults.Applications
open Qatlib.Papers.ClawFinding07.MainResults.Spectral
  (SpectralGapAtLeast johnsonAdj johnsonChain johnsonChain_spectralGap sqNorm)
open scoped BigOperators

namespace Qatlib.Papers.QuantWalkSpec04.MainResults

local instance subsetFintype (N k : ℕ) : Fintype (JohnsonVertex (Fin N) k) :=
  Subtype.fintype _

private theorem subsetStep_eq_johnsonChain {N k : ℕ} (hk : 0 < k) (hkN : k ≤ N) :
    johnsonSubsetStep (Fin N) k = johnsonChain N k := by
  funext s t
  have hc := Finset.card_sdiff_add_card_inter s.val t.val
  have hs := s.property
  have hadj : (s.val ∩ t.val).card = k - 1 ↔ johnsonAdj s t := by
    unfold johnsonAdj
    omega
  simp only [johnsonSubsetStep, johnsonChain, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_sub hkN, hadj]

private theorem gap_of_squared_contraction {I : Type} [Fintype I]
    (P : I → I → ℝ) (δ : ℝ) (hδ : δ ≤ 1) (hgap : SpectralGapAtLeast P δ) :
    SymmetricChainGap P δ := by
  refine ⟨hgap.1, hgap.2.1, ?_⟩
  intro v hv
  let w : I → ℝ := fun i => ∑ j, P i j * v j
  have hc : (∑ i, w i ^ 2) ≤ (1 - δ) ^ 2 * ∑ i, v i ^ 2 :=
    hgap.2.2 v hv
  have hs : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb := mul_nonneg (sub_nonneg.mpr hδ) hs
  have hsq : (∑ i, v i * w i) ^ 2 ≤ ((1 - δ) * ∑ i, v i ^ 2) ^ 2 := by
    calc
      _ ≤ (∑ i, v i ^ 2) * ∑ i, w i ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ v w
      _ ≤ (∑ i, v i ^ 2) * ((1 - δ) ^ 2 * ∑ i, v i ^ 2) :=
        mul_le_mul_of_nonneg_left hc hs
      _ = _ := by ring
  have habs := (sq_le_sq₀ (abs_nonneg (∑ i, v i * w i)) hb).mp
    (by simpa only [sq_abs] using hsq)
  have hq := (le_abs_self (∑ i, v i * w i)).trans habs
  simpa only [w, Finset.mul_sum, mul_assoc] using hq

/-- The detector's actual subset kernel has Rayleigh gap at least `k⁻¹`. -/
theorem johnsonSubsetStep_gap {N k : ℕ} (hk : 2 ≤ k) (hNk : 2 * k ≤ N) :
    SymmetricChainGap (johnsonSubsetStep (Fin N) k) ((k : ℝ)⁻¹) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hδ : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hkR
  have hg := johnsonChain_spectralGap hk hNk
  have hg' : SpectralGapAtLeast (johnsonChain N k) (1 / (k : ℝ)) := by
    let J := JohnsonVertex (Fin N) k
    let inst := subsetFintype N k
    let cl : Fintype J :=
      Qatlib.Papers.ClawFinding07.MainResults.Spectral.johnsonVertexFintype N k
    have heq : cl = inst := Subsingleton.elim _ _
    exact (congrArg (fun i => @SpectralGapAtLeast J i (johnsonChain N k) (1 / (k : ℝ)))
      heq).mp hg
  rw [subsetStep_eq_johnsonChain (by omega) (by omega)]
  apply gap_of_squared_contraction _ _ hδ
  simpa only [one_div] using hg'

private abbrev JohnsonIndex (N k : ℕ) := JohnsonVertex (Fin N) k

private def rowAmplitude (N k : ℕ) (x y : JohnsonIndex N k) : ℂ :=
  Real.sqrt (johnsonSubsetStep (Fin N) k x y)

/-- An explicit block Householder unitary prepares every square-root row of the Johnson
transition while preserving the input vertex. -/
theorem johnsonSubsetStep_preparation {N k : ℕ} (hk : 2 ≤ k) (hNk : 2 * k ≤ N)
    (j : JohnsonVertex (Fin N) k) :
    ∃ U : Matrix (JohnsonVertex (Fin N) k × JohnsonVertex (Fin N) k)
        (JohnsonVertex (Fin N) k × JohnsonVertex (Fin N) k) ℂ,
      U ∈ Matrix.unitaryGroup (JohnsonVertex (Fin N) k × JohnsonVertex (Fin N) k) ℂ ∧
      ∀ x, U *ᵥ TensorState (Ket x) (Ket j) =
        SzegedyIsometry (johnsonSubsetStep (Fin N) k) *ᵥ Ket x := by
  let P := johnsonSubsetStep (Fin N) k
  have hP := (johnsonSubsetStep_gap hk hNk).1
  have hreal (x y : JohnsonIndex N k) : star (rowAmplitude N k x y) =
      rowAmplitude N k x y := Complex.conj_ofReal _
  have hunit (x : JohnsonIndex N k) :
      (∑ y, star (rowAmplitude N k x y) * rowAmplitude N k x y) = 1 := by
    simp_rw [hreal]
    have he (y : JohnsonIndex N k) :
        rowAmplitude N k x y * rowAmplitude N k x y = (P x y : ℂ) := by
      unfold rowAmplitude
      rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (hP.1 x y)]
    simp_rw [he]
    exact_mod_cast hP.2 x
  have hne (x : JohnsonIndex N k) : rowAmplitude N k x j ≠ 1 := by
    intro heq
    change ((Real.sqrt (P x j) : ℂ)) = 1 at heq
    have hr : Real.sqrt (P x j) = 1 := by exact_mod_cast heq
    have hp := Real.sq_sqrt (hP.1 x j)
    rw [hr, one_pow] at hp
    have hd : (1 : ℝ) < (↑(k * (N - k) : ℕ) : ℝ) := by
      exact_mod_cast (show 1 < k * (N - k) from
        lt_of_lt_of_le (by decide : 1 < 2 * 2)
          (Nat.mul_le_mul hk (by omega)))
    have hlt := inv_lt_one_of_one_lt₀ hd
    change (1 : ℝ) = (if (x.val ∩ j.val).card = k - 1 then
      (↑(k * (Fintype.card (Fin N) - k) : ℕ) : ℝ)⁻¹ else 0) at hp
    rw [Fintype.card_fin] at hp
    split at hp
    · exact hlt.ne hp.symm
    · exact one_ne_zero hp
  refine ⟨doubledRowPrep (rowAmplitude N k) j,
    doubledRowPrep_unitary _ _ hreal hunit hne, ?_⟩
  intro x
  rw [doubledRowPrep_frame _ _ (fun y => rowHouseholder_frame _ _ (hreal y) (hunit y) (hne y))]
  funext p
  rw [mulVec_ket_column]
  rfl

/-- Relation search on the concrete Johnson chain has one-sided error, the stated query budget,
and constant acceptance on all inputs with marked fraction at least `ε`. -/
theorem relationSearch_on_johnson_chain {N k : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
    (R : Y → Y → Prop) [DecidableRel R] (hk : 2 ≤ k) (hNk : 2 * k ≤ N)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : RelationSearchMachine (Fin N) Y,
      M.queryBudget ≤ (k : ℝ) + 2000 * Real.sqrt ((k : ℝ) / ε) + 2 ∧
      (∀ f, relationHitProb R f k = 0 → M.acceptProbability f = 0) ∧
      (∀ f, ε ≤ relationHitProb R f k → (1 / 1000 : ℝ) ≤ M.acceptProbability f) := by
  have hkN : k ≤ (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq hkN
  let j : JohnsonVertex (Fin N) k := ⟨S, hS⟩
  let hNonempty : Nonempty (JohnsonVertex (Fin N) k) := ⟨j⟩
  obtain ⟨U, hU, hf⟩ := johnsonSubsetStep_preparation hk hNk j
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  exact relationSearch_of_johnson_gap R k (k : ℝ)⁻¹ ε j U (by omega)
    (inv_le_one_of_one_le₀ hkR) (johnsonSubsetStep_gap hk hNk) le_rfl hε hU hf

end Qatlib.Papers.QuantWalkSpec04.MainResults
