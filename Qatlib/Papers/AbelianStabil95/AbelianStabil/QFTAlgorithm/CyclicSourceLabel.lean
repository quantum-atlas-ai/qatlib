/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.ShiftSpectrum
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseSourceResource
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

/-!
# Recovering the cyclic label from the source trial record

[Kitaev1995], Sections 3.2 and 5, Equations (22)–(23). The positive
Fourier label is the negation of the measured eigenphase times the
modulus. The fixed-modulus recovery rule acts on the existing physical
Bernoulli trial record and its certified rational decoder.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.HspRecovery.AbelianSampling
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- The exact representative in the unit rational interval of
the eigenphase of the positive-frequency Fourier vector. -/
def cyclicCanonicalPhase {q : ℕ} (a : ZMod q) : ℚ := ((-a).val : ℚ) / (q : ℚ)

/-- The rule for recovering a cyclic label from a rational readout. -/
def cyclicLabelOfPhase (q : ℕ) (r : ℚ) : ZMod q := -(⌊(q : ℚ)*r⌋ : ZMod q)

/-- The exact rational eigenphase decodes to the original positive label. -/
theorem cyclic_label_of_canonical_phase {q : ℕ} [NeZero q] (a : ZMod q) :
    cyclicLabelOfPhase q (cyclicCanonicalPhase a) = a := by
  have hq : (q : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have h : (q : ℚ)*cyclicCanonicalPhase a = ((-a).val : ℚ) := by
    unfold cyclicCanonicalPhase
    field_simp
  rw [cyclicLabelOfPhase, h, Int.floor_natCast, Int.cast_natCast,
    ZMod.natCast_zmod_val, neg_neg]

/-- The forward shift is the actual permutation by one, and its
phase for this Fourier vector is the canonical rational above. -/
theorem cyclic_canonical_phase_eigenstate {q : ℕ} [NeZero q] (a : ZMod q) :
    let labels := (AddChar.zmodAddEquiv (n := q)).toEquiv
    let ψ := fun b => characterQFT (ZMod q) labels b a
    permMatrix (Equiv.addRight (1 : ZMod q)) *ᵥ ψ =
      eigenPhase (cyclicCanonicalPhase a : ℝ) • ψ := by
  let labels := (AddChar.zmodAddEquiv (n := q)).toEquiv
  change orbitRegMatrix (ZMod q) (1 : ZMod q) *ᵥ
    (fun b => characterQFT (ZMod q) labels b a) = _
  rw [characterQFT_shift_eigen]
  have he : labels a (-(1 : ZMod q)) = eigenPhase (cyclicCanonicalPhase a : ℝ) := by
    change ZMod.stdAddChar (a * -(1 : ZMod q)) = _
    rw [mul_neg, mul_one, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    unfold cyclicCanonicalPhase eigenPhase
    push_cast
    congr 1
    ring
  rw [he]

/-- All normalized character columns are eligible for the physical
phase readout on unit input states. -/
theorem cyclic_character_column_normalized {q : ℕ} [NeZero q] (a : ZMod q) :
    Normalized (fun b => characterQFT (ZMod q) (AddChar.zmodAddEquiv (n := q)).toEquiv b a) := by
  let χ := AddChar.zmodAddEquiv (n := q) a
  change Normalized (orbitFourierVec (ZMod q) χ)
  apply (normalized_iff_inner_self _).mpr
  have h := (orbitFourierBasisSubgoal (ZMod q)).1 χ χ
  simpa using h

/-- The classical label associated to the rational output of the
existing physical record decoder, preserving a failure outcome. -/
def cyclicLabelFromRecord (q n s : ℕ) (ω : MultiscalePhaseRecord ((2*n-2)+1) s) :
    Option (ZMod q) :=
  (phaseSourcePhysicalResult n s ω).map (cyclicLabelOfPhase q)

/-- On an input Fourier state, the exact source trial law and the
physical rational decoder yield the original cyclic label except
with probability at most the prescribed error. -/
theorem cyclic_label_from_source_readout {q : ℕ} [NeZero q] (n : ℕ) (hn : 0 < n)
    (embed : ZMod q ↪ Reg n) (a : ZMod q) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) :
    let l := (2*n-2)+1
    let s := multiscalePhaseSamples l ε
    let r := 2^(2*n)
    let h := permutation_phase_source_power_range n hn
    let p := Equiv.addRight (1 : ZMod q)
    let ψ := fun b => characterQFT (ZMod q) (AddChar.zmodAddEquiv (n := q)).toEquiv b a
    (∑ ω ∈ Finset.univ.filter (fun ω : MultiscalePhaseRecord l s =>
      cyclicLabelFromRecord q n s ω ≠ some a),
      fullMultiscalePowerRecordMass (permMatrix p) ψ l r s h ω) ≤ ε := by
  let l := (2*n-2)+1
  let s := multiscalePhaseSamples l ε
  let r := 2^(2*n)
  let h := permutation_phase_source_power_range n hn
  let p := Equiv.addRight (1 : ZMod q)
  let ψ := fun b => characterQFT (ZMod q) (AddChar.zmodAddEquiv (n := q)).toEquiv b a
  let w := cyclicCanonicalPhase a
  obtain ⟨z,hz0,hz1,_,⟨k,hk⟩,hbad,_,_,_⟩ :=
    permutation_phase_physical_source_readout n hn embed p ψ (w : ℝ) ε
      (cyclic_character_column_normalized a) (cyclic_canonical_phase_eigenstate a) hε hε₁
  have hw0 : (0 : ℝ) ≤ w := by
    unfold w cyclicCanonicalPhase
    positivity
  have hw1 : (w : ℝ) < 1 := by
    have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
    have hv : ((-a).val : ℝ) < q := by exact_mod_cast (-a).val_lt
    change (((((-a).val : ℚ) / (q : ℚ)) : ℚ) : ℝ) < 1
    push_cast
    exact (div_lt_one hq).mpr hv
  have hz0' : (0 : ℝ) ≤ z := by exact_mod_cast hz0
  have hz1' : (z : ℝ) < 1 := by exact_mod_cast hz1
  have hkl : (-1 : ℝ) < k := by linarith only [hk, hw0, hz1']
  have hku : (k : ℝ) < 1 := by linarith only [hk, hw1, hz0']
  have hkl' : (-1 : ℤ) < k := by exact_mod_cast hkl
  have hku' : k < (1 : ℤ) := by exact_mod_cast hku
  have hk0 : k = 0 := by omega
  have hreal : (w : ℝ) = (z : ℝ) := by simpa [hk0] using hk
  have hsame : w = z := by exact_mod_cast hreal
  have hsubset : (Finset.univ.filter (fun ω : MultiscalePhaseRecord l s =>
      cyclicLabelFromRecord q n s ω ≠ some a)) ⊆
      Finset.univ.filter (fun ω => phaseSourcePhysicalResult n s ω ≠ some z) := by
    intro ω hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    intro he
    apply hw
    rw [cyclicLabelFromRecord, he, ← hsame, Option.map_some, cyclic_label_of_canonical_phase a]
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsubset ?_).trans hbad
  intro ω _ _
  unfold fullMultiscalePowerRecordMass
  exact Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun t _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
