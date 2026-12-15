/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspCoordinateLabels
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseSourceResource
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.OneShotChebyshev

@[expose] public section

/-!
# Joint character-label row for the source orbit

[Kitaev1995], Section 4. Each actual coordinate permutation uses the
physical permutation phase readout on the same normalized character
eigenstate. The measured product row has a possible failure symbol
and places mass at least one minus the sum of coordinate errors on
the input character. Power queries are still queries to the
coordinate shift in this part of the construction.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Concepts.HspRecovery.AbelianSampling
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Foundations.PureStateMath
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The finite record of the measured trials for all source coordinates. -/
abbrev AspSourceJointRecord (k n : ℕ) (ε : ℝ) :=
  Fin k → MultiscalePhaseRecord ((2*n-2)+1) (multiscalePhaseSamples ((2*n-2)+1) ε)

/-- The measured record distribution for one source character. -/
def aspSourceJointRecordLaw {k : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (n : ℕ) (ε : ℝ) (χ : AddChar (AspSourceQuotient k a) ℂ) :
    FinDist (AspSourceJointRecord k n ε) :=
  let l := (2*n-2)+1
  let s := multiscalePhaseSamples l ε
  independentSampleLaw (fun j => multiscalePhaseLaw (aspSourceCharacterLabel a χ j : ℝ) l s)

/-- The coordinates of the product row are the Born laws of the
actual source-range permutation-power trial words. -/
theorem asp_source_joint_record_born {k : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (n : ℕ) (hn : 0 < n) (ε : ℝ) (χ : AddChar (AspSourceQuotient k a) ℂ)
    (ω : AspSourceJointRecord k n ε) :
    let l := (2*n-2)+1
    let s := multiscalePhaseSamples l ε
    let r := 2^(2*n)
    let h := permutation_phase_source_power_range n hn
    (aspSourceJointRecordLaw a n ε χ).prob ω =
      ∏ j, fullMultiscalePowerRecordMass (permMatrix (aspSourceCoordinatePerm k a j))
        (orbitFourierVec (AspSourceQuotient k a) χ) l r s h (ω j) := by
  let l := (2*n-2)+1
  let s := multiscalePhaseSamples l ε
  let r := 2^(2*n)
  let h := permutation_phase_source_power_range n hn
  let ψ := orbitFourierVec (AspSourceQuotient k a) χ
  change (∏ j, (multiscalePhaseLaw (aspSourceCharacterLabel a χ j : ℝ) l s).prob (ω j)) = _
  apply Finset.prod_congr rfl
  intro j _
  have he := asp_source_coordinate_eigen a j χ
  rw [asp_source_label_eigenphase a χ j] at he
  rw [full_multiscale_power_record_mass_eq, multiscale_power_record_law _ ψ _ l s
    (asp_source_character_normalized a χ) he]

/-- One physical coordinate readout returns the character's exact
rational eigenphase outside an event of probability at most epsilon. -/
theorem asp_source_coordinate_miss {k : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (n : ℕ) (hn : 0 < n) (embed : I ↪ Reg n)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (χ : AddChar (AspSourceQuotient k a) ℂ) (j : Fin k) :
    let l := (2*n-2)+1
    let s := multiscalePhaseSamples l ε
    let label := aspSourceCharacterLabel a χ j
    eventMass (multiscalePhaseLaw (label : ℝ) l s)
      (fun ω => phaseSourcePhysicalResult n s ω ≠ some label) ≤ ε := by
  let l := (2*n-2)+1
  let s := multiscalePhaseSamples l ε
  let r := 2^(2*n)
  let h := permutation_phase_source_power_range n hn
  let label := aspSourceCharacterLabel a χ j
  let p := aspSourceCoordinatePerm k a j
  let ψ := orbitFourierVec (AspSourceQuotient k a) χ
  have he : permMatrix p *ᵥ ψ = eigenPhase (label : ℝ) • ψ := by
    have h := asp_source_coordinate_eigen a j χ
    rw [asp_source_label_eigenphase a χ j] at h
    exact h
  obtain ⟨t, ht₀, ht₁, _, ⟨m, ht⟩, hbad, _, _, _⟩ :=
    permutation_phase_physical_source_readout n hn (aspSourceOrbitEncoding k n embed a) p ψ
      (label : ℝ) ε (asp_source_character_normalized a χ) he hε hε1
  obtain ⟨hl₀, hl₁⟩ := asp_source_label_range a χ j
  have ht₀' : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht₀
  have ht₁' : (t : ℝ) < 1 := by exact_mod_cast ht₁
  have hl₀' : (0 : ℝ) ≤ (label : ℝ) := by exact_mod_cast hl₀
  have hl₁' : (label : ℝ) < 1 := by exact_mod_cast hl₁
  have hmR : (-1 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 1 := by
    constructor <;> linarith only [ht, ht₀', ht₁', hl₀', hl₁']
  have hmZ : (-1 : ℤ) < m ∧ m < 1 := by
    exact_mod_cast hmR
  have hm : m = 0 := by omega
  rw [hm, Int.cast_zero, add_zero] at ht
  have hEq : t = label := by exact_mod_cast ht.symm
  rw [hEq] at hbad
  change (∑ ω ∈ Finset.univ.filter (fun ω : MultiscalePhaseRecord l s =>
    phaseSourcePhysicalResult n s ω ≠ some label), (multiscalePhaseLaw (label : ℝ) l s).prob ω) ≤ ε
  calc
    _ = ∑ ω ∈ Finset.univ.filter (fun ω : MultiscalePhaseRecord l s =>
      phaseSourcePhysicalResult n s ω ≠ some label), fullMultiscalePowerRecordMass (permMatrix p) ψ l r s h ω := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [full_multiscale_power_record_mass_eq, multiscale_power_record_law _ ψ _ l s
        (asp_source_character_normalized a χ) he]
    _ ≤ _ := hbad

/-- Interprets a complete output coordinate vector as a character,
with an explicit failure symbol when it has no character label. -/
def aspSourceReadoutCharacter {k : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (n : ℕ) (ε : ℝ) (ω : AspSourceJointRecord k n ε) :
    Option (AddChar (AspSourceQuotient k a) ℂ) :=
  let s := multiscalePhaseSamples ((2*n-2)+1) ε
  if h : ∃ η : AddChar (AspSourceQuotient k a) ℂ,
     ∀ j, phaseSourcePhysicalResult n s (ω j) = some (aspSourceCharacterLabel a η j)
  then some (Classical.choose h) else none

/-- A character is returned exactly when all physical output
coordinates equal its label. -/
theorem asp_source_readout_character_iff {k : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (n : ℕ) (ε : ℝ) (ω : AspSourceJointRecord k n ε)
    (χ : AddChar (AspSourceQuotient k a) ℂ) :
    let s := multiscalePhaseSamples ((2*n-2)+1) ε
    aspSourceReadoutCharacter a n ε ω = some χ ↔
      ∀ j, phaseSourcePhysicalResult n s (ω j) = some (aspSourceCharacterLabel a χ j) := by
  let s := multiscalePhaseSamples ((2*n-2)+1) ε
  let accepts := fun η : AddChar (AspSourceQuotient k a) ℂ =>
    ∀ j, phaseSourcePhysicalResult n s (ω j) = some (aspSourceCharacterLabel a η j)
  change (if h : ∃ η, accepts η then some (Classical.choose h) else none) = some χ ↔ accepts χ
  split
  · rename_i h
    constructor
    · intro hEq
      exact (Option.some.inj hEq) ▸ Classical.choose_spec h
    · intro hx
      apply congrArg some
      apply asp_source_label_injective (k := k) a
      funext j
      exact Option.some.inj (((Classical.choose_spec h) j).symm.trans (hx j))
  · rename_i h
    constructor
    · intro hf
      contradiction
    · intro hx
      exact False.elim (h ⟨χ, hx⟩)

/-- The miss event of the joint source row costs at most one error
budget for each coordinate. -/
theorem asp_source_joint_miss_le {k : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (n : ℕ) (hn : 0 < n) (embed : I ↪ Reg n)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (χ : AddChar (AspSourceQuotient k a) ℂ) :
    eventMass (aspSourceJointRecordLaw a n ε χ)
      (fun ω => aspSourceReadoutCharacter a n ε ω ≠ some χ) ≤ k*ε := by
  let l := (2*n-2)+1
  let s := multiscalePhaseSamples l ε
  let p := aspSourceJointRecordLaw a n ε χ
  let E := fun (j : Fin k) (ω : AspSourceJointRecord k n ε) =>
    phaseSourcePhysicalResult n s (ω j) ≠ some (aspSourceCharacterLabel a χ j)
  have hiff (ω : AspSourceJointRecord k n ε) :
      (aspSourceReadoutCharacter a n ε ω ≠ some χ) ↔ ∃ j, E j ω := by
    change (¬ aspSourceReadoutCharacter a n ε ω = some χ) ↔ ∃ j, E j ω
    have h := asp_source_readout_character_iff a n ε ω χ
    dsimp only at h
    rw [h, not_forall]
  have hmarg (j : Fin k) : eventMass p (E j) ≤ ε := by
    let ev := fun ω : MultiscalePhaseRecord l s =>
      phaseSourcePhysicalResult n s ω ≠ some (aspSourceCharacterLabel a χ j)
    have hm : eventMass p (E j) = eventMass (multiscalePhaseLaw (aspSourceCharacterLabel a χ j : ℝ) l s) ev := by
      change eventMass (aspSourceJointRecordLaw a n ε χ) (fun ω => ev (ω j)) = _
      rw [show eventMass (aspSourceJointRecordLaw a n ε χ) (fun ω => ev (ω j)) =
        ∑ ω ∈ Finset.univ.filter (fun ω => ev (ω j)), (aspSourceJointRecordLaw a n ε χ).prob ω from rfl,
        ← expect_indicator_eq_filter_sum]
      unfold aspSourceJointRecordLaw
      exact (independentSampleLaw_expect_coord
        (fun i : Fin k => multiscalePhaseLaw (aspSourceCharacterLabel a χ i : ℝ) l s) j
        (fun x => if ev x then 1 else 0)).trans (expect_indicator_eq_filter_sum _ ev)
    rw [hm]
    exact asp_source_coordinate_miss a n hn embed ε hε hε1 χ j
  have hfilter : Finset.univ.filter (fun ω => aspSourceReadoutCharacter a n ε ω ≠ some χ) =
      Finset.univ.filter (fun ω => ∃ j, E j ω) := by
    ext ω
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hiff ω
  change (∑ ω ∈ Finset.univ.filter (fun ω => aspSourceReadoutCharacter a n ε ω ≠ some χ),
    p.prob ω) ≤ _
  rw [hfilter]
  calc
    _ ≤ ∑ j, eventMass p (E j) := fintype_union_bound_mass p.prob p.nonneg E
    _ ≤ ∑ _j : Fin k, ε := Finset.sum_le_sum fun j _ => hmarg j
    _ = k*ε := by simp

/-- Rows include one failure outcome and sum to one, with all mass
coming from the actual physical coordinate results. -/
def aspSourceConditionalRow {k : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (n : ℕ) (ε : ℝ) (χ : AddChar (AspSourceQuotient k a) ℂ) :
    FinDist (Option (AddChar (AspSourceQuotient k a) ℂ)) where
  prob η := eventMass (aspSourceJointRecordLaw a n ε χ) (fun ω => aspSourceReadoutCharacter a n ε ω = η)
  nonneg η := Finset.sum_nonneg fun ω _ => (aspSourceJointRecordLaw a n ε χ).nonneg ω
  sum_one := by
    let p := aspSourceJointRecordLaw a n ε χ
    change (∑ η : Option (AddChar (AspSourceQuotient k a) ℂ),
      ∑ ω ∈ Finset.univ.filter (fun ω => aspSourceReadoutCharacter a n ε ω = η), p.prob ω) = 1
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun ω _ => ?_).trans p.sum_one
    rw [Finset.sum_eq_single (aspSourceReadoutCharacter a n ε ω)]
    · simp
    · intro η _ h
      simp [Ne.symm h]
    · simp

/-- Every conditional row has the source diagonal lower bound. -/
theorem asp_source_conditional_row_diagonal {k : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (n : ℕ) (hn : 0 < n) (embed : I ↪ Reg n)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (χ : AddChar (AspSourceQuotient k a) ℂ) :
    1-k*ε ≤ (aspSourceConditionalRow a n ε χ).prob (some χ) := by
  have hm := asp_source_joint_miss_le a n hn embed ε hε hε1 χ
  have h := eventMass_compl (aspSourceJointRecordLaw a n ε χ)
    (fun ω => aspSourceReadoutCharacter a n ε ω = some χ)
  change eventMass (aspSourceJointRecordLaw a n ε χ)
    (fun ω => aspSourceReadoutCharacter a n ε ω = some χ) +
      eventMass (aspSourceJointRecordLaw a n ε χ)
        (fun ω => aspSourceReadoutCharacter a n ε ω ≠ some χ) = 1 at h
  change _ ≤ eventMass (aspSourceJointRecordLaw a n ε χ)
    (fun ω => aspSourceReadoutCharacter a n ε ω = some χ)
  linarith only [hm, h]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
