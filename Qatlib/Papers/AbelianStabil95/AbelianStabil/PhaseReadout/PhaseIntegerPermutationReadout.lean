/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseIntegerReadoutLaw
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseDyadicBitAssembly
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationFixedBoolean

@[expose] public section

/-!
# Exact permutation readout with integer octants and canonical grid assembly

[Kitaev1995], Theorem 1. The actual Hadamard bits yield integer octants,
a normalized grid numerator, and the fixed-shape rational recovery.
The same full-range source power calls give the original failure bound.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open Qatlib.Papers.TruncTaylor14.PrepareSelectBinary
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Assembles the measured source grid by the Boolean dyadic lift at
all scales, preserving the width of each intermediate register. -/
def phaseIntegerGridAssembly (n s : ℕ) (ω : MultiscalePhaseRecord ((2*n-2)+1) s) :
    PhaseDyadicWires :=
  phaseDyadicBitAssembly (2*n-2) (fun j => phaseSampleOctant s (ω j))

/-- The assembled little-endian grid register consumed by fixed rational recovery. -/
def phaseIntegerGridBits (n s : ℕ) (ω : MultiscalePhaseRecord ((2*n-2)+1) s) : List Bool :=
  (phaseIntegerGridAssembly n s ω).bits

/-- The Boolean grid assembly charges twelve instructions for each lift,
beginning with the integer octant labels already supplied. -/
theorem phase_integer_grid_assembly_cost (n s : ℕ) (ω : MultiscalePhaseRecord ((2*n-2)+1) s) :
    (phaseIntegerGridAssembly n s ω).gates = 12*(2*n-2) :=
  (phase_dyadic_bit_assembly_spec _ _).2.2.2.2

/-- The assembled bits give the normalized representative of the integer
phase estimate on the source grid, in at most `2*n+1` positions. -/
theorem phase_integer_grid_bits_spec (n s : ℕ) (hn : 0 < n)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) :
    let ys := phaseIntegerGridBits n s ω
    let v := integerMultiscalePhaseDecode (2*n-2) s ω
    binomialBitValue ys < permutationPhaseGridSize n ∧ ys.length ≤ 2*n+1 ∧
      ∃ t : ℤ, (binomialBitValue ys : ℚ) / permutationPhaseGridSize n = v+t := by
  let k := 2*n-2
  let M := permutationPhaseGridSize n
  let os := fun j : Fin (k+1) => phaseSampleOctant s (ω j)
  let signed := dyadicOctantNumerator k os
  let value := dyadicCanonicalNumerator k os
  let v := integerMultiscalePhaseDecode k s ω
  have hgridQ : (M : ℚ) = 8*(2 : ℚ)^k := by
    have h := congrArg (fun j : ℕ => (j : ℚ)) (permutation_phase_grid_eq n hn)
    push_cast at h
    exact h.symm
  have hgridZ : (M : ℤ) = 8*(2 : ℤ)^k := by
    have h := congrArg (fun j : ℕ => (j : ℤ)) (permutation_phase_grid_eq n hn)
    push_cast at h
    exact h.symm
  have hv : v = (signed : ℚ)/(M : ℚ) := by
    rw [hgridQ]
    exact dyadic_octant_numerator_spec k os
  have hvalue : value = signed%(M : ℤ) := by
    rw [hgridZ]
    exact dyadic_canonical_numerator_eq k os
  have hfloor : permutationPhaseGridNumerator n v = value.toNat := by
    change (⌊(M : ℚ)*v⌋ % (M : ℤ)).toNat = _
    have hM : (M : ℚ) ≠ 0 := by exact_mod_cast (permutation_phase_grid_size_pos n).ne'
    rw [hv, mul_div_cancel₀ _ hM, Int.floor_intCast, hvalue]
  obtain ⟨hlt, t, ht⟩ := permutation_phase_grid_numerator_correct n v ⟨signed, hv⟩
  rw [hfloor] at hlt ht
  let bits := (phaseDyadicBitAssembly k os).bits
  obtain ⟨hb, hw, _, _, _⟩ := phase_dyadic_bit_assembly_spec k os
  have hbN : binomialBitValue bits = value.toNat := by
    simpa only [Int.toNat_natCast] using congrArg Int.toNat hb
  change binomialBitValue bits < M ∧ bits.length ≤ 2*n+1 ∧
    ∃ a : ℤ, (binomialBitValue bits : ℚ) / M = v+a
  rw [hbN]
  change bits.length = k+3 at hw
  exact ⟨hlt, hw.le.trans (by dsimp only [k]; omega), t, ht⟩

/-- A computable integer decoder from the measured bit record to the
fixed-shape phase output registers. -/
def phaseIntegerPermutationResult (n s : ℕ)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) : PhaseScan :=
  permutationPhaseFixedBoolean n (phaseIntegerGridBits n s ω)

/-- A source-precision integer estimate yields exact rational recovery. -/
theorem phase_integer_permutation_recovers (n s : ℕ) (hn : 0 < n)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) (φ : ℝ) (r : ℚ)
    (hr : 0 ≤ r) (hr1 : r < 1) (hrd : r.den ≤ 2^n)
    (hφ : ∃ k : ℤ, φ = (r : ℝ)+k)
    (hgood : WrappedPhaseWithin ((2 : ℝ)^(-(((2*n-2)+1 : ℕ) : ℤ)-2))
      (integerMultiscalePhaseDecode (2*n-2) s ω : ℝ) φ) :
    (phaseIntegerPermutationResult n s ω).read = some r := by
  let ys := phaseIntegerGridBits n s ω
  let y := binomialBitValue ys
  let M := permutationPhaseGridSize n
  let v := integerMultiscalePhaseDecode (2*n-2) s ω
  obtain ⟨hlt, hlen, t, ht⟩ := phase_integer_grid_bits_spec n s hn ω
  obtain ⟨k, hk⟩ := hφ
  obtain ⟨m, hm⟩ := hgood
  rw [permutation_phase_grid_precision n hn] at hm
  have htR : (y : ℝ)/(M : ℝ) = (v : ℝ)+(t : ℝ) := by
    have h := congrArg (fun j : ℚ => (j : ℝ)) ht
    push_cast at h
    exact h
  apply permutation_phase_fixed_boolean_recovers n ys hn (hlen.trans (by omega)) hlt r hr hr1 hrd
  refine ⟨m-k-t, ?_⟩
  have hh : |(y : ℝ)/(M : ℝ)-(r : ℝ)+((m-k-t : ℤ) : ℝ)| ≤ 1/(M : ℝ) := by
    change |(v : ℝ)-φ+(m : ℝ)| ≤ _ at hm
    rw [htR]
    push_cast
    convert hm using 2
    rw [hk]
    ring
  obtain ⟨hlo, hhi⟩ := abs_le.mp hh
  push_cast at hlo hhi
  apply abs_le.mpr
  constructor
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hlo
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hhi

/-- With the source full-range power experiment, integer-octant decoding
measures the exact permutation eigenphase with failure at most `ε`.
The displayed word counts cover the trial queries and trial gates. -/
theorem permutation_phase_integer_source_readout {I : Type} [Fintype I] [DecidableEq I]
    (n : ℕ) (hn : 0 < n) (embed : I ↪ Reg n) (p : Equiv.Perm I)
    (ψ : QState I) (φ ε : ℝ) (hψ : Normalized ψ)
    (heig : permMatrix p *ᵥ ψ = eigenPhase φ • ψ) (hε : 0 < ε) (hε1 : ε < 1) :
    let l := (2*n-2)+1
    let s := multiscalePhaseSamples l ε
    let r := 2^(2*n)
    let h := permutation_phase_source_power_range n hn
    ∃ phase : ℚ, 0 ≤ phase ∧ phase < 1 ∧ phase.den ≤ 2^n ∧
      (∃ k : ℤ, φ = (phase : ℝ)+k) ∧
      (∑ ω ∈ Finset.univ.filter (fun ω : MultiscalePhaseRecord l s =>
        (phaseIntegerPermutationResult n s ω).read ≠ some phase),
        fullMultiscalePowerRecordMass (permMatrix p) ψ l r s h ω) ≤ ε ∧
      (∑ j : Fin l, ∑ k : Fin (s+s), QueryCount (fullMultiscalePowerTrial I l r s h j k)) = 2*l*s ∧
      (∑ j : Fin l, ∑ k : Fin (s+s), GateCount (fullMultiscalePowerTrial I l r s h j k)) ≤ 10*l*s := by
  classical
  have hne : ψ ≠ 0 := by
    intro hz
    change (∑ i, BornProb ψ i) = 1 at hψ
    simp [hz, BornProb] at hψ
  obtain ⟨r, hr, hr1, hrd, hφ⟩ := permutation_eigenphase_canonical_rational n embed p ψ φ hne heig
  let l := (2*n-2)+1
  let s := multiscalePhaseSamples l ε
  obtain ⟨hprob, hquery, hgates⟩ := lemma10_integer_multiscale_power_readout
    (permMatrix p) ψ φ ε (2*n-2) hψ heig hε hε1
  refine ⟨r, hr, hr1, hrd, hφ, ?_, ?_, ?_⟩
  · simp only [full_multiscale_power_record_mass_eq]
    refine le_trans ?_ hprob
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro ω hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, fun hgood => hw.2
        (phase_integer_permutation_recovers n s hn ω φ r hr hr1 hrd hφ hgood)⟩
    · intro ω _ _
      rw [multiscale_power_record_law (permMatrix p) ψ φ l s hψ heig]
      exact (multiscalePhaseLaw φ l s).nonneg ω
  · simpa only [fullMultiscalePowerTrial, extendWord_queryCount] using hquery
  · simpa only [fullMultiscalePowerTrial, extendWord_gateCount] using hgates

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
