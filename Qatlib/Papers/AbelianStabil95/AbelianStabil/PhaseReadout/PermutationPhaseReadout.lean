/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.MultiscalePowerReadout
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationPhaseContinuedFraction
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.RationalRecovery

@[expose] public section

/-!
# Exact permutation eigenphase readout

[Kitaev1995], Theorem 1. A permutation on a subset of the binary register
has bounded-denominator eigenphases. The multiscale power readout produces
the dyadic grid point used by the executable continued fraction decoder.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The numerator of a measured rational on the source grid, reduced
modulo the grid denominator. -/
def permutationPhaseGridNumerator (n : ℕ) (v : ℚ) : ℕ :=
  (⌊(permutationPhaseGridSize n : ℚ) * v⌋ % (permutationPhaseGridSize n : ℤ)).toNat

/-- Normalizing a grid point leaves its phase modulo one fixed and produces
a numerator smaller than the denominator. -/
theorem permutation_phase_grid_numerator_correct (n : ℕ) (v : ℚ)
    (hv : ∃ m : ℤ, v = (m : ℚ) / (permutationPhaseGridSize n : ℚ)) :
    permutationPhaseGridNumerator n v < permutationPhaseGridSize n ∧
      ∃ t : ℤ, (permutationPhaseGridNumerator n v : ℚ) / permutationPhaseGridSize n = v + t := by
  let M := permutationPhaseGridSize n
  let y := permutationPhaseGridNumerator n v
  have hM : (0 : ℤ) < M := by exact_mod_cast permutation_phase_grid_size_pos n
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  obtain ⟨m, hm⟩ := hv
  have hfloor : ⌊(M : ℚ) * v⌋ = m := by
    rw [hm, mul_div_cancel₀ _ hMq, Int.floor_intCast]
  have hr : (y : ℤ) = m % (M : ℤ) := by
    change ((⌊(M : ℚ) * v⌋ % (M : ℤ)).toNat : ℤ) = _
    rw [hfloor, Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')]
  constructor
  · have hlt : (y : ℤ) < (M : ℤ) := by rw [hr]; exact Int.emod_lt_of_pos _ hM
    exact_mod_cast hlt
  · refine ⟨-(m / (M : ℤ)), ?_⟩
    have h := Int.emod_add_mul_ediv m (M : ℤ)
    rw [← hr] at h
    have hQ := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at hQ
    change (y : ℚ) / (M : ℚ) = v + ((-(m / (M : ℤ)) : ℤ) : ℚ)
    rw [hm, Int.cast_neg]
    apply (div_eq_iff hMq).mpr
    rw [add_mul, div_mul_cancel₀ _ hMq]
    linear_combination hQ

/-- A permutation on a finite set embedded in the source binary register
has a canonical rational eigenphase of denominator at most `2^n`. -/
theorem permutation_eigenphase_canonical_rational {I : Type} [Fintype I] [DecidableEq I]
    (n : ℕ) (embed : I ↪ Reg n) (p : Equiv.Perm I) (ψ : QState I) (φ : ℝ)
    (hne : ψ ≠ 0) (heig : permMatrix p *ᵥ ψ = eigenPhase φ • ψ) :
    ∃ r : ℚ, 0 ≤ r ∧ r < 1 ∧ r.den ≤ 2^n ∧ ∃ k : ℤ, φ = (r : ℝ) + k := by
  obtain ⟨q, hq, hqI, hpow⟩ := permutationEigenvalueBoundedRoot p ψ (eigenPhase φ) hne heig
  obtain ⟨m, hm⟩ := (eigenPhase_pow_eq_one_iff φ q).mp hpow
  have hqB : q ≤ 2^n := hqI.trans (by
    rw [← card_reg]
    exact Fintype.card_le_of_injective embed embed.injective)
  let a := m % (q : ℤ)
  let r : ℚ := (a : ℚ) / q
  have hqi : (0 : ℤ) < q := by exact_mod_cast hq
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  have ha0 : 0 ≤ a := Int.emod_nonneg _ hqi.ne'
  have haq : a < (q : ℤ) := Int.emod_lt_of_pos _ hqi
  have hr0 : 0 ≤ r := div_nonneg (by exact_mod_cast ha0) hqQ.le
  have hr1 : r < 1 := (div_lt_one hqQ).2 (by exact_mod_cast haq)
  have hdvd : r.den ∣ q := by
    have hh := Rat.den_dvd a (q : ℤ)
    simpa only [Rat.divInt_eq_div, Int.cast_natCast, Int.natCast_dvd_natCast, r] using hh
  refine ⟨r, hr0, hr1, (Nat.le_of_dvd hq hdvd).trans hqB, m / (q : ℤ), ?_⟩
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.emod_add_mul_ediv m (q : ℤ))
  change ((a + (q : ℤ) * (m / (q : ℤ)) : ℤ) : ℝ) = (m : ℝ) at h
  push_cast at h
  dsimp only [r]
  push_cast
  apply (mul_right_cancel₀ hqR)
  rw [add_mul, div_mul_cancel₀ _ hqR, mul_comm φ]
  linear_combination hm - h

/-- The source grid size is the denominator of the dyadic decoder at
`2*n-1` levels. -/
theorem permutation_phase_grid_eq (n : ℕ) (hn : 0 < n) :
    8 * 2^(2*n-2) = permutationPhaseGridSize n := by
  unfold permutationPhaseGridSize
  rw [show 2*n+1 = (2*n-2)+3 by omega, pow_add]
  ring

/-- The multiscale precision at `2*n-1` levels is one mesh step on the
source grid. -/
theorem permutation_phase_grid_precision (n : ℕ) (hn : 0 < n) :
    (2 : ℝ)^(-(((2*n-2)+1 : ℕ) : ℤ)-2) = 1 / (permutationPhaseGridSize n : ℝ) := by
  rw [show -(((2*n-2)+1 : ℕ) : ℤ)-2 = -((2*n+1 : ℕ) : ℤ) by omega,
    _root_.zpow_neg, _root_.zpow_natCast]
  simp [permutationPhaseGridSize, one_div]

/-- The deterministic classical output computed from the measured
multiscale record. -/
noncomputable def permutationPhaseReadoutResult (n s : ℕ)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) : Option ℚ :=
  permutationPhaseCfDecode n
    (permutationPhaseGridNumerator n (multiscalePhaseDecode (2*n-2) s ω))

/-- A successful multiscale readout gives the exact canonical phase after
the executable continued fraction recovery. -/
theorem permutation_phase_readout_decode_correct (n s : ℕ) (hn : 0 < n)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) (φ : ℝ) (r : ℚ)
    (hr : 0 ≤ r) (hr1 : r < 1) (hrd : r.den ≤ 2^n)
    (hφ : ∃ k : ℤ, φ = (r : ℝ) + k)
    (hgood : WrappedPhaseWithin ((2 : ℝ)^(-(((2*n-2)+1 : ℕ) : ℤ)-2))
      (multiscalePhaseDecode (2*n-2) s ω : ℝ) φ) :
    permutationPhaseReadoutResult n s ω = some r := by
  let v := multiscalePhaseDecode (2*n-2) s ω
  let y := permutationPhaseGridNumerator n v
  have hv : ∃ m : ℤ, v = (m : ℚ) / (permutationPhaseGridSize n : ℚ) := by
    obtain ⟨m, hm⟩ := decode_dyadic_octants_grid (2*n-2)
      (fun j => octantLabel (eigenphaseDecode s (ω j)))
    refine ⟨m, hm.trans ?_⟩
    have he := congrArg (fun z : ℕ => (z : ℚ)) (permutation_phase_grid_eq n hn)
    push_cast at he
    rw [he]
  obtain ⟨hy, t, ht⟩ := permutation_phase_grid_numerator_correct n v hv
  obtain ⟨k, hk⟩ := hφ
  obtain ⟨m, hm⟩ := hgood
  rw [permutation_phase_grid_precision n hn] at hm
  have htR : (y : ℝ) / (permutationPhaseGridSize n : ℝ) = (v : ℝ) + (t : ℝ) := by
    have h := congrArg (fun z : ℚ => (z : ℝ)) ht
    push_cast at h
    exact h
  apply permutation_phase_cf_decode_correct n y hn hy r hr hr1 hrd
  refine ⟨m - k - t, ?_⟩
  have hh : |(y : ℝ) / permutationPhaseGridSize n - (r : ℝ) + ((m - k - t : ℤ) : ℝ)| ≤
      1 / (permutationPhaseGridSize n : ℝ) := by
    change |(v : ℝ) - φ + (m : ℝ)| ≤ _ at hm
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

/-- The permutation readout returns the canonical rational eigenphase
with failure probability at most `ε`. This statement uses the dyadic address
range of the measured trials and the actual continued fraction scan. -/
theorem permutation_phase_power_readout {I : Type} [Fintype I] [DecidableEq I]
    (n : ℕ) (hn : 0 < n) (embed : I ↪ Reg n) (p : Equiv.Perm I)
    (ψ : QState I) (φ ε : ℝ) (hψ : Normalized ψ)
    (heig : permMatrix p *ᵥ ψ = eigenPhase φ • ψ) (hε : 0 < ε) (hε1 : ε < 1) :
    let l := (2*n-2)+1
    let s := multiscalePhaseSamples l ε
    ∃ r : ℚ, 0 ≤ r ∧ r < 1 ∧ r.den ≤ 2^n ∧ (∃ k : ℤ, φ = (r : ℝ) + k) ∧
      (∑ ω ∈ Finset.univ.filter (fun ω : MultiscalePhaseRecord l s =>
        permutationPhaseReadoutResult n s ω ≠ some r),
          multiscalePowerRecordMass (permMatrix p) ψ l s ω) ≤ ε ∧
      (∑ j : Fin l, ∑ k : Fin (s+s), QueryCount (multiscalePowerTrial I l s j k)) = 2*l*s := by
  classical
  have hne : ψ ≠ 0 := by
    intro hz
    change (∑ i, BornProb ψ i) = 1 at hψ
    simp [hz, BornProb] at hψ
  obtain ⟨r, hr, hr1, hrd, hφ⟩ := permutation_eigenphase_canonical_rational n embed p ψ φ hne heig
  let l := (2*n-2)+1
  let s := multiscalePhaseSamples l ε
  refine ⟨r, hr, hr1, hrd, hφ, ?_, (multiscale_power_word_counts I l s).1⟩
  have hprob := (lemma10_multiscale_power_readout (permMatrix p) ψ φ ε (2*n-2)
    hψ heig hε hε1).1
  refine le_trans ?_ hprob
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ω hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, fun hgood => hw.2
      (permutation_phase_readout_decode_correct n s hn ω φ r hr hr1 hrd hφ hgood)⟩
  · intro ω _ _
    rw [multiscale_power_record_law (permMatrix p) ψ φ l s hψ heig]
    exact (multiscalePhaseLaw φ l s).nonneg ω

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
