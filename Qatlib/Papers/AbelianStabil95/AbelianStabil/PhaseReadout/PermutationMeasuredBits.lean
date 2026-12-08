/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PermutationPhaseBoolean
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.SourcePermutationPowerReadout
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-!
# The measured grid register for exact permutation phase recovery

[Kitaev1995], Theorem 1. An integer version of the dyadic lift produces
little-endian bits for the grid numerator. The Boolean decoder reads this
register from the actual finite Hadamard record. The local classical gate
bound begins at this register.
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

/-- The signed numerator of the dyadic interval decoder on the grid of
size `8 * 2^n`. Each lift computes its rounded shift by integer division. -/
def dyadicOctantNumerator : (n : ℕ) → (Fin (n+1) → Fin 8) → ℤ
  | 0, s => (s 0).val
  | n+1, s =>
    let M := 8 * (2 : ℤ)^n
    let y := dyadicOctantNumerator n (fun j => s j.succ)
    let shift := (((s 0).val + 2 : ℤ) * (2 * (2 : ℤ)^n) - y) / M
    y + M * shift

/-- The integer decoder evaluates exactly the same dyadic point as the
rational interval decoder, including lifts outside the canonical period. -/
theorem dyadic_octant_numerator_spec (n : ℕ) (s : Fin (n+1) → Fin 8) :
    decodeDyadicOctants n s = (dyadicOctantNumerator n s : ℚ) / (8 * (2 : ℚ)^n) := by
  induction n with
  | zero => simp [decodeDyadicOctants, dyadicOctantNumerator, octantCenter]
  | succ n ih =>
    let M : ℕ := 8 * 2^n
    let y := dyadicOctantNumerator n (fun j => s j.succ)
    let a : ℤ := ((s 0).val + 2 : ℤ) * (2 * (2 : ℤ)^n) - y
    have hM : (M : ℚ) = 8 * (2 : ℚ)^n := by norm_num [M]
    have hMI : (M : ℤ) = 8 * (2 : ℤ)^n := by norm_num [M]
    have hM0 : (M : ℚ) ≠ 0 := by rw [hM]; positivity
    have h := ih (fun j => s j.succ)
    rw [← hM] at h
    change decodeDyadicOctants n (fun j => s j.succ) = (y : ℚ) / M at h
    rw [decodeDyadicOctants, liftDyadicEstimate, h, octantCenter, dyadicOctantNumerator]
    have harg : 2 * ((s 0).val : ℚ) / 8 - (y : ℚ) / M + 1 / 2 = (a : ℚ) / M := by
      dsimp only [a]
      push_cast
      rw [hM]
      field_simp
      ring
    have hfloor : ⌊2 * (((s 0).val : ℚ) / 8) - (y : ℚ) / M + 1 / 2⌋ = a / (M : ℤ) := by
      rw [← mul_div_assoc, harg, Rat.floor_intCast_div_natCast]
    have hden : 8 * (2 : ℚ)^(n+1) = (M : ℚ)*2 := by
      rw [pow_succ, hM]
      ring
    rw [hfloor, hden, ← hMI]
    change ((y : ℚ) / M + ((a / (M : ℤ) : ℤ) : ℚ)) / 2 =
      ((y + (M : ℤ) * (a / (M : ℤ)) : ℤ) : ℚ) / ((M : ℚ) * 2)
    push_cast
    field_simp

/-- The measured-grid bits obtained from the cosine and sine record of all
source trials. The signed dyadic lift is reduced modulo the grid size. -/
noncomputable def permutationMeasuredBits (n s : ℕ)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) : List Bool :=
  let os := fun j => octantLabel (eigenphaseDecode s (ω j))
  ((dyadicOctantNumerator (2*n-2) os % (permutationPhaseGridSize n : ℤ)).toNat).bits

/-- The measured register represents the source's canonical grid residue
and fits into `2*n+1` bits for every actual measurement record. -/
theorem permutation_measured_bits_spec (n s : ℕ) (hn : 0 < n)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) :
    let ys := permutationMeasuredBits n s ω
    let v := multiscalePhaseDecode (2*n-2) s ω
    binomialBitValue ys = permutationPhaseGridNumerator n v ∧
      binomialBitValue ys < permutationPhaseGridSize n ∧ ys.length ≤ 2*n+1 ∧
      ∃ t : ℤ, (binomialBitValue ys : ℚ) / permutationPhaseGridSize n = v + t := by
  let os := fun j : Fin ((2*n-2)+1) => octantLabel (eigenphaseDecode s (ω j))
  let b := dyadicOctantNumerator (2*n-2) os
  let M := permutationPhaseGridSize n
  let v := multiscalePhaseDecode (2*n-2) s ω
  have hgrid : (M : ℚ) = 8 * (2 : ℚ)^(2*n-2) := by
    have h := congrArg (fun t : ℕ => (t : ℚ)) (permutation_phase_grid_eq n hn)
    push_cast at h
    exact h.symm
  have hv : v = (b : ℚ) / (M : ℚ) := by
    rw [hgrid]
    exact dyadic_octant_numerator_spec _ os
  have hM0 : (M : ℚ) ≠ 0 := by
    exact_mod_cast (permutation_phase_grid_size_pos n).ne'
  have hnume : permutationPhaseGridNumerator n v = (b % (M : ℤ)).toNat := by
    unfold permutationPhaseGridNumerator
    change (⌊(M : ℚ)*v⌋ % (M : ℤ)).toNat = _
    rw [hv, mul_div_cancel₀ _ hM0, Int.floor_intCast]
  obtain ⟨hb, t, ht⟩ := permutation_phase_grid_numerator_correct n v ⟨b, hv⟩
  let ys := permutationMeasuredBits n s ω
  change binomialBitValue ys = permutationPhaseGridNumerator n v ∧
    binomialBitValue ys < M ∧ ys.length ≤ 2*n+1 ∧
      ∃ t : ℤ, (binomialBitValue ys : ℚ) / M = v + t
  have he : ys = (permutationPhaseGridNumerator n v).bits := by
    change ((b % (M : ℤ)).toNat).bits = _
    rw [hnume]
  rw [he, binomial_bit_value_bits, Nat.size_eq_bits_len]
  exact ⟨rfl, hb, Nat.size_le.mpr hb, t, ht⟩

/-- The counted continued fraction decoder applied to the actual measured
record, with its output interpreted as a rational phase. -/
noncomputable def permutationPhaseBooleanResult (n s : ℕ)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) : PhaseScan :=
  permutationPhaseBoolean n (permutationMeasuredBits n s ω)

/-- Every actual record gives exactly the original rational readout result.
The bound charges the classical Boolean recovery beginning at its measured
numerator register. -/
theorem permutation_phase_boolean_result_spec (n s : ℕ) (hn : 0 < n)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) :
    let k := 2*n+2
    let f := 4*n+2
    let w := k*(f+1)
    let b := permutationPhaseBooleanResult n s ω
    b.read = permutationPhaseReadoutResult n s ω ∧
      b.gates ≤ f*(22*k^2+k) + (f+1)*f*(11*w^2+15*w) +
        (f+1)*(22*w^2+81*w+15) + 16*w+2 := by
  obtain ⟨he, hlt, hlen, _⟩ := permutation_measured_bits_spec n s hn ω
  have h := permutation_phase_boolean_spec n (permutationMeasuredBits n s ω) hlt
    (hlen.trans (by omega))
  exact ⟨h.1.trans (congrArg (permutationPhaseCfDecode n) he), h.2⟩

/-- Within the source precision window the actual measured registers
satisfy the wrapped rational recovery test for the exact phase. -/
theorem permutation_phase_measured_boolean_recovers (n s : ℕ) (hn : 0 < n)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) (φ : ℝ) (r : ℚ)
    (hr : 0 ≤ r) (hr1 : r < 1) (hrd : r.den ≤ 2^n)
    (hφ : ∃ k : ℤ, φ = (r : ℝ) + k)
    (hgood : WrappedPhaseWithin ((2 : ℝ)^(-(((2*n-2)+1 : ℕ) : ℤ)-2))
      (multiscalePhaseDecode (2*n-2) s ω : ℝ) φ) :
    (permutationPhaseBooleanResult n s ω).read = some r := by
  let ys := permutationMeasuredBits n s ω
  let y := binomialBitValue ys
  let M := permutationPhaseGridSize n
  let v := multiscalePhaseDecode (2*n-2) s ω
  obtain ⟨_, hlt, hlen, t, ht⟩ := permutation_measured_bits_spec n s hn ω
  obtain ⟨k, hk⟩ := hφ
  obtain ⟨m, hm⟩ := hgood
  rw [permutation_phase_grid_precision n hn] at hm
  have htR : (y : ℝ) / (M : ℝ) = (v : ℝ) + (t : ℝ) := by
    have h := congrArg (fun z : ℚ => (z : ℝ)) ht
    push_cast at h
    exact h
  apply permutation_phase_boolean_recovers n ys hn (hlen.trans (by omega)) hlt r hr hr1 hrd
  refine ⟨m-k-t, ?_⟩
  have hh : |(y : ℝ) / (M : ℝ) - (r : ℝ) + ((m-k-t : ℤ) : ℝ)| ≤ 1/(M : ℝ) := by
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

/-- The Boolean decoder on the original power-gate record has failure mass
at most `ε` and retains the exact count of source power-gate calls. -/
theorem permutation_phase_source_boolean_readout {I : Type} [Fintype I] [DecidableEq I]
    (n : ℕ) (hn : 0 < n) (embed : I ↪ Reg n) (p : Equiv.Perm I)
    (ψ : QState I) (φ ε : ℝ) (hψ : Normalized ψ)
    (heig : permMatrix p *ᵥ ψ = eigenPhase φ • ψ) (hε : 0 < ε) (hε1 : ε < 1) :
    let l := (2*n-2)+1
    let s := multiscalePhaseSamples l ε
    let r := 2^(2*n)
    let h := permutation_phase_source_power_range n hn
    ∃ phase : ℚ, 0 ≤ phase ∧ phase < 1 ∧ phase.den ≤ 2^n ∧
      (∃ k : ℤ, φ = (phase : ℝ) + k) ∧
      (∑ ω ∈ Finset.univ.filter (fun ω : MultiscalePhaseRecord l s =>
        (permutationPhaseBooleanResult n s ω).read ≠ some phase),
        fullMultiscalePowerRecordMass (permMatrix p) ψ l r s h ω) ≤ ε ∧
      (∑ j : Fin l, ∑ k : Fin (s+s), QueryCount (fullMultiscalePowerTrial I l r s h j k)) =
        2*l*s := by
  obtain ⟨phase, hp0, hp1, hpB, hφ, hprob, hquery⟩ :=
    permutation_phase_source_power_readout n hn embed p ψ φ ε hψ heig hε hε1
  exact ⟨phase, hp0, hp1, hpB, hφ, by
    simpa only [(permutation_phase_boolean_result_spec n _ hn _).1] using hprob, hquery⟩

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
