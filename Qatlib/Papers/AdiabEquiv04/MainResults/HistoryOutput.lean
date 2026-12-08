/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockReadout
public import Qatlib.Papers.AdiabEquiv04.MainResults.HistoryPreparation
public import Qatlib.Papers.AdiabEquiv04.MainResults.PhysicalClockTime

@[expose] public section

/-!
# Physical evolution followed by padded clock readout

Claim 3.9 prepares a physical history state up to phase.
Lemma 3.10 of [AharonovEtAl2007Adiabatic] pads the circuit with identity
gates and discards the clock. This composition uses the phase-adjusted
Euclidean error without changing the prepared vector's density matrix.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The final physical vector for the five-local source path, with
interpolation parameter `t / T` and the sign of the source equation. -/
def sourceHistoryEvolution (n L : ℕ) (hL : 2 ≤ L) (gates : GateSeq n) (T : ℝ) :
    Vector (TotalBasis n L) :=
  orderedEvolution (fun t => (-Complex.I) • (sourcePath n L hL gates (t / T)).mat) 0 T *ᵥ
    zeroTotal n L

/-- The matrix of the corrected physical Hamiltonian varies continuously. -/
private theorem physical_history_path_continuous {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) :
    Continuous (fun u => (sourcePath n L hL gates u).mat) := by
  change Continuous (fun u : ℝ => (↑(1 - u) : ℂ) • (Hinit n L hL).mat +
    (u : ℂ) • (sourceFinal n L hL gates).mat)
  fun_prop

/-- The physical Schrödinger evolution in actual time produces a
normalized final vector. -/
theorem source_history_evolution_normalized {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (T : ℝ) : IsNormalized (sourceHistoryEvolution n L hL gates T) := by
  let K := fun t => -((sourcePath n L hL gates (t / T)).mat)
  have hK : Continuous K :=
    ((physical_history_path_continuous hL gates).comp (by fun_prop)).neg
  have hH (t : ℝ) : (K t).IsHermitian := (sourcePath n L hL gates (t / T)).herm.neg
  have hUnit : orderedEvolution (fun t => (-Complex.I) • (sourcePath n L hL gates (t / T)).mat)
      0 T ∈ unitaryGroup (TotalBasis n L) ℂ := by
    simpa only [K, smul_neg, neg_smul] using
      ordered_evolution_hermitian_unitary (TotalBasis n L) K hK hH 0 T
  exact (normSq_isometry _ (Matrix.mem_unitaryGroup_iff'.mp hUnit) _).trans (normSq_zeroTotal n L)

/-- Claim 3.9's state-error bound for the continuous dynamics on the
actual physical interval `[0,T]`. -/
theorem source_history_physical_accuracy {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (T ε : ℝ) (hε : 0 < ε) (hT : 7344 * (L : ℝ) ^ 6 / ε ≤ T) :
    PhaseClose (sourceHistoryEvolution n L hL gates T) (historyState gates) ε := by
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hTpos : 0 < T := (by positivity : 0 < 7344 * (L : ℝ) ^ 6 / ε).trans_le hT
  have he := source_history_adiabatic_duration hL gates T ε hε hT
  rw [schrodinger_physical_time _ (physical_history_path_continuous hL gates) T hTpos.ne'] at he
  exact he

/-- Multiplying a vector by a scalar of squared modulus one preserves
its normalization. -/
private theorem history_phase_normalized {ι : Type} [Fintype ι] (u : Vector ι) (z : ℂ)
    (hz : Complex.normSq z = 1) (hu : IsNormalized u) : IsNormalized (z • u) := by
  simpa only [IsNormalized, normSq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, hz, one_mul]
    using hu

/-- Multiplying by a scalar of squared modulus one preserves the pure
state density matrix. -/
private theorem history_ket_density_phase {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : Vector ι) (z : ℂ) (hz : Complex.normSq z = 1) :
    ketDensity (z • u) = ketDensity u := by
  have hz' : star z * z = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hz, Complex.ofReal_one]
  ext i j
  simp only [ketDensity, Pi.smul_apply, smul_eq_mul, star_mul]
  calc
    _ = (star z * z) * (u i * star (u j)) := by ring
    _ = _ := by rw [hz', one_mul]

/-- Rounding the source padding length at a precision of at most one
retains every gate of the original circuit. -/
private theorem source_padding_length_le (L : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    L ≤ ⌈2 * (L : ℝ) / ε⌉₊ := by
  have hL : 0 ≤ (L : ℝ) := by positivity
  have hdiv : (L : ℝ) ≤ 2 * (L : ℝ) / ε := by
    apply (le_div_iff₀ hε).2
    have h := mul_le_mul_of_nonneg_left hε1 hL
    linarith
  exact_mod_cast hdiv.trans (Nat.le_ceil (2 * (L : ℝ) / ε))

/-- For any positive requested accuracy, running the identity-padded
physical path for the indicated duration and discarding the clock gives
the original qubit circuit's final state within that trace distance.
The padding and evolution use precision at most one. -/
theorem source_padded_adiabatic_readout {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (ε : ℝ) (hε : 0 < ε) :
    let e := min ε 1
    let M := ⌈2 * (L : ℝ) / e⌉₊
    let T := 7344 * (M : ℝ) ^ 6 / (e / 2)
    ∃ hM : 2 ≤ M, StateClose
      (partialTrace (ketDensity (sourceHistoryEvolution n M hM (padGates gates L) T)))
      (alpha gates L) ε := by
  intro e M T
  have he : 0 < e := lt_min hε zero_lt_one
  have he1 : e ≤ 1 := min_le_right _ _
  have he2 : 0 < e / 2 := by positivity
  have hM : 2 ≤ M := hL.trans (source_padding_length_le L e he he1)
  refine ⟨hM, ?_⟩
  let ψ := sourceHistoryEvolution n M hM (padGates gates L) T
  have hψ : IsNormalized ψ := source_history_evolution_normalized hM (padGates gates L) T
  obtain ⟨z, hz, hprep⟩ :=
    source_history_physical_accuracy hM (padGates gates L) T (e / 2) he2 le_rfl
  have hread := padded_prepared_state_readout (L := L) gates e he (z • ψ)
    (history_phase_normalized ψ z hz hψ) hprep
  rw [history_ket_density_phase ψ z hz] at hread
  obtain ⟨hHerm, hclose⟩ := hread
  exact ⟨hHerm, hclose.trans (min_le_left ε 1)⟩

end Qatlib.Papers.AdiabEquiv04.MainResults
