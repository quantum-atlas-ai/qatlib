/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.HistoryOutput
public import Qatlib.Papers.AdiabEquiv04.MainResults.RawClockSound
public import Qatlib.Papers.AdiabEquiv04.MainResults.WireRestoreMap

@[expose] public section

/-!
# The physical path preserves the normalized circuit's zero-idle support

The corrected physical evolution remains in the legal history span.
Each padded prefix has zero amplitude outside the normalized wire
support. Consequently, restoration of the actual output uses only
its supported action.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize

/-- The actual physical evolution is a linear combination of history
vectors, with the reduced clock evolution as its coordinates. -/
theorem physical_in_span {n M : ℕ} (hM : 2 ≤ M) (gs : GateSeq n) (T : ℝ) :
    ∃ v : Fin (M + 1) → ℂ,
      sourceHistoryEvolution n M hM gs T = historyEmbedding (L := M) gs *ᵥ v := by
  let V := historyEmbedding (L := M) gs
  let x : Fin (M + 1) → ℂ := Pi.single 0 1
  let A := fun t : ℝ => (-Complex.I) • (sourcePath n M hM gs (t / T)).mat
  let B := fun t : ℝ => (-Complex.I) • (HS0 M (t / T)).mat
  have hA : Continuous A := by
    change Continuous fun t : ℝ => (-Complex.I) •
      (((↑(1 - t / T) : ℂ) • (Hinit n M hM).mat) + ((↑(t / T) : ℂ) • (sourceFinal n M hM gs).mat))
    fun_prop
  have hB : Continuous B := by
    change Continuous fun t : ℝ => (-Complex.I) •
      (((↑(1 - t / T) : ℂ) • S0Init M) + ((↑(t / T) : ℂ) • S0Final M))
    fun_prop
  have hV (t : ℝ) : A t * V = V * B t := by
    dsimp only [A, B, V]
    rw [Matrix.smul_mul, Matrix.mul_smul, source_path_history_intertwines hM gs]
  have hStart : V *ᵥ x = zeroTotal n M := by
    dsimp [x, V]
    rw [Matrix.mulVec_single_one]
    exact gamma_zero n M gs
  refine ⟨orderedEvolution B 0 T *ᵥ x, ?_⟩
  change orderedEvolution A 0 T *ᵥ zeroTotal n M = _
  rw [← hStart, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ordered_evolution_intertwines A B hA hB V hV]

/-- Unused normalized slots are still zero after the actual
identity-padded physical evolution. -/
theorem padded_target_zero {n L M : ℕ} (hL : 2 ≤ L) (hM : 2 ≤ M)
    (gates : GateSeq n) (T : ℝ)
    (p : TotalBasis (normalize (gateKeys L gates)).1 M)
    (hp : ¬ TargetZero n (gateKeys L gates) p.1) :
    sourceHistoryEvolution _ M hM
      (padGates (normalizedSeq (by omega : 0 < L) gates) L) T p = 0 := by
  let gs := normalizedSeq (by omega : 0 < L) gates
  let padded := padGates gs L
  obtain ⟨v, hv⟩ := physical_in_span hM padded T
  change sourceHistoryEvolution _ M hM padded T p = 0
  rw [hv, Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro t _
  have hz : alpha padded t.val p.1 = 0 := by
    change alpha (padGates gs L) t.val p.1 = 0
    rw [padded_prefix_state]
    exact (prefixes_match gates gs (seq_at (by omega) gates)
      (min t.val L) (min_le_right _ _)).targetZero p.1 hp
  change gamma padded t p * v t = 0
  simp [gamma, hz]

/-- Tracing out the clock keeps the output density supported on
the zero-idle normalized basis. -/
theorem padded_reduct_zero {n L M : ℕ} (hL : 2 ≤ L) (hM : 2 ≤ M)
    (gates : GateSeq n) (T : ℝ) (x y : CompBasis (normalize (gateKeys L gates)).1)
    (hx : ¬ TargetZero n (gateKeys L gates) x) :
    partialTrace (ketDensity (sourceHistoryEvolution _ M hM
      (padGates (normalizedSeq (by omega : 0 < L) gates) L) T)) x y = 0 := by
  unfold partialTrace ketDensity
  apply Finset.sum_eq_zero
  intro t _
  rw [padded_target_zero hL hM gates T (x, t) hx, zero_mul]

/-- On the actual physical output, wire restoration is only the
supported basis relabeling and the addition of original zero idle wires. -/
theorem padded_restore_action {n L M : ℕ} (hL : 2 ≤ L) (hM : 2 ≤ M) (gates : GateSeq n) (T : ℝ) :
    let table := gateKeys L gates
    let ρ := partialTrace (ketDensity (sourceHistoryEvolution _ M hM
      (padGates (normalizedSeq (by omega : 0 < L) gates) L) T))
    restoreMap n table ρ = restoreOp n table * ρ * (restoreOp n table)ᴴ := by
  intro table ρ
  classical
  have hreset (k : CompBasis (normalize table).1) : resetOp n table k * ρ = 0 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hk : TargetZero n table k
    · simp [resetOp, hk]
    · by_cases hz : z = k
      · subst z
        have he : ρ k y = 0 := padded_reduct_zero hL hM gates T k y hk
        rw [he, mul_zero]
      · simp [resetOp, hk, hz]
  unfold restoreMap MatrixMap.of_kraus
  rw [LinearMap.sum_apply, Fintype.sum_option]
  change restoreOp n table * ρ * (restoreOp n table)ᴴ +
    (∑ k, resetOp n table k * ρ * (resetOp n table k)ᴴ) = _
  have hsum : (∑ k, resetOp n table k * ρ * (resetOp n table k)ᴴ) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [hreset k, Matrix.zero_mul]
  rw [hsum, add_zero]

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize
