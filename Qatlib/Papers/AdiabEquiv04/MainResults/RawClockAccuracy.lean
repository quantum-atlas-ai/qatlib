/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.HistoryOutput
public import Qatlib.Papers.AdiabEquiv04.MainResults.PhysicalPathBounds
public import Qatlib.Papers.AdiabEquiv04.MainResults.RawClockSound
public import Qatlib.Papers.AdiabEquiv04.MainResults.WireRestoreOutput

@[expose] public section

/-!
# Restored output of the renumbered adiabatic simulation

The error of the physical padded path on the normalized layout
persists after wire restoration. Its evolution cost depends on the
gate count, even when some of the normalized slots are unused.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize

/-- The normalized padded physical evolution, followed by the wire
restoration channel, has the stated source readout error and the
physical time-energy bound. The bound measures the evolution itself. -/
theorem restored_padded_cost {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (ε : ℝ) (hε : 0 < ε) :
    let keys := gateKeys L gates
    let m := (normalize keys).1
    let normalized := normalizedSeq (by omega : 0 < L) gates
    let e := min ε 1
    let M := ⌈2 * (L : ℝ) / e⌉₊
    let T := 7344 * (M : ℝ) ^ 6 / (e / 2)
    ∃ hM : 2 ≤ M,
      StateClose (restoreMap n keys
        (partialTrace (ketDensity (sourceHistoryEvolution m M hM (padGates normalized L) T))))
        (alpha gates L) ε ∧
      T * sSup ((fun s : ℝ => ‖(sourcePath m M hM (padGates normalized L) s).mat‖) '' Set.Icc 0 1) ≤
        160613280 * (L : ℝ) ^ 7 / e ^ 8 := by
  intro keys m normalized e M T
  obtain ⟨hM, hRead⟩ := source_padded_adiabatic_readout hL normalized ε hε
  have hState : StateMatch keys (alpha gates L) (alpha normalized L) :=
    prefixes_match gates normalized (seq_at (by omega) gates) L le_rfl
  refine ⟨hM, restore_close keys _ _ hState _ _ hRead, ?_⟩
  have he : 0 < e := lt_min hε zero_lt_one
  have he1 : e ≤ 1 := min_le_right _ _
  have hLr : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hdiv : (L : ℝ) ≤ 2 * (L : ℝ) / e := (le_div_iff₀ he).2 (by
    have h := mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ (L : ℝ))
    linarith)
  have hLM : L ≤ M := by
    change L ≤ ⌈2 * (L : ℝ) / e⌉₊
    exact_mod_cast hdiv.trans (Nat.le_ceil (2 * (L : ℝ) / e))
  have hWidth : (m : ℝ) ≤ 2 * (M : ℝ) := by
    have hm : m = 2 * L := gate_width L gates
    exact_mod_cast hm.le.trans (Nat.mul_le_mul_left 2 hLM)
  have hMbound : (M : ℝ) ≤ 3 * (L : ℝ) / e := by
    have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (L : ℝ) / e)).le
    have hOne : 1 ≤ (L : ℝ) / e := (le_div_iff₀ he).2 (by linarith)
    change (⌈2 * (L : ℝ) / e⌉₊ : ℝ) ≤ _
    linarith only [hc, hOne, show 2 * (L : ℝ) / e = 2 * ((L : ℝ) / e) by ring,
      show 3 * (L : ℝ) / e = 3 * ((L : ℝ) / e) by ring]
  have hT : 0 ≤ T := by dsimp [T]; positivity
  calc
    _ ≤ T * ((m : ℝ) + 3 * M) :=
      mul_le_mul_of_nonneg_left (physical_path_sup_norm_le m M hM (padGates normalized L)) hT
    _ ≤ T * (5 * M) := mul_le_mul_of_nonneg_left (by linarith) hT
    _ = 73440 * (M : ℝ) ^ 7 / e := by
      dsimp [T]
      field_simp [he.ne']
      ring
    _ ≤ 73440 * (3 * (L : ℝ) / e) ^ 7 / e :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMbound 7) (by norm_num)) he.le
    _ = _ := by
      field_simp [he.ne']
      norm_num

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize
