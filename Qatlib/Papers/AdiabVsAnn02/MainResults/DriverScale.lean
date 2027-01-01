/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Transverse field scales for the symmetric and spike costs

The driver of Eq. (18) in arXiv:quant-ph/0201031v1 counts all triples
containing each physical bit. The nonlocal cost in Section 5 has no such
triple decomposition. Its driver strength is kept as a parameter.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults

open Finset Matrix

/-- A triple containing site i is specified by its two other sites. -/
theorem incident_pair_count {n : ℕ} (i : Fin n) :
    ((univ.erase i).powersetCard 2).card = Nat.choose (n-1) 2 := by
  rw [card_powersetCard, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]

/-- Eq. (18) counts exactly one driver term per choice of the two other sites. -/
theorem incident_driver {n : ℕ} (i : Fin n) :
    spinH0 n = (((univ.erase i).powersetCard 2).card : ℝ) • unitDriver n := by
  rw [incident_pair_count]
  rfl

/-- In the triple model the old field is missing a factor n−2. -/
theorem triple_driver {n : ℕ} (hn : 1 ≤ n) :
    spinH0 n = ((n : ℝ) - 2) • legacyDriver n := by
  rw [spinH0, Nat.cast_choose_two ℝ, Nat.cast_sub hn, Nat.cast_one, legacyDriver, smul_smul]
  congr 1
  ring

/-- Retain the earlier symmetric interpolation for fixed-parameter comparisons. -/
def legacySymmetric (q n : ℕ) (s : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (1 - s) • legacyDriver n + s • symHP q n

/-- Only the initial term changes when switching between the two scales. -/
theorem symmetric_difference (q n : ℕ) (hn : 1 ≤ n) (s : ℝ) :
    symH q n s - legacySymmetric q n s = ((1-s) * ((n:ℝ)-3)) • legacyDriver n := by
  rw [symH, triple_driver hn, legacySymmetric]
  module

/-- The unscaled part is shared with the n ordinary bits of Eq. (42). -/
theorem ordinary_driver (n : ℕ) : unitDriver n = bushB n := rfl

/-- At four sites the correct diagonal entry is six. The earlier field
gave three, while a single clause of unit strength gives two. -/
theorem four_site_drivers :
    spinH0 4 0 0 = 6 ∧ legacyDriver 4 0 0 = 3 ∧ unitDriver 4 0 0 = 2 := by
  norm_num [spinH0, Nat.choose, legacyDriver, unitDriver, spinSx]

/-- The spike path with its original field convention is unchanged. -/
theorem spike_compatibility (n : ℕ) (s : ℝ) :
    spikeH n s = (1 - s) • legacyDriver n + s • spikeHP n := rfl

/-- All field conventions agree on the final spike cost. -/
theorem spike_endpoint (n : ℕ) (d : ℝ) : spikeField n d 1 = spikeHP n := by
  simp [spikeField]

/-- A positive field change acts on both the path parameter and the
energy scale. An equality at a fixed s cannot be inferred from it. -/
theorem spike_reparameterize (n : ℕ) {d s : ℝ} (hd : 0 < d) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    let a := (1-s)*d + s
    0 < a ∧ s / a ∈ Set.Icc (0:ℝ) 1 ∧
      spikeField n d s = a • spikeField n 1 (s/a) := by
  intro a
  have hx := mul_nonneg (sub_nonneg.mpr hs.2) hd.le
  have ha : 0 < a := by
    rcases hs.2.eq_or_lt with h|h
    · simp [a,h]
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hd) hs.1
  refine ⟨ha,⟨div_nonneg hs.1 ha.le,(div_le_one ha).mpr (le_add_of_nonneg_left hx)⟩,?_⟩
  have he : a * (s/a) = s := mul_div_cancel₀ s ha.ne'
  have ht : a * (1 - s/a) = (1-s)*d := by
    rw [mul_sub, mul_one, he]
    dsimp only [a]
    ring
  rw [spikeField, spikeField, one_smul, smul_add, smul_smul, smul_smul, smul_smul, ht, he]

/-- The coefficient in the initial term of the scaled potential of Eq. (24).
Its limit at fixed angle is twice one minus the transverse polarization. -/
theorem driver_coefficient {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (2 / (n:ℝ))^3 * (Nat.choose (n-1) 2 : ℝ) * (n / 2 : ℝ) * (1 - x) =
      2 * (1 - 1 / (n:ℝ)) * (1 - 2 / (n:ℝ)) * (1 - x) := by
  rw [Nat.cast_choose_two ℝ, Nat.cast_sub hn, Nat.cast_one]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults
