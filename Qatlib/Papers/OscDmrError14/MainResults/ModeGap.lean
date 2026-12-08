/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Lowest excitation in the fixed-end dispersion

The mode energies use the stated dispersion in arXiv:1405.2438v1, Eq. (3).
The finite occupation model expresses excitation energy above the vacuum.
-/

@[expose] public section

open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.OscDmrError14.MainResults.ModeGap

/-- One half of the wave number of the source's finite-chain mode. -/
noncomputable def angle (sites mode : ℕ) : ℝ :=
  (mode : ℝ) * Real.pi / (2 * ((sites : ℝ) + 1))

/-- The frequency in the source's Eq. (3). -/
noncomputable def frequency (sites mode : ℕ) : ℝ :=
  2 * |Real.sin (angle sites mode)|

/-- One excitation at a specified frequency. -/
noncomputable def quantum (hbar : ℝ) (sites mode : ℕ) : ℝ :=
  hbar * frequency sites mode

/-- The gap as printed in the source's Eq. (5). -/
noncomputable def printedGap (hbar : ℝ) (sites : ℕ) : ℝ :=
  hbar * Real.sin (angle sites 1)

/-- The sine arguments for all physical modes belong to the positive monotone half interval. -/
theorem angle_bounds {sites mode : ℕ} (hm : 1 ≤ mode) (h : mode ≤ sites) :
    0 < angle sites mode ∧ angle sites mode ≤ Real.pi / 2 := by
  have hm_pos : 0 < (mode : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hm : 0 < mode)
  have hcast : (mode : ℝ) ≤ sites := by exact_mod_cast h
  have hpos : 0 < (2 * ((sites : ℝ) + 1)) := by positivity
  constructor
  · exact div_pos (mul_pos hm_pos Real.pi_pos) hpos
  · unfold angle
    apply (div_le_iff₀ hpos).2
    have hmul := mul_le_mul_of_nonneg_right
      (show (mode : ℝ) ≤ (sites : ℝ) + 1 by linarith) Real.pi_pos.le
    nlinarith

/-- For a physical mode the sine in Eq. (3) is positive. -/
theorem positive_sine {sites mode : ℕ} (hm : 1 ≤ mode) (h : mode ≤ sites) :
    0 < Real.sin (angle sites mode) := by
  obtain ⟨ha, hb⟩ := angle_bounds hm h
  exact Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])

/-- Among the physical modes the first mode has the smallest excitation quantum. -/
theorem first_mode_min {sites mode : ℕ} {hbar : ℝ} (hh : 0 ≤ hbar)
    (hm : 1 ≤ mode) (h : mode ≤ sites) :
    quantum hbar sites 1 ≤ quantum hbar sites mode := by
  have hcast : (1 : ℝ) ≤ (mode : ℝ) := by exact_mod_cast hm
  have ha : angle sites 1 ≤ angle sites mode := by
    unfold angle
    simpa only [Nat.cast_one] using div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcast Real.pi_pos.le)
      (show 0 ≤ (2 * ((sites : ℝ) + 1)) by positivity)
  have hfirst := positive_sine (le_refl 1) (hm.trans h)
  have hmode := positive_sine hm h
  have hz := (angle_bounds (le_refl 1) (hm.trans h)).1
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] :
    -(Real.pi / 2) ≤ angle sites 1) (angle_bounds hm h).2 ha
  simpa [quantum, frequency, abs_of_pos hfirst, abs_of_pos hmode] using
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)) hh

/-- The lowest quantum from Eq. (3) is twice the expression printed in Eq. (5). -/
theorem gap_twice_printed {sites : ℕ} (hs : 0 < sites) (hbar : ℝ) :
    quantum hbar sites 1 = 2 * printedGap hbar sites := by
  rw [quantum, frequency, printedGap, abs_of_pos (positive_sine (le_refl 1) hs)]
  ring

/-- A positive Planck scale makes the discrepancy with the printed gap strict. -/
theorem printed_gap_strict {sites : ℕ} {hbar : ℝ} (hs : 0 < sites) (hh : 0 < hbar) :
    printedGap hbar sites < quantum hbar sites 1 := by
  have hpos : 0 < printedGap hbar sites :=
    mul_pos hh (positive_sine (le_refl 1) hs)
  rw [gap_twice_printed hs]
  linarith

/-- Energy above the vacuum for finite occupation numbers in the source's normal modes. -/
noncomputable def excitation (hbar : ℝ) (sites : ℕ) (occupation : Fin sites → ℕ) : ℝ :=
  ∑ mode, (occupation mode : ℝ) * quantum hbar sites (mode.val + 1)

/-- Every nonvacuum occupation costs at least one quantum in the lowest mode. -/
theorem excitation_lower_bound {sites : ℕ} {hbar : ℝ} (hh : 0 ≤ hbar)
    {occupation : Fin sites → ℕ} (hn : ∃ mode, 0 < occupation mode) :
    quantum hbar sites 1 ≤ excitation hbar sites occupation := by
  obtain ⟨mode, hmode⟩ := hn
  have hquant (index : Fin sites) : 0 ≤ quantum hbar sites (index.val + 1) :=
    mul_nonneg hh (mul_nonneg (by norm_num) (abs_nonneg _))
  have ho : (1 : ℝ) ≤ (occupation mode : ℝ) := by exact_mod_cast hmode
  calc
    quantum hbar sites 1 ≤ quantum hbar sites (mode.val + 1) :=
      first_mode_min hh (by omega) mode.isLt
    _ ≤ (occupation mode : ℝ) * quantum hbar sites (mode.val + 1) := by
      simpa using mul_le_mul_of_nonneg_right ho (hquant mode)
    _ ≤ excitation hbar sites occupation :=
      Finset.single_le_sum
        (fun index _ => mul_nonneg (Nat.cast_nonneg _) (hquant index))
        (Finset.mem_univ mode)

/-- Occupying only the first mode attains the lower bound. -/
theorem excitation_attains {sites : ℕ} (hs : 0 < sites) (hbar : ℝ) :
    ∃ occupation : Fin sites → ℕ,
      (∃ mode, 0 < occupation mode) ∧ excitation hbar sites occupation = quantum hbar sites 1 := by
  let first : Fin sites := ⟨0, hs⟩
  refine ⟨fun mode => if mode = first then 1 else 0, ⟨first, by simp⟩, ?_⟩
  simp [excitation, first, apply_ite (fun x : ℕ => (x : ℝ))]

/-- Count the basis labels for a left block, one central site and a right block. -/
theorem superblock_size (left centre right : ℕ) :
    Fintype.card (Fin left × Fin centre × Fin right) = left * centre * right := by
  simp [Fintype.card_prod, mul_assoc]

/-- The one-site superblocks with uniform ranks eight and ten have sizes 512 and 1000. -/
theorem printed_basis_sizes :
    Fintype.card (Fin 8 × Fin 8 × Fin 8) = 512 ∧
    Fintype.card (Fin 10 × Fin 10 × Fin 10) = 1000 ∧ (8 : ℕ) * 8 = 64 := by
  rw [superblock_size, superblock_size]
  norm_num

end Qatlib.Papers.OscDmrError14.MainResults.ModeGap
