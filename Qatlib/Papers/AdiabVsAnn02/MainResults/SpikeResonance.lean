/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact nodal excitation of the spiked Hamiltonian

The field-dependent parameter is selected algebraically. The
claim about the instantaneous second energy is independent of
whether this parameter minimizes the gap at finite size.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Coherent Matrix Real Set Tunneling
variable {n : ℕ} {d s : ℝ}

/-- Parameter at which the unperturbed mean lies on the spike. -/
def resonance (d : ℝ) := d/(d+√3)

/-- For a positive field this parameter lies strictly inside the
physical interpolation. -/
theorem resonance_mem (hd : 0 < d) : resonance d ∈ Ioo (0:ℝ) 1 := by
  unfold resonance
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (by positivity))⟩

/-- On the resonant ray the one-site scale is twice the terminal
coefficient, independently of the initial field. -/
theorem resonance_scale (hd : 0 < d) :
    scale d (resonance d) = 2*resonance d := by
  have hp := (resonance_mem hd).1
  have he : (1-resonance d)*d = √3*resonance d := by
    unfold resonance
    field_simp
    ring
  apply (sq_eq_sq₀ (by unfold scale; positivity) (by positivity)).mp
  rw [scale_sq,he,mul_pow,sq_sqrt (by norm_num)]
  ring

/-- The associated binomial parameter is exactly one quarter. -/
theorem resonance_bias (hd : 0 < d) : bias d (resonance d) = 1/4 := by
  have hp := (resonance_mem hd).1
  rw [bias,resonance_scale hd]
  field_simp
  ring

/-- The physical spike Hamiltonian has nonpositive off-diagonal
entries for the entire interpolation. -/
theorem off (n : ℕ) (hd : 0 < d) (hs : s ≤ 1) : OffNonpos (spikeField n d s) := by
  intro i j hij
  rw [spikeField,spikeHP,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
    Matrix.smul_apply,diagonal_apply_ne _ hij,smul_zero,add_zero,smul_eq_mul,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs)
    (mul_nonpos_of_nonneg_of_nonpos hd.le (driver_off _ _ _ hij))

/-- Every neighboring edge is strictly negative before the endpoint. -/
theorem negative (hd : 0 < d) (hs : s < 1) (i : Fin n) :
    spikeField n d s i.castSucc i.succ < 0 := by
  have h : i.castSucc ≠ i.succ := by intro hh; have := congrArg Fin.val hh; simp at this
  rw [spikeField,spikeHP,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
    Matrix.smul_apply,diagonal_apply_ne _ h,smul_zero,add_zero,smul_eq_mul,smul_eq_mul]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hs) (mul_neg_of_pos_of_neg hd (driver_step i))

/-- The centered first excitation has a node on the spike. -/
def mode (m w : ℕ) : ℝ := (w:ℝ)-m

private theorem mode_row (m w : ℕ) :
    generator (4*m) (1/4) (mode m) w = mode m w := by
  cases w with
  | zero => simp [generator,mode]; ring
  | succ w =>
    simp only [generator,mode,Nat.succ_sub_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_succ]
    ring

/-- At resonance the same nodal mode is an eigenvector of the
actual matrix, with the full spike present. -/
theorem excitation (hd : 0 < d) (m : ℕ) :
    let s := resonance d
    let v := dress (4*m) (bias d s) (mode m)
    spikeField (4*m) d s *ᵥ v = (offset (4*m) d s+scale d s) • v := by
  intro s v
  have hs := resonance_mem hd
  unfold v s
  rw [transform hd ⟨hs.1.le,hs.2⟩,resonance_bias hd]
  funext i
  have he : wall (4*m) (resonance d) i.val * mode m i.val = 0 := by
    rw [wall,show 4*m/4=m by omega]
    split
    · rename_i h
      simp [mode,h]
    · exact zero_mul _
  simp only [dress,operator,resonance_bias hd,mode_row,he,Pi.smul_apply,smul_eq_mul]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
