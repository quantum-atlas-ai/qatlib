/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeNorm

@[expose] public section

/-!
# Drive and time-energy norms of the three-local path

In the proof of [AharonovEtAl2007Adiabatic], Theorem 3.15, printed
p. 20, the illegal-clock penalty cancels in the drive and contributes
to the supremum Hamiltonian norm used in Definition 2.2.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The derivative matrix of the original penalized affine interpolation. -/
def sourceThreeDrive {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (J : ℝ) :
    Matrix (TotalBasis n L) (TotalBasis n L) ℂ :=
  (sourcePathThree n L hL gates J 1).mat - (sourcePathThree n L hL gates J 0).mat

/-- The actual three-local path is its initial matrix plus the parameter
times the drive. -/
theorem source_three_matrix_affine {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (J s : ℝ) :
    (sourcePathThree n L hL gates J s).mat =
      (sourcePathThree n L hL gates J 0).mat + s • sourceThreeDrive hL gates J := by
  ext i j
  simp only [sourceThreeDrive, sourcePathThree, Hamiltonian.path, Hamiltonian.add,
    Hamiltonian.realSmul, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_zero, Complex.ofReal_one, Complex.real_smul]
  ring

/-- The common penalty cancels from the drive, which has norm at most
twice the bound on the unpenalized Hamiltonian. -/
theorem source_three_drive_norm {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (J : ℝ) :
    ‖sourceThreeDrive hL gates J‖ ≤ 2 * ((n : ℝ) + 2 * L) := by
  have he : sourceThreeDrive hL gates J = sourceThreeDrive hL gates 0 := by
    unfold sourceThreeDrive
    rw [← source_three_add_penalty hL gates J 1, ← source_three_add_penalty hL gates J 0]
    change (_ + (Jclock n L hL J).mat) - (_ + (Jclock n L hL J).mat) = _
    abel
  rw [he]
  unfold sourceThreeDrive
  have hu := source_three_unpenalized_norm hL gates 1 zero_le_one le_rfl
  have hl := source_three_unpenalized_norm hL gates 0 le_rfl zero_le_one
  linarith [norm_sub_le (sourcePathThree n L hL gates 0 1).mat
    (sourcePathThree n L hL gates 0 0).mat]

/-- The supremum norm of the actual path includes the enlarged clock penalty. -/
theorem source_three_path_norm {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (J s : ℝ)
    (hJ : 0 ≤ J) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    ‖(sourcePathThree n L hL gates J s).mat‖ ≤ (n : ℝ) + 2 * L + J * (L : ℝ) := by
  rw [← source_three_add_penalty hL gates J s]
  change ‖(sourcePathThree n L hL gates 0 s).mat + (J : ℂ) • Hclock n L hL‖ ≤ _
  have hclock : ‖Hclock n L hL‖ ≤ (L : ℝ) :=
    (clock_penalty_norm_le n L hL).trans (by exact_mod_cast Nat.sub_le L 1)
  have hz := source_three_unpenalized_norm hL gates s hs₀ hs₁
  have hp : ‖(J : ℂ) • Hclock n L hL‖ ≤ J * (L : ℝ) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hJ]
    exact mul_le_mul_of_nonneg_left hclock hJ
  exact (norm_add_le _ _).trans (add_le_add hz hp)

/-- The time-energy cost of any actual three-local sweep at penalty at
least one is bounded by five times duration times penalty times clock length. -/
theorem source_three_time_energy {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (J T : ℝ)
    (hJ : 1 ≤ J) (hT : 0 ≤ T) (hwidth : n ≤ 2 * L) :
    T * sSup ((fun s : ℝ => ‖(sourcePathThree n L hL gates J s).mat‖) '' Set.Icc 0 1) ≤
      5 * T * J * (L : ℝ) := by
  have hn : (n : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hwidth
  have hL₀ : 0 ≤ (L : ℝ) := by positivity
  have hscale := mul_le_mul_of_nonneg_right hJ hL₀
  have hs : sSup ((fun s : ℝ => ‖(sourcePathThree n L hL gates J s).mat‖) '' Set.Icc 0 1) ≤
      5 * J * (L : ℝ) := by
    apply csSup_le
    · exact ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
    · rintro a ⟨s, ⟨hs₀, hs₁⟩, rfl⟩
      have hb := source_three_path_norm hL gates J s (zero_le_one.trans hJ) hs₀ hs₁
      nlinarith only [hb, hn, hscale]
  exact (mul_le_mul_of_nonneg_left hs hT).trans_eq (by ring)

/-- The prescribed penalty yields the source time-energy factor `T ε⁻² L⁷`
with an explicit constant for precisions at most one. -/
theorem source_three_printed_time_energy {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (ε T : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hT : 0 ≤ T) (hwidth : n ≤ 2 * L) :
    let J := (ε ^ 2)⁻¹ * (L : ℝ) ^ 6
    T * sSup ((fun s : ℝ => ‖(sourcePathThree n L hL gates J s).mat‖) '' Set.Icc 0 1) ≤
      5 * T * (ε ^ 2)⁻¹ * (L : ℝ) ^ 7 := by
  intro J
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hεpos : 0 < ε ^ 2 := by positivity
  have hεsq : ε ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hε.le hε₁ 2
  have hJ : 1 ≤ J := by
    dsimp only [J]
    rw [← div_eq_inv_mul, le_div_iff₀ hεpos, one_mul]
    exact hεsq.trans (one_le_pow₀ hLr)
  exact (source_three_time_energy hL gates J T hJ hT hwidth).trans_eq (by dsimp only [J]; ring)

end Qatlib.Papers.AdiabEquiv04.MainResults
