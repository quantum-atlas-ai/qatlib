/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.GroundEnergy
public import Qatlib.Papers.SwitchAdiab12.MainResults.ProjectionSmooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Affine adiabatic evolution on the closed physical interval

The spectral input in Section 2 is imposed only along the path.
The same ground energy, full spectral projection and reduced
inverse as for a smooth switch can then be used locally.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Filter Set
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Nontrivial E]

/-- An affine Hamiltonian with its actual constant slope. The
input excitation gap is required only on the physical interval. -/
structure Data (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    where
  /-- Initial Hamiltonian. -/
  A : E →L[ℂ] E
  /-- Constant derivative with respect to normalized time. -/
  B : E →L[ℂ] E
  /-- A common lower bound for the distance to the other energies. -/
  g : ℝ
  /-- Self-adjointness of the affine pencil. -/
  self : ∀ t : ℝ, IsSelfAdjoint (A+t • B)
  /-- Isolation of the spectral bottom throughout the physical path. -/
  isolated : ∀ t ∈ Icc (0:ℝ) 1, Isolated (A+t • B) (groundEnergy (A+t • B)) g

namespace Data
variable (D : Data E)

/-- The actual linear interpolation on the normalized time axis. -/
def H (s : ℝ) := D.A+s • D.B

/-- Ground space projection of the actual Hamiltonian. -/
def P (s : ℝ) := proj (D.H s) (groundEnergy (D.H s))

/-- Inverse relative to the ground energy, zero on the ground space. -/
def R (s : ℝ) := reduced (D.H s) (groundEnergy (D.H s))

/-- Hamiltonian with the instantaneous ground energy subtracted. -/
def Z (s : ℝ) := shifted (D.H s) (groundEnergy (D.H s))

omit [Nontrivial E] in
/-- The uniform gap bound is positive. -/
theorem positive : 0 < D.g := (D.isolated 0 ⟨le_rfl,zero_le_one⟩).positive

omit [Nontrivial E] in
/-- The physical path is smooth on the whole real axis. -/
theorem smooth : ContDiff ℝ ∞ D.H := by unfold H; fun_prop

omit [Nontrivial E] in
/-- The normalized-time velocity of the Hamiltonian is exactly B. -/
theorem slope (s : ℝ) : HasDerivAt D.H D.B s := by
  simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const D.B).const_add D.A

omit [Nontrivial E] in
/-- Exact norm of a Hamiltonian increment. -/
theorem change (s t : ℝ) :
    ‖D.H s-D.H t‖ = ‖D.B‖*‖s-t‖ := by
  rw [H,H,add_sub_add_left_eq_sub,← sub_smul,norm_smul,mul_comm]

variable {s t : ℝ}

/-- The shift by the actual ground energy costs at most one extra
copy of the norm change in the Hamiltonian. -/
theorem shifted_change (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖D.Z s-D.Z t‖ ≤ 2*‖D.B‖*‖s-t‖ := by
  have hh : |groundEnergy (D.H s)-groundEnergy (D.H t)| ≤ ‖D.H s-D.H t‖ :=
    (D.isolated s hs).ground_change (D.isolated t ht)
      (fun _ h => (ground_isLeast (D.self s)).2 h) (fun _ h => (ground_isLeast (D.self t)).2 h)
  unfold Z shifted
  rw [sub_sub_sub_comm,← sub_smul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_one,mul_one,Real.norm_eq_abs]
  linarith only [hh,D.change s t]

/-- A Lipschitz estimate for the full isolated projection, including
both endpoints of the parameter interval. -/
theorem projection_change (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖D.P s-D.P t‖ ≤ 4*D.g⁻¹*‖D.B‖*‖s-t‖ := by
  have hp := D.positive
  apply ((D.isolated t ht).difference_le (D.isolated s hs)).trans
  exact (mul_le_mul_of_nonneg_left (D.shifted_change hs ht) (by positivity)).trans_eq (by ring)

end Data

end Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
