/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Density
public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Images
public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Joint graph approximation of all powers through any fixed order
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}


/-- Testing against a dense subset suffices to bound an
ambient Hilbert norm. -/
theorem norm_from_dense {ι : Type} {F : ι → Hilbert 1} (h : DenseRange F)
    {u : Hilbert 1} {C : ℝ} (hC : 0 ≤ C)
    (hh : ∀ v : ι, ‖inner ℂ u (F v)‖ ≤ C*‖F v‖) : ‖u‖ ≤ C := by
  have he := h.induction_on (p := fun y => ‖inner ℂ u y‖ ≤ C*‖y‖) u
    (isClosed_le (continuous_const.inner continuous_id).norm
      (continuous_const.mul continuous_norm)) hh
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),
    sq] at he
  rcases (norm_nonneg u).eq_or_lt with h₀|h₀
  · exact h₀.ge.trans hC
  exact (mul_le_mul_iff_left₀ h₀).mp he

/-- A common shifted-power error controls every unshifted
pairing against the dense set of shifted tests. -/
theorem Images.identity (h : Images d n z) {y : Hilbert 1}
    (hy : ∀ w : Wave 1, inner ℂ (z 0) (inclusion 1 ((shiftedWave d ^ n) w)) =
      inner ℂ y (inclusion 1 w))
    {j : ℕ} (hj : j ≤ n) (v w : Wave 1) :
    inner ℂ (z j - inclusion 1 ((energyOp d ^ j) v))
        (inclusion 1 ((shiftedWave d ^ n) w)) =
      inner ℂ (y - inclusion 1 ((shiftedWave d ^ n) v))
        (inclusion 1 ((energyOp d ^ j) w)) := by
  rw [inner_sub_left,inner_sub_left,h.pair hj,power_symmetric (energy_symmetric d),
    power_symmetric (shift_symmetric d),← Module.End.mul_apply,← (commute_powers d n j).eq,
    Module.End.mul_apply,hy]

/-- One vector approximating the shifted-power representative
controls all the unshifted images through order n. -/
theorem Images.estimate (h : Images d n z) {y : Hilbert 1}
    (hy : ∀ w : Wave 1, inner ℂ (z 0) (inclusion 1 ((shiftedWave d ^ n) w)) =
      inner ℂ y (inclusion 1 w))
    {j : ℕ} (hj : j ≤ n) (v : Wave 1) :
    dist (inclusion 1 ((energyOp d ^ j) v)) (z j) ≤
      dist (inclusion 1 ((shiftedWave d ^ n) v)) y := by
  rw [dist_comm,dist_comm _ y,dist_eq_norm,dist_eq_norm]
  apply norm_from_dense (shifted_dense d n) (norm_nonneg _)
  intro w
  rw [h.identity hy hj]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (dominates d hj w) (norm_nonneg _))

/-- Arbitrary simultaneous approximation from a single dense
range. No prior domain-invariance or core condition is used. -/
theorem Images.approximate (h : Images d n z) {ε : ℝ} (he : 0 < ε) :
    ∃ v : Wave 1, ∀ j : ℕ, j ≤ n → dist (inclusion 1 ((energyOp d ^ j) v)) (z j) < ε := by
  obtain ⟨y,hy⟩ := h.represent
  obtain ⟨v,hv⟩ := (shifted_dense d n).exists_dist_lt y he
  exact ⟨v,fun _ hj => (h.estimate hy hj v).trans_lt ((dist_comm _ _).trans_lt hv)⟩

/-- Every target realization for an even power automatically
has the simultaneous Schwartz graph core at every finite order. -/
theorem graph_core (hu : Solves (generators (2*d)).sum U) (n : ℕ) : GraphCore d n U := by
  intro z hz ε he
  have h : Images d n z := fun j hj v => image_pair hu (hz j hj) v
  exact h.approximate he

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
