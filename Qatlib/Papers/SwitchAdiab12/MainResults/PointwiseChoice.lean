/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.TwoLevelSpectrum
public import Qatlib.Papers.SwitchAdiab12.MainResults.Heisenberg

@[expose] public section

/-!
# Why the selected level must be tracked

This tests a purely pointwise reading of [ElgartHagedorn2012SwitchAdiab,
Assumption I.1]. The ground level at both endpoints is replaced by the
other isolated level only at the midpoint. This is outside the ground
state and continuous branch formulations of Theorem I.2.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.TwoLevel

open Spectral Evolution Set

open scoped ContDiff

/-- A selection which leaves the ground energy only at the midpoint. -/
def selection (g s : ℝ) : ℝ := if s = 1 / 2 then 1 else 1 - g

/-- Every selected energy is isolated, and even both endpoint selections are
the true ground energy. The Hamiltonian is smooth and has zero derivatives. -/
theorem pointwise_data {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1) :
    ‖operator g‖ = 1 ∧ ContDiff ℝ ∞ (fun _ : ℝ => operator g) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ s, iteratedDeriv k (fun _ : ℝ => operator g) s = 0) ∧
    selection g 0 = groundEnergy (operator g) ∧ selection g 1 = groundEnergy (operator g) ∧
    operator g input = selection g 0 • input ∧
    ∀ s, Isolated (operator g) (selection g s) g := by
  obtain ⟨h₀, h₁, he⟩ := isolated_pair hg
  refine ⟨norm_one_operator hg hg', contDiff_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk s
    rw [iteratedDeriv_const, ite_eq_right (by omega : k ≠ 0)]
  · norm_num [he, selection]
  · norm_num [he, selection]
  · norm_num [selection, input_energy]
  intro s
  unfold selection
  split
  · exact h₁
  exact h₀

private theorem commutes {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : E →L[ℂ] E) (g : ℝ) : (1 - g • P) * P = P * (1 - g • P) := by
  rw [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]

private theorem conserved (g τ s : ℝ) :
    first (state (fun _ => operator g) τ input s) = state (fun _ => operator g) τ input s := by
  let H := fun _ : ℝ => operator g
  have hc : Continuous H := continuous_const
  have hh (t : ℝ) : IsSelfAdjoint (H t) := hermitian g
  have hf (t : ℝ) : HasDerivAt (fun _ => first)
      ((generator H τ t * first - first * generator H τ t) + (0 : Space →L[ℂ] Space)) t := by
    have he : operator g * first = first * operator g := commutes first g
    unfold generator H
    rw [smul_mul_assoc, mul_smul_comm, he, sub_self, add_zero]
    exact hasDerivAt_const _ _
  have ht := duhamel hc hh τ (F := fun _ => first) (G := fun _ => 0) continuous_const hf s
  have hx : first = transport H τ first s := by
    simpa [sub_eq_zero] using ht
  have hs := transport_state hc hh input_data.2 τ s
  rw [← hx] at hs
  exact hs

/-- With the discontinuous selection the genuine Schrödinger solution has
distance one to the selected full eigenspace at the midpoint, for every
duration and every positive gap. -/
theorem midpoint_error {g : ℝ} (hg : 0 < g) (τ : ℝ) :
    Metric.infDist (state (fun _ => operator g) τ input (1 / 2))
      (Set.range (proj (operator g) (selection g (1 / 2)))) = 1 := by
  let x := state (fun _ => operator g) τ input (1 / 2)
  have hx : ‖x‖ = 1 := (state_norm (H := fun _ => operator g)
    continuous_const (fun _ => hermitian g) τ input (1 / 2)).trans input_data.1
  have hp : first x = x := conserved g τ _
  rw [selection, ite_eq_left rfl, (isolated_pair hg).2.1.range_proj]
  have hzero : (0 : Space) ∈ {y | operator g y = (1 : ℝ) • y} := by simp
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hzero).trans ?_)
    ((Metric.le_infDist ⟨0, hzero⟩).mpr ?_)
  · change dist x 0 ≤ 1
    rw [dist_zero_right, hx]
  intro y hy
  have he : operator g y = (1 : ℝ) • y := hy
  rw [operator, sub_apply, one_apply_eq_self, smul_apply, one_smul, sub_eq_self] at he
  have hz : first y = 0 := (smul_eq_zero.mp he).resolve_left hg.ne'
  have ht := (first.le_opNorm (x - y)).trans (mul_le_of_le_one_left (norm_nonneg _)
    first_projection.norm_le)
  rw [map_sub, hp, hz, sub_zero, hx] at ht
  rwa [dist_eq_norm]

end Qatlib.Papers.SwitchAdiab12.MainResults.TwoLevel
