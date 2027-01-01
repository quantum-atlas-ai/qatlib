/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Pointer.Minor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A nontrivial auxiliary space is necessary for the reduced channel

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
We realize the proposed measurements in section V with the digital pointer of
[arXiv:quant-ph/0204013](https://arxiv.org/abs/quant-ph/0204013), equations (5) through (11).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Pointer

open Finset Filter Resolvent Matrix
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate Kronecker

variable {d n : ℕ} [NeZero n]

open Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
  (inner_smul_state inner_smul_left_state inner_conj_state inner_add_state inner_sub_state
    inner_mulVec_adjoint hamiltonianEvolution_conjTranspose hamiltonianEvolution_eigenvector
    spectral_weights_sum rankOneProjector rankOneProjector_mulVec)
open Qatlib.Foundations.PureStateMath.PolymorphicPartialTrace

/-- If the channel actually improves the position success above the
uniform baseline, its output cannot be any pure vector on the same
register. -/
theorem mixed_if_improved (γ : ℝ) (w : V n d) (τ : ℝ)
    (h : ((n:ℝ)^d)⁻¹ < outcome γ w τ w) (v : QState (V n d)) :
    reduced γ w τ (Uniform (V n d)) ≠ rankOneProjector v := by
  let t := τ/2
  rw [show τ = 2*t by unfold t;ring] at h ⊢
  intro he
  have hh := evolved_normalized γ w t
  unfold Normalized at hh
  simp_rw [pure_forces_constant γ w t he] at hh
  rw [sum_const,card_univ,volume,nsmul_eq_mul,Nat.cast_pow,mark_evolved] at hh
  have hv : success γ w t = ((n:ℝ)^d)⁻¹ :=
    ((mul_eq_one_iff_inv_eq₀ (volume_pos n d).ne').mp hh).symm
  rw [pointer_success,hv] at h
  linarith

/-- Discarding a nonempty register of dimension at most one cannot
produce a mixed output from a pure joint state. -/
theorem trivial_discard {ι A : Type} [Fintype A] [Nonempty A] (h : Fintype.card A ≤ 1)
    (u : QState (ι × A)) :
    ∃ v : QState ι, partialTraceRight (rankOneProjector u) = rankOneProjector v := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  refine ⟨fun x => u (x,a),?_⟩
  ext i j
  rw [partialTraceRight_apply,sum_eq_single_of_mem a (mem_univ a)]
  · rfl
  · intro b _ hba
    exact (hba (Fintype.card_le_one_iff.mp h b a)).elim

/-- Any pure-environment unitary realization of this particular
output must supply at least two ancillary dimensions. The one-qubit
pointer attains this bound. -/
theorem pointer_necessary (γ : ℝ) (w : V n d) (τ : ℝ)
    (h : ((n:ℝ)^d)⁻¹ < outcome γ w τ w)
    {A : Type} [Fintype A] [Nonempty A] (u : QState (V n d × A))
    (he : partialTraceRight (rankOneProjector u) =
      reduced γ w τ (Uniform (V n d))) : 2 ≤ Fintype.card A := by
  by_contra! hx
  obtain ⟨v,hv⟩ := trivial_discard (show Fintype.card A ≤ 1 by omega) u
  exact mixed_if_improved γ w τ h v (he.symm.trans hv)

end Qatlib.Papers.SpatialSearch03.MainResults.Pointer
