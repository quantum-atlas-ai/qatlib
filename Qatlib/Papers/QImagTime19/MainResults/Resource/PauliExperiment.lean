/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.PauliTable
public import Qatlib.Papers.QImagTime19.MainResults.Resource.RepeatedReadout

@[expose] public section

/-!
# The binary experiment for one Pauli moment

Realize each sign by the two orthogonal components of the input along
the positive and negative eigenspaces. The probabilities used for the
finite sampling bound are the Born weights of these components.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.PauliExperiment

open Matrix
open LocalSupport LocalFilter LatticeSupport PauliTable RepeatedReadout

variable {N : ℕ} (S : Finset (Fin N)) (ψ : State (Bits N)) (w : Label S)

/-- Expectation of the sign, a real number determined by the marginal. -/
def signal : ℝ := (moments S (marginal S ψ) w).re

theorem signal_bound (hψ : ‖ψ‖ = 1) : |signal S ψ w| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (bounded S hψ w)

/-- The tested observable is the identity on the remaining register. -/
def observable (S : Finset (Fin N)) (w : Label S) := lift (splitSites S) (test S w)

theorem self_adjoint : (observable S w)ᴴ = observable S w := by
  rw [observable, lift_adjoint, (hermitian S w).eq]

theorem twice : act (observable S w) (act (observable S w) ψ) = ψ := by
  have h := Matrix.mem_unitaryGroup_iff.mp (lift_unitary (splitSites S) (unitary S w))
  rw [Matrix.star_eq_conjTranspose] at h
  change observable S w * (observable S w)ᴴ = 1 at h
  rw [self_adjoint] at h
  rw [← act_mul, h, act_one]

/-- Unnormalized component of the input with the specified sign. -/
def branch (b : Bool) : State (Bits N) :=
  (1/2 : ℂ) • if b then ψ + act (observable S w) ψ else ψ - act (observable S w) ψ

/-- The components sum to the original input. -/
theorem decomposition : branch S ψ w true + branch S ψ w false = ψ := by
  simp only [branch, Bool.false_eq_true, ↓reduceIte, ← smul_add]
  rw [show ψ + act (observable S w) ψ + (ψ - act (observable S w) ψ) = ψ + ψ by abel,
    ← two_smul ℂ ψ, smul_smul]
  norm_num

/-- The two components have opposite eigenvalues. -/
theorem eigen :
    act (observable S w) (branch S ψ w true) = branch S ψ w true ∧
    act (observable S w) (branch S ψ w false) = -branch S ψ w false := by
  simp only [branch, Bool.false_eq_true, ↓reduceIte, act_smul, act_add, act_sub, twice]
  rw [add_comm, ← neg_sub ψ _, smul_neg]
  exact ⟨rfl,rfl⟩

/-- No interference between the two outcomes. -/
theorem orthogonal : inner ℂ (branch S ψ w true) (branch S ψ w false) = 0 := by
  have h := FilterIdentity.move (observable S w) (branch S ψ w true) (branch S ψ w false)
  rw [self_adjoint, (eigen S ψ w).1, (eigen S ψ w).2, inner_neg_right] at h
  apply (mul_eq_zero.mp (show (2 : ℂ) * inner ℂ (branch S ψ w true) (branch S ψ w false) = 0 by
    rw [two_mul, ← sub_neg_eq_add, sub_eq_zero]; exact h)).resolve_left
  norm_num

/-- The sign distribution used to analyze the estimator is the actual
distribution of this measurement on the original state. -/
theorem born (hψ : ‖ψ‖ = 1) (b : Bool) :
    ‖branch S ψ w b‖ ^ 2 = chance (signal S ψ w) b := by
  have hu := lift_unitary (splitSites S) (unitary S w)
  have hn : ‖act (observable S w) ψ‖ = 1 := (norm_act_unitary hu ψ).trans hψ
  have he : RCLike.re (K := ℂ) (inner ℂ ψ (act (observable S w) ψ)) = signal S ψ w := by
    rw [signal, on_state]
    rfl
  cases b <;> simp only [branch, Bool.false_eq_true, ↓reduceIte, norm_smul, norm_div,
    norm_one, Complex.norm_ofNat, mul_pow, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ),
    hn, hψ, he, chance, sign] <;> ring

end Qatlib.Papers.QImagTime19.MainResults.Resource.PauliExperiment
