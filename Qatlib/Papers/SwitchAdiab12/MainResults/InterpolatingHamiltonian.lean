/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.SwitchProfile
public import Qatlib.Papers.SwitchAdiab12.MainResults.GroundSwitch

@[expose] public section

/-!
# The interpolating Hamiltonian of Section I.A

For norm-one endpoints the interpolation (I.5) of
[ElgartHagedorn2012SwitchAdiab] satisfies Definition I.3 with
α = 2, R = 1 and C = 2β, independent of the endpoints and the gap.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Interpolation

open Set Spectral

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Hamiltonian path with prescribed endpoints and normalized switching function. -/
def path (A B : E →L[ℂ] E) (s : ℝ) : E →L[ℂ] E := A + profile s • (B - A)

variable (A B : E →L[ℂ] E)

/-- The path has the interpolation form (I.5) and takes the prescribed endpoint values. -/
theorem interpolation :
    (∀ s, path A B s = (1 - profile s) • A + profile s • B) ∧
    path A B 0 = A ∧ path A B 1 = B := by
  obtain ⟨_, _, h₀, h₁, _⟩ := profile_properties
  refine ⟨fun s => ?_, by simp [path, h₀], by simp [path, h₁]⟩
  rw [path, smul_sub, sub_smul, one_smul]
  abel

/-- Self-adjoint endpoints give a self-adjoint path for all real times. -/
theorem hermitian_path [CompleteSpace E] (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (s : ℝ) :
    IsSelfAdjoint (path A B s) :=
  ha.add (IsSelfAdjoint.smul (show IsSelfAdjoint (profile s) from star_trivial _) (hb.sub ha))

/-- The path is smooth in the operator norm and switches only during [0,1]. -/
theorem smooth_path :
    ContDiff ℝ ∞ (path A B) ∧ Function.support (deriv (path A B)) ⊆ Icc (0 : ℝ) 1 := by
  refine ⟨contDiff_const.add (profile_properties.1.smul_const _), ?_⟩
  intro s hs
  apply profile_properties.2.1
  change deriv profile s ≠ 0
  intro he
  apply hs
  have ht : HasDerivAt (path A B) (deriv profile s • (B - A)) s :=
    ((((profile_properties.1.differentiable (by simp)) s).hasDerivAt).smul_const
      (B - A)).const_add A
  rw [ht.deriv, he, zero_smul]

/-- For every positive order, the exact derivative norm factors into the
scalar derivative norm and the norm of the endpoint difference. -/
theorem path_derivative (k : ℕ) (hk : 1 ≤ k) (s : ℝ) :
    ‖iteratedDeriv k (path A B) s‖ = ‖iteratedDeriv k profile s‖ * ‖B - A‖ := by
  unfold path
  rw [iteratedDeriv_const_add hk, iteratedDeriv_smul_const
    (profile_properties.1.of_le (by simp)).contDiffAt, norm_smul]

/-- The derivative estimate of Section I.A holds with the same explicit
constant 2β for all pairs of endpoints of norm at most one. -/
theorem gevrey_two (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1)
    (k : ℕ) (hk : 1 ≤ k) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖iteratedDeriv k (path A B) s‖ ≤ (2 * beta) * (k : ℝ) ^ (2 * k) := by
  have hd : ‖B - A‖ ≤ 2 := (norm_sub_le B A).trans (by linarith)
  rw [path_derivative A B k hk, mul_assoc, mul_comm (2 : ℝ)]
  exact mul_le_mul (profile_bound k hk s hs) hd (norm_nonneg _)
    (mul_nonneg beta_pos.le (by positivity))

/-- At every positive interval excitation gap the ground branch of the path
satisfies the Gevrey hypothesis used in Theorem I.2 with fixed constants. -/
theorem ground_gevrey [CompleteSpace E] [Nontrivial E]
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {g : ℝ} (hg : 0 < g)
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ spectrum ℝ (path A B t),
      x ≠ groundEnergy (path A B t) → groundEnergy (path A B t) + g ≤ x) :
    (Branch.ground (path A B) g (smooth_path A B).1 (smooth_path A B).2
      (fun t _ => hermitian_path A B hA hB t) hg hgap).expansion.IsGevrey 2 (2 * beta) 1 := by
  refine ⟨mul_pos (by norm_num) beta_pos, zero_lt_one, (smooth_path A B).2, fun k hk s hs => ?_⟩
  change ‖iteratedDeriv k (path A B) s‖ ≤ 2 * beta * (1 : ℝ) ^ k * (k : ℝ) ^ (2 * (k : ℝ))
  rw [one_pow, mul_one, show 2 * (k : ℝ) = ↑(2 * k : ℕ) by push_cast; norm_num, Real.rpow_natCast]
  exact gevrey_two A B ha hb k hk s hs

end Qatlib.Papers.SwitchAdiab12.MainResults.Interpolation
