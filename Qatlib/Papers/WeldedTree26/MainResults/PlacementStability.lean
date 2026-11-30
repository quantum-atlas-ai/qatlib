/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of the placement map

The analytic part of [CarolanChildsCoudronGilani2026], Lemmas 3.17 and A.7
([arXiv:2609.26712v1](https://arxiv.org/abs/2609.26712v1)).
The good-placement projection is represented by a contraction `G`, and the matching
correction by `D`. On the complement of the forced-collision subspace, their product
is close to the identity and has bounded preimages in its image.
The collision and correction estimates enter as hypotheses on the Hilbert-space norms.
-/

public section

namespace Qatlib.Papers.WeldedTree26.MainResults

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A small bad-placement component and a small matching correction bound the displacement
by `4τ + δ`, where `τ = t²/N^(1/4)` and `δ = t²/N` in the paper. -/
theorem placement_displacement_le (G D : H →L[ℂ] H)
    (hG : ‖G‖ ≤ 1) {τ δ : ℝ} (hτ : 0 ≤ τ)
    (hD : ‖ContinuousLinearMap.id ℂ H - D‖ ≤ δ)
    {f : H} (hbad : ‖f - G f‖ ^ 2 ≤ 16 * τ ^ 2 * ‖f‖ ^ 2) :
    ‖f - G (D f)‖ ≤ (4 * τ + δ) * ‖f‖ := by
  have hbad' : ‖f - G f‖ ≤ 4 * τ * ‖f‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      _ ≤ 16 * τ ^ 2 * ‖f‖ ^ 2 := hbad
      _ = (4 * τ * ‖f‖) ^ 2 := by ring
  have hcorrection : ‖f - D f‖ ≤ δ * ‖f‖ := by
    simpa using (ContinuousLinearMap.id ℂ H - D).le_of_opNorm_le hD f
  calc
    ‖f - G (D f)‖ = ‖(f - G f) + G (f - D f)‖ := by rw [map_sub]; abel_nf
    _ ≤ ‖f - G f‖ + ‖G (f - D f)‖ := norm_add_le _ _
    _ ≤ 4 * τ * ‖f‖ + δ * ‖f‖ := by
      have h := G.le_of_opNorm_le hG (f - D f)
      simp only [one_mul] at h
      exact add_le_add hbad' (h.trans hcorrection)
    _ = _ := by ring

/-- If forced collisions are annihilated and displacement is at most half the input norm
on their orthogonal complement, every placement in the image has a preimage in that
complement of norm at most twice the placement norm. -/
theorem placement_exists_bounded_preimage (K B : Submodule ℂ H)
    [B.HasOrthogonalProjection] (hBK : B ≤ K) (M : H →L[ℂ] H)
    (hkill : ∀ b ∈ B, M b = 0)
    (hnear : ∀ f ∈ K ⊓ Bᗮ, ‖f - M f‖ ≤ ‖f‖ / 2)
    {h : H} (hh : h ∈ K.map M.toLinearMap) :
    ∃ f ∈ K ⊓ Bᗮ, M f = h ∧ ‖f‖ ≤ 2 * ‖h‖ := by
  rcases hh with ⟨x, hx, rfl⟩
  let b : H := B.starProjection x
  have hb : b ∈ B := B.starProjection_apply_mem x
  have hf : x - b ∈ K ⊓ Bᗮ :=
    ⟨K.sub_mem hx (hBK hb), Submodule.sub_starProjection_mem_orthogonal (K := B) x⟩
  have hmap : M (x - b) = M x := by rw [map_sub, hkill b hb, sub_zero]
  refine ⟨x - b, hf, hmap, ?_⟩
  have htri : ‖x - b‖ ≤ ‖x - b - M (x - b)‖ + ‖M (x - b)‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - b - M (x - b)) (M (x - b))
  have hclose := hnear (x - b) hf
  change ‖x - b‖ ≤ 2 * ‖M x‖
  rw [hmap] at htri hclose
  linarith

end Qatlib.Papers.WeldedTree26.MainResults
