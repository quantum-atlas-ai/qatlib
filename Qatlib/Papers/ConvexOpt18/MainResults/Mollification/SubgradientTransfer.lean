/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ConvexOpt18.MainResults.Mollification.EuclideanMollifier
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv

/-!
# Transferring an approximate gradient of a mollified objective

[ChakrabartiChildsLiWu2020], Lemma 2.4, converts a gradient estimate for a
smooth mollification at a nearby point into an approximate subgradient of the
original convex objective. The derivative uses the Euclidean inner product.
As in equation (2.13), the gradient error is measured in the coordinate one-norm
and multiplies the coordinate sup norm of the displacement. The estimate is
deterministic and applies to any supplied gradient estimate of the stated accuracy.
-/

public section

open InnerProductSpace Set
open scoped BigOperators NNReal RealInnerProductSpace

namespace Qatlib.Papers.ConvexOpt18.MainResults

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The gradient of a differentiable convex objective gives a supporting affine function,
by applying the one-dimensional secant inequality on the line from y to q. -/
private theorem gradient_support {F : E → ℝ} (hF : ConvexOn ℝ univ F)
    {g y : E} (hg : HasGradientAt F g y) (q : E) :
    F y + ⟪g, q - y⟫_ℝ ≤ F q := by
  let line : ℝ →ᵃ[ℝ] E := AffineMap.lineMap y q
  have hconv : ConvexOn ℝ univ (fun t => F (line t)) := by
    refine ⟨convex_univ, ?_⟩
    intro a _ b _ s t hs ht hst
    change F (line (s • a + t • b)) ≤ s • F (line a) + t • F (line b)
    rw [Convex.combo_affine_apply hst]
    exact hF.2 (mem_univ _) (mem_univ _) hs ht hst
  have hline : HasDerivAt (fun t : ℝ => y + t • (q - y)) (q - y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (q - y)).const_add y
  have hline_eq (t : ℝ) : line t = y + t • (q - y) := by
    rw [show line t = AffineMap.lineMap y q t from rfl, AffineMap.lineMap_apply_module', add_comm]
  have hd : HasDerivAt (fun t => F (line t)) ⟪g, q - y⟫_ℝ 0 := by
    simp only [hline_eq]
    have h := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    simpa only [Function.comp_def, toDual_apply_apply] using h
  have h := hconv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hd
  simp [slope_def_field, line] at h
  linarith

/-- A coordinate cube of radius r is contained in the Euclidean ball of radius nr. -/
private theorem norm_le_card_mul_of_forall_abs_le {v : E} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i : Fin n, |v i| ≤ r) : ‖v‖ ≤ (n : ℝ) * r := by
  have hsq : ‖v‖ ^ 2 ≤ (n : ℝ) * r ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ i : Fin n, v i ^ 2 ≤ ∑ _ : Fin n, r ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs (v i)]
        gcongr
        exact h i
      _ = _ := by simp
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  apply (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp
  calc
    ‖v‖ ^ 2 ≤ (n : ℝ) * r ^ 2 := hsq
    _ ≤ (n : ℝ) ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_right hn (sq_nonneg r)
    _ = ((n : ℝ) * r) ^ 2 := by ring

/-- A coordinate one-norm error times the coordinate sup norm bounds the inner-product error. -/
private theorem inner_le_sum_abs_mul_sup (u v : E) :
    ⟪u, v⟫_ℝ ≤ (∑ i : Fin n, |u i|) * ‖(WithLp.ofLp v : Fin n → ℝ)‖ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    v i * u i ≤ |v i * u i| := le_abs_self _
    _ = |u i| * |v i| := by rw [abs_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (show |v i| ≤ ‖(WithLp.ofLp v : Fin n → ℝ)‖ from
        norm_le_pi_norm (WithLp.ofLp v) i) (abs_nonneg _)

/-- An estimate of the mollified gradient at y, within coordinate one-norm error ζ, gives
the uniform approximate supporting inequality of equation (2.13) at x. The cube radius r and
mollification width δ contribute additive errors independent of the evaluation point q. -/
theorem mollified_gradient_approx_subgradient {δ r ζ : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r)
    {L : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith L f) (hc : ConvexOn ℝ univ f)
    {x y g gEstimate : E} (hy : ∀ i : Fin n, |y i - x i| ≤ r)
    (hg : HasGradientAt (mollify δ f) g y) (hζ : (∑ i : Fin n, |gEstimate i - g i|) ≤ ζ) :
    ∀ q : E, f x + ⟪gEstimate, q - x⟫_ℝ - ζ * ‖(WithLp.ofLp (q - x) : Fin n → ℝ)‖ -
      4 * (n : ℝ) * r * L - 2 * L * δ ≤ f q := by
  intro q
  have hL : LipschitzWith L (mollify δ f) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.dist_eq, dist_eq_norm]
    exact mollify_abs_sub_le hδ hf.continuous (bound := fun v => (L : ℝ) * ‖v‖)
      (fun u v => by
        simpa only [dist_eq_norm, Real.norm_eq_abs] using hf.dist_le_mul u v) a b
  have hconv := mollify_convex_on hδ hf.continuous hc
  have hsupport := gradient_support hconv hg q
  have hdist := norm_le_card_mul_of_forall_abs_le hr (v := y - x) hy
  have hvalue : mollify δ f x - mollify δ f y ≤ (L : ℝ) * ((n : ℝ) * r) := by
    calc
      _ ≤ dist (mollify δ f y) (mollify δ f x) := by
        rw [Real.dist_eq, ← neg_sub]
        exact neg_le_abs _
      _ ≤ (L : ℝ) * dist y x := hL.dist_le_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by rwa [dist_eq_norm]) L.coe_nonneg
  have hnorm : ‖g‖ ≤ (L : ℝ) := by
    have h := norm_fderiv_le_of_lipschitz (x₀ := y) ℝ hL
    rwa [hg.hasFDerivAt.fderiv, (toDual ℝ E).norm_map] at h
  have hdisplacement : ⟪g, y - x⟫_ℝ ≤ (L : ℝ) * ((n : ℝ) * r) :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul hnorm hdist (norm_nonneg _) L.coe_nonneg)
  have hestimate : ⟪gEstimate - g, q - x⟫_ℝ ≤
      ζ * ‖(WithLp.ofLp (q - x) : Fin n → ℝ)‖ :=
    (inner_le_sum_abs_mul_sup _ _).trans (mul_le_mul_of_nonneg_right hζ (norm_nonneg _))
  have hshift : ⟪g, q - y⟫_ℝ = ⟪g, q - x⟫_ℝ - ⟪g, y - x⟫_ℝ := by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  rw [hshift] at hsupport
  rw [inner_sub_left] at hestimate
  have hxerr := (abs_le.mp (mollify_uniform_error hδ hf x)).1
  have hqerr := (abs_le.mp (mollify_uniform_error hδ hf q)).2
  have hnonneg : 0 ≤ (L : ℝ) * ((n : ℝ) * r) := by positivity
  linarith

end Qatlib.Papers.ConvexOpt18.MainResults
