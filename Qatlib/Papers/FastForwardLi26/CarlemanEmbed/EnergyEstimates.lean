/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Qatlib.Papers.FastForwardLi26.CarlemanEmbed.NormBarrier
public import Qatlib.Papers.FastForwardLi26.CarlemanEmbed.TruncError
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Energy estimates for time-dependent Carleman dynamics

For [LiAn2026], Lemmas 3.2 and 3.3, squared Hilbert norms give a
quadratic solution barrier and control the error of a dissipative forced
linear equation. The estimates use time-uniform coefficient bounds and
hold on any compact forward time interval. The error equation and its
defect bound are inputs from the finite tensor lift.

[arXiv:2608.25822v1](https://arxiv.org/abs/2608.25822v1)
-/

@[expose] public section

namespace Qatlib.Papers.FastForwardLi26.CarlemanEmbed.EnergyEstimates

open Set
open scoped InnerProductSpace
open Qatlib.Papers.FastForwardLi26.CarlemanEmbed.SourceModel
open Qatlib.Papers.FastForwardLi26.CarlemanEmbed.NormBarrier
open Qatlib.Papers.FastForwardLi26.CarlemanEmbed.TruncError

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The squared Hilbert norm has an energy derivative even at a zero of the trajectory. -/
private theorem hasDerivAt_energy {u : ℝ → E} {v : E} {t : ℝ}
    (hu : HasDerivAt u v t) :
    HasDerivAt (fun s => ‖u s‖ ^ 2) (2 * (⟪u t, v⟫_ℂ).re) t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hu.inner ℂ hu)
  convert h using 1
  · funext s
    exact norm_sq_eq_re_inner (𝕜 := ℂ) (u s)
  · change 2 * (⟪u t, v⟫_ℂ).re = (⟪u t, v⟫_ℂ + ⟪v, u t⟫_ℂ).re
    have hre : (⟪v, u t⟫_ℂ).re = (⟪u t, v⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) v (u t)
    rw [Complex.add_re, hre, two_mul]

/-- A quadratic trajectory with uniform coefficient bounds in the weakly nonlinear
regime stays within its initial norm ball. Rescaling then gives the radius of
[LiAn2026], Lemma 3.2, including the zero-forcing endpoint. -/
theorem quadratic_solution_norm_barrier (p : CarlemanParams) (hp : p.Valid)
    (L : ℝ → E →L[ℂ] E) (Q : ℝ → E →L[ℂ] E →L[ℂ] E) (f u : ℝ → E)
    {T : ℝ} (hinit : ‖u 0‖ = p.x) (hcont : ContinuousOn u (Icc 0 T))
    (hsol : ∀ t ∈ Ico 0 T, HasDerivAt u (L t (u t) + Q t (u t) (u t) + f t) t)
    (hL : ∀ t ∈ Ico 0 T, ∀ v, (⟪v, L t v⟫_ℂ).re ≤ -p.b * ‖v‖ ^ 2)
    (hQ : ∀ t ∈ Ico 0 T, ‖Q t‖ ≤ p.a)
    (hf : ∀ t ∈ Ico 0 T, ‖f t‖ ≤ p.c) :
    ∀ t ∈ Icc 0 T,
      ‖(p.γ : ℂ) • u t‖ ≤ ‖(p.γ : ℂ) • u 0‖ ∧
        ‖(p.γ : ℂ) • u 0‖ ≤ 2 * p.R / (1 + p.R) := by
  intro t ht
  have henergy := fun s hs => hasDerivAt_energy (hsol s hs)
  have hsq := image_le_of_deriv_right_lt_deriv_boundary
    (f := fun s => ‖u s‖ ^ 2) (B := fun _ => p.x ^ 2) (B' := fun _ => 0)
    (hcont.norm.pow 2) (fun s hs => (henergy s hs).hasDerivWithinAt)
    (by simp [hinit]) (fun s => hasDerivAt_const s (p.x ^ 2)) (by
      intro s hs heq
      have hnorm : ‖u s‖ = p.x := by
        change ‖u s‖ ^ 2 = p.x ^ 2 at heq
        exact le_antisymm
          ((sq_le_sq₀ (norm_nonneg _) hp.x_pos.le).mp heq.le)
          ((sq_le_sq₀ hp.x_pos.le (norm_nonneg _)).mp heq.ge)
      have hq : ‖Q s (u s) (u s)‖ ≤ p.a * ‖u s‖ ^ 2 := calc
        _ ≤ ‖Q s‖ * ‖u s‖ * ‖u s‖ := (Q s).le_opNorm₂ _ _
        _ ≤ p.a * ‖u s‖ ^ 2 := by
          rw [mul_assoc, ← sq]
          exact mul_le_mul_of_nonneg_right (hQ s hs) (sq_nonneg _)
      have hq' := (re_inner_le_norm (𝕜 := ℂ) (u s) (Q s (u s) (u s))).trans
        (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
      have hf' := (re_inner_le_norm (𝕜 := ℂ) (u s) (f s)).trans
        (mul_le_mul_of_nonneg_left (hf s hs) (norm_nonneg _))
      change (⟪u s, Q s (u s) (u s)⟫_ℂ).re ≤ _ at hq'
      change (⟪u s, f s⟫_ℂ).re ≤ _ at hf'
      have hlin := hL s hs (u s)
      have hneg := mul_neg_of_pos_of_neg hp.x_pos (lemma32_quadratic_neg p hp)
      rw [hnorm] at hq' hf' hlin
      simp only [inner_add_right, Complex.add_re]
      nlinarith only [hq', hf', hlin, hneg]) ht
  have hnorm : ‖u t‖ ≤ p.x := (sq_le_sq₀ (norm_nonneg _) hp.x_pos.le).mp hsq
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp.gamma_pos, hinit]
  exact ⟨mul_le_mul_of_nonneg_left hnorm hp.gamma_pos.le, lemma32_initial_norm_le p hp⟩

/-- A time-dependent dissipative propagator has spectral operator norm at most
the exponential of minus the dissipation rate times the elapsed time.
The hypothesis specifies its homogeneous ODE on each initial vector. -/
theorem propagator_opNorm_le (A U : ℝ → E →L[ℂ] E) {d s T : ℝ}
    (hinit : U s = ContinuousLinearMap.id ℂ E)
    (hcont : ∀ v, ContinuousOn (fun t => U t v) (Icc s T))
    (hsol : ∀ t ∈ Ico s T, ∀ v, HasDerivAt (fun w => U w v) (A t (U t v)) t)
    (hA : ∀ t ∈ Ico s T, ∀ v, (⟪v, A t v⟫_ℂ).re ≤ -d * ‖v‖ ^ 2) :
    ∀ t ∈ Icc s T, ‖U t‖ ≤ Real.exp (-d * (t - s)) := by
  intro t ht
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro v
  let g : ℝ → ℝ := fun w => Real.exp (2 * d * (w - s)) * ‖U w v‖ ^ 2
  have hderiv (w : ℝ) (hw : w ∈ Ico s T) : HasDerivAt g
      (Real.exp (2 * d * (w - s)) *
        (2 * d * ‖U w v‖ ^ 2 + 2 * (⟪U w v, A w (U w v)⟫_ℂ).re)) w := by
    have hlin : HasDerivAt (fun y => 2 * d * (y - s)) (2 * d) w := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id w).sub_const s).const_mul (2 * d)
    have h := hlin.exp.mul (hasDerivAt_energy (hsol w hw v))
    convert h using 1
    ring
  have hgc : ContinuousOn g (Icc s T) :=
    (show Continuous (fun w => Real.exp (2 * d * (w - s))) by fun_prop).continuousOn.mul
      ((hcont v).norm.pow 2)
  have hsq : g t ≤ ‖v‖ ^ 2 := image_le_of_deriv_right_le_deriv_boundary
    (B := fun _ => ‖v‖ ^ 2) (B' := fun _ => 0)
    hgc (fun w hw => (hderiv w hw).hasDerivWithinAt)
    (by simp [g, hinit]) continuousOn_const (fun w _ => (hasDerivAt_const w _).hasDerivWithinAt)
    (by
      intro w hw
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      linarith only [hA w hw (U w v)]) ht
  have hfactor : Real.exp (2 * d * (t - s)) * Real.exp (-d * (t - s)) ^ 2 = 1 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    convert Real.exp_zero using 1
    ring
  change Real.exp (2 * d * (t - s)) * ‖U t v‖ ^ 2 ≤ ‖v‖ ^ 2 at hsq
  have hsquares : ‖U t v‖ ^ 2 ≤ (Real.exp (-d * (t - s)) * ‖v‖) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos (2 * d * (t - s)))
    rw [mul_pow, ← mul_assoc, hfactor, one_mul]
    exact hsq
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mp hsquares

/-- A dissipative time-dependent linear equation with zero initial data and a
uniform forcing bound has norm at most the forcing bound divided by the
dissipation rate. The bound is uniform over the entire interval. -/
theorem forced_solution_norm_le (A : ℝ → E →L[ℂ] E) (z u : ℝ → E)
    {d M s T : ℝ} (hd : 0 < d) (hM : 0 ≤ M) (hinit : u s = 0)
    (hcont : ContinuousOn u (Icc s T))
    (hsol : ∀ t ∈ Ico s T, HasDerivAt u (A t (u t) + z t) t)
    (hA : ∀ t ∈ Ico s T, ∀ v, (⟪v, A t v⟫_ℂ).re ≤ -d * ‖v‖ ^ 2)
    (hz : ∀ t ∈ Ico s T, ‖z t‖ ≤ M) :
    ∀ t ∈ Icc s T, ‖u t‖ ≤ M / d := by
  intro t ht
  by_contra! h
  let r := (M / d + ‖u t‖) / 2
  have hr : M / d < r := by dsimp [r]; linarith
  have hrt : r < ‖u t‖ := by dsimp [r]; linarith
  have hrpos : 0 < r := (div_nonneg hM hd.le).trans_lt hr
  have henergy := fun w hw => hasDerivAt_energy (hsol w hw)
  have hsq := image_le_of_deriv_right_lt_deriv_boundary
    (f := fun w => ‖u w‖ ^ 2) (B := fun _ => r ^ 2) (B' := fun _ => 0)
    (hcont.norm.pow 2) (fun w hw => (henergy w hw).hasDerivWithinAt)
    (by simpa [hinit] using (sq_nonneg r)) (fun w => hasDerivAt_const w (r ^ 2)) (by
      intro w hw heq
      have hnorm : ‖u w‖ = r := by
        change ‖u w‖ ^ 2 = r ^ 2 at heq
        nlinarith [norm_nonneg (u w)]
      have hlin := hA w hw (u w)
      have hf := (re_inner_le_norm (𝕜 := ℂ) (u w) (z w)).trans
        (mul_le_mul_of_nonneg_left (hz w hw) (norm_nonneg _))
      change (⟪u w, z w⟫_ℂ).re ≤ _ at hf
      have hneg : r * (M - r * d) < 0 :=
        mul_neg_of_pos_of_neg hrpos (sub_neg.mpr ((div_lt_iff₀ hd).mp hr))
      rw [hnorm] at hlin hf
      simp only [inner_add_right, Complex.add_re]
      nlinarith only [hlin, hf, hneg]) ht
  exact hrt.not_ge ((sq_le_sq₀ (norm_nonneg _) hrpos.le).mp hsq)

/-- The error equation from [LiAn2026], Lemma 3.3, yields the stated
uniform geometric error bound when the lifted generator has the stipulated
dissipativity margin and the omitted top-degree block has the stated norm bound. -/
theorem carleman_error_norm_le (p : CarlemanParams) (hp : p.Valid) (N : ℕ) (hN : 1 ≤ N)
    (A : ℝ → E →L[ℂ] E) (z η : ℝ → E) {T : ℝ}
    (hinit : η 0 = 0) (hcont : ContinuousOn η (Icc 0 T))
    (hsol : ∀ t ∈ Ico 0 T, HasDerivAt η (A t (η t) + z t) t)
    (hA : ∀ t ∈ Ico 0 T, ∀ v,
      (⟪v, A t v⟫_ℂ).re ≤ -((1 - p.R) * p.b / 2) * ‖v‖ ^ 2)
    (hz : ∀ t ∈ Ico 0 T,
      ‖z t‖ ≤ (N : ℝ) * (p.a / p.γ) * (2 * p.R / (1 + p.R)) ^ (N + 1)) :
    ∀ t ∈ Icc 0 T,
      ‖η t‖ ≤ 2 * (N : ℝ) * p.R / (1 - p.R) * (2 * p.R / (1 + p.R)) ^ N := by
  have hR := p.R_pos hp
  have hd := p.one_sub_R_pos hp
  have ha := hp.a_nonneg
  have hγ := hp.gamma_pos
  have hb := hp.b_pos
  intro t ht
  refine (forced_solution_norm_le A z η (by positivity) (by positivity)
    hinit hcont hsol hA hz t ht).trans ?_
  convert lemma33_rate p hp N hN using 1
  unfold CarlemanParams.muF1
  have hRp : 1 + p.R ≠ 0 := by positivity
  field_simp

end Qatlib.Papers.FastForwardLi26.CarlemanEmbed.EnergyEstimates
