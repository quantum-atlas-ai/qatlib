/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Mixed derivatives of an operator product

[GilyenArunachalamWiebe2019], Lemma 27
([arXiv v3, §5.5](https://arxiv.org/pdf/1711.00465v3#page=31)),
bounds the growth of coordinate derivatives under multiplication. The estimate
holds for any designated family of directions and any real normed algebra.
The two Leibniz terms preserve multiplication order.
-/

namespace Qatlib.Papers.QGradient17.ReadoutTools

open scoped ContDiff

variable {E A I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

/-- Differentiating in a fixed direction accounts for the final slot of the higher derivative. -/
private theorem iterated_fderiv_direction {f : E → A} (hf : ContDiff ℝ ∞ f) {k : ℕ}
    (x : E) (v : Fin (k + 1) → E) :
    iteratedFDeriv ℝ k (fun y => fderiv ℝ f y (v (Fin.last k))) x (Fin.init v) =
      iteratedFDeriv ℝ (k + 1) f x v := by
  let e := ContinuousLinearMap.apply ℝ A (v (Fin.last k))
  have hd : ContDiff ℝ (k : ℕ∞ω) (fderiv ℝ f) := hf.fderiv_right (by simp)
  change iteratedFDeriv ℝ k (e ∘ fderiv ℝ f) x (Fin.init v) = _
  rw [e.iteratedFDeriv_comp_left hd.contDiffAt le_rfl, iteratedFDeriv_succ_apply_right]
  rfl

/-- The coordinate derivative bound of a smooth product gains a factor of two at each order.
The multipliers allow the two factors to have different zeroth-order bounds. -/
theorem mixed_derivative_mul_bound (dir : I → E) (x : E) (γ a b : ℝ)
    (f g : E → A) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf_bound : ∀ (j : ℕ) (α : Fin j → I),
      ‖iteratedFDeriv ℝ j f x (fun i => dir (α i))‖ ≤ a * γ ^ j)
    (hg_bound : ∀ (j : ℕ) (α : Fin j → I),
      ‖iteratedFDeriv ℝ j g x (fun i => dir (α i))‖ ≤ b * γ ^ j)
    (k : ℕ) (α : Fin k → I) :
    ‖iteratedFDeriv ℝ k (f * g) x (fun i => dir (α i))‖ ≤ a * b * (2 * γ) ^ k := by
  induction k generalizing a b f g with
  | zero =>
    have ha : ‖f x‖ ≤ a := by simpa using hf_bound 0 α
    have hb : ‖g x‖ ≤ b := by simpa using hg_bound 0 α
    simpa using (norm_mul_le (f x) (g x)).trans
      (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
  | succ k ih =>
    let last := α (Fin.last k)
    let df : E → A := fun y => fderiv ℝ f y (dir last)
    let dg : E → A := fun y => fderiv ℝ g y (dir last)
    let ev := ContinuousLinearMap.apply ℝ A (dir last)
    have hdf : ContDiff ℝ ∞ df := ev.contDiff.comp (hf.fderiv_right (by simp))
    have hdg : ContDiff ℝ ∞ dg := ev.contDiff.comp (hg.fderiv_right (by simp))
    have shift (u : E → A) (c : ℝ) (hu : ContDiff ℝ ∞ u)
        (hbound : ∀ (j : ℕ) (β : Fin j → I),
          ‖iteratedFDeriv ℝ j u x (fun i => dir (β i))‖ ≤ c * γ ^ j)
        (j : ℕ) (β : Fin j → I) :
        ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ u y (dir last)) x
          (fun i => dir (β i))‖ ≤ (c * γ) * γ ^ j := by
      let β' : Fin (j + 1) → I := Fin.snoc (α := fun _ => I) β last
      have hs := iterated_fderiv_direction hu x (fun i => dir (β' i))
      have hinit : Fin.init (fun i => dir (β' i)) = fun i => dir (β i) := by
        funext i
        change dir (β' i.castSucc) = dir (β i)
        simp [β']
      have hlast : dir (β' (Fin.last j)) = dir last := by simp [β']
      rw [hinit, hlast] at hs
      rw [hs]
      convert hbound (j + 1) β' using 1
      rw [pow_succ]
      ring
    have hproduct : (fun y => fderiv ℝ (f * g) y (dir last)) = df * g + f * dg := by
      funext y
      rw [fderiv_mul' (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)]
      change f y * dg y + df y * g y = df y * g y + f y * dg y
      exact add_comm _ _
    let β := Fin.init α
    have hleft := ih (a * γ) b df g hdf hg (shift f a hf hf_bound) hg_bound β
    have hright := ih a (b * γ) f dg hf hdg hf_bound (shift g b hg hg_bound) β
    have hsplit : iteratedFDeriv ℝ k (fun y => fderiv ℝ (f * g) y (dir last))
        x (fun i => dir (β i)) = iteratedFDeriv ℝ (k + 1) (f * g) x (fun i => dir (α i)) :=
      iterated_fderiv_direction (hf.mul hg) x (fun i => dir (α i))
    have hl : ContDiffAt ℝ (k : ℕ∞ω) (df * g) x :=
      ((hdf.mul hg).of_le (by simp)).contDiffAt
    have hr : ContDiffAt ℝ (k : ℕ∞ω) (f * dg) x :=
      ((hf.mul hdg).of_le (by simp)).contDiffAt
    rw [← hsplit, hproduct, iteratedFDeriv_add_apply hl hr]
    calc
      _ ≤ ‖iteratedFDeriv ℝ k (df * g) x (fun i => dir (β i))‖ +
          ‖iteratedFDeriv ℝ k (f * dg) x (fun i => dir (β i))‖ := norm_add_le _ _
      _ ≤ (a * γ) * b * (2 * γ) ^ k + a * (b * γ) * (2 * γ) ^ k :=
        add_le_add hleft hright
      _ = _ := by rw [pow_succ]; ring

/-- Lemma 27: two factors with growth rate γ have product growth rate 2γ
along the same coordinate directions. -/
theorem mixed_derivative_mul (dir : I → E) (x : E) (γ : ℝ) (f g : E → A)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf_bound : ∀ (j : ℕ) (α : Fin j → I),
      ‖iteratedFDeriv ℝ j f x (fun i => dir (α i))‖ ≤ γ ^ j)
    (hg_bound : ∀ (j : ℕ) (α : Fin j → I),
      ‖iteratedFDeriv ℝ j g x (fun i => dir (α i))‖ ≤ γ ^ j)
    (k : ℕ) (α : Fin k → I) :
    ‖iteratedFDeriv ℝ k (f * g) x (fun i => dir (α i))‖ ≤ (2 * γ) ^ k := by
  simpa only [one_mul] using mixed_derivative_mul_bound dir x γ 1 1 f g hf hg
    (by simpa only [one_mul] using hf_bound) (by simpa only [one_mul] using hg_bound) k α

end Qatlib.Papers.QGradient17.ReadoutTools
