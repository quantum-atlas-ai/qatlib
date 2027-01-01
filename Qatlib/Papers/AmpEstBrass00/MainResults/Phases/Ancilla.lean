/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Phases.Adjusted
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The ancillary coin and the joint success event
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Phases

open scoped Classical
open Real (sqrt pi)

open Real (sin cos)
open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open AmplitudeAmplificationCore
open zoo_amplitude_amplification_known_a_exact

variable {θ α φ ϕ : ℝ} {m : ℕ}


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The joint success test projects the second branch onto the marked
space. The amplified state is entirely in that branch. -/
theorem joint_readout (A : E ≃ₗᵢ[ℂ] E) (e : E) (P : E →L[ℂ] E)
    (a r δ : ℝ) (m : ℕ)
    (hψ : ‖A e‖ = 1) (hP : P (P (A e)) = P (A e))
    (ha : ‖P (A e)‖ ^ 2 = a) (hi : inner ℂ (A e) (P (A e)) = (a:ℂ))
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hd : 0 < δ) (hp : δ < pi/2)
    (hra : r*a = sin δ^2) (hm : (2*(m:ℝ)+1)*δ = pi/2) :
    let v := ExactAmplification.run A e P r (program m)
    ‖P ((sqrt r:ℂ) • A e)‖^2 = sin δ^2 ∧ v.1 = 0 ∧ P v.2 = v.2 ∧
      ‖P v.2‖^2 = 1 := by
  intro v
  have he : ‖P ((sqrt r:ℂ) • A e)‖^2 = sin δ^2 := by
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
      Real.sq_sqrt hr,ha,hra]
  let ψ := A e
  let c := sqrt (1-r)
  let s := sqrt r
  let g : E × E := (0,(s:ℂ) • P ψ)
  let b : E × E := ((c:ℂ) • ψ,(s:ℂ) • (ψ-P ψ))
  have hcs : c^2+s^2=1 := by
    dsimp only [c,s]
    rw [Real.sq_sqrt (by linarith),Real.sq_sqrt hr]
    ring
  have hsq : sin δ^2 = s^2*a := by rw [← hra,show s^2 = r from Real.sq_sqrt hr]
  have hcq : cos δ^2 = 1-s^2*a := by nlinarith [Real.sin_sq_add_cos_sq δ]
  have hs := Real.sin_pos_of_pos_of_lt_pi hd (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo (x := δ) ⟨by linarith [Real.pi_pos],hp⟩
  obtain ⟨hg,hb⟩ := action ψ P c s a hψ hP hi hcs
  have h := rotation (operator ψ P c s) g b δ (s^2*a) hsq hcq hs.ne' hc.ne' hg hb m
  have hsplit : g+b = ((c:ℂ) • ψ,(s:ℂ) • ψ) := by
    apply Prod.ext <;> dsimp [g,b] <;> module
  rw [hsplit,hm,Real.sin_pi_div_two,Real.cos_pi_div_two] at h
  have hv : v = ((↑(1/sin δ):ℂ) • g) := by
    dsimp only [v]
    rw [execution A e P r hr hr1]
    simpa only [zero_div,Complex.ofReal_zero,zero_smul,add_zero] using h
  have hv₀ : v.1 = 0 := by rw [hv]; simp [g]
  have hfix : P v.2 = v.2 := by
    rw [hv]
    simp only [g,Prod.smul_mk,ψ,map_smul,hP]
  refine ⟨he,hv₀,hfix,?_⟩
  have hn : ‖v.1‖^2 + ‖v.2‖^2 = 1 :=
    (exact_state A e P a r δ m hψ hP ha hi hr hr1 hd hp hra hm).1
  rw [hfix]
  simpa [hv₀] using hn

variable [CompleteSpace E] {S : Set ℤ}

/-- The first exact method uses the adjusted angle at the ceiling
iteration and one ancillary qubit. -/
theorem ancillary_coin (hz : (0:ℤ) ∈ S) (basis : HilbertBasis S ℂ E)
    (A : E ≃ₗᵢ[ℂ] E) (χ : ℤ → Bool) (θ : ℝ) (ht : 0 < θ) (hp : θ < pi/2)
    (ha : sin θ ^ 2 = ‖goodProjection basis χ (A (basis ⟨0,hz⟩))‖ ^ 2) :
    let e := basis ⟨0,hz⟩
    let P := goodProjection basis χ
    let m := ⌈ideal θ⌉₊
    let δ := pi / (4*(m:ℝ)+2)
    let r := sin δ ^ 2 / sin θ ^ 2
    let v := ExactAmplification.run A e P r (program m)
    0 ≤ r ∧ r ≤ 1 ∧ sin δ ^ 2 ≤ sin θ ^ 2 ∧
      ExactAmplification.calls (program m) = 2*m+1 ∧
      ‖P ((sqrt r:ℂ) • A e)‖^2 = sin δ^2 ∧ v.1 = 0 ∧ P v.2 = v.2 ∧
      ‖P v.2‖^2 = 1 := by
  intro e P m δ r v
  have hs := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo (x := θ) ⟨by linarith [Real.pi_pos],hp⟩
  have hx : sin θ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have hh := parameters (sin θ ^ 2) (by positivity) hx
  unfold ratio angle at hh
  rw [(ceiling_formula ht hp).1] at hh
  obtain ⟨hd,hp',hr,hr1,hra,hm,_⟩ := hh
  have hle : sin δ ^ 2 ≤ sin θ ^ 2 := by
    exact (show r * sin θ ^ 2 = sin δ ^ 2 from hra).symm.trans_le
      (mul_le_of_le_one_left (sq_nonneg _) hr1)
  have hn : ‖A e‖ = 1 := (A.norm_map _).trans (basis.orthonormal.norm_eq_one _)
  have hi : P (P (A e)) = P (A e) :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  have hu : inner ℂ (A e) (P (A e)) = (↑(sin θ ^ 2):ℂ) := by
    rw [ha]
    change inner ℂ (A e) (P (A e)) = (↑(‖P (A e)‖^2):ℂ)
    have hself : inner ℂ (P (A e)) (P (A e)) = inner ℂ (A e) (P (P (A e))) :=
      Submodule.inner_starProjection_left_eq_right _ _ _
    rw [hi] at hself
    rw [← hself,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  exact ⟨hr,hr1,hle,program_calls m,
    joint_readout A e P _ r δ m hn hi ha.symm hu hr hr1 hd hp' hra hm⟩

end Qatlib.Papers.AmpEstBrass00.MainResults.Phases
