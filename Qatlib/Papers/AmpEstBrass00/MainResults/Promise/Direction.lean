/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Promise.Readout
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact direction on the marked inputs
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Promise

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open BHMTTh16 zoo_amplitude_amplification_known_a_exact

variable {N t : ℕ}


/-- Retain the final vector in the amplitude rotation, so that the
probability of each label can be recovered. -/
theorem direction (hN : 0 < N) (S : Finset (Fin N))
    {a r θ : ℝ} {m : ℕ} (ha : (S.card:ℝ)/N = a)
    (hr : 0 ≤ r) (hu : r ≤ 1) (hθ : 0 < θ) (hl : θ < pi/2)
    (hs : r*a = Real.sin θ ^ 2) (hm : (2*(m:ℝ)+1)*θ = pi/2) :
    ∃ z : ℂ, promiseRun hN S r (program m) = (0,z • marked S (flat hN)) ∧
      ‖z‖^2 * a = 1 := by
  let c := sqrt (1-r)
  let s := sqrt r
  let ψ := flat hN
  let P := marked S
  have hp := project_facts hN S
  rw [ha] at hp
  have hu' : c^2+s^2=1 := by
    unfold c s
    rw [Real.sq_sqrt (by linarith only [hu]),Real.sq_sqrt hr]
    ring
  let g : Register N × Register N := (0,(s:ℂ) • P ψ)
  let b : Register N × Register N := ((c:ℂ) • ψ,(s:ℂ) • (ψ-P ψ))
  obtain ⟨hg,hb⟩ := action ψ P c s a (flat_norm hN) hp.1 hp.2 hu'
  have hs' : Real.sin θ ^ 2 = s^2*a := by rw [← hs,show s^2 = r from Real.sq_sqrt hr]
  have hc' : Real.cos θ ^ 2 = 1-s^2*a := by
    linarith only [hs',Real.sin_sq_add_cos_sq θ]
  have hsp := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith only [hθ,hl])
  have hcp := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hθ,hl],hl⟩
  have he := rotation (operator ψ P c s) g b θ (s^2*a) hs' hc' hsp.ne' hcp.ne' hg hb m
  have hgb : g+b = ((c:ℂ) • ψ,(s:ℂ) • ψ) := by
    apply Prod.ext
    · simp [g,b]
    · simp [g,b,smul_sub]
  rw [hgb,hm,Real.sin_pi_div_two,Real.cos_pi_div_two] at he
  refine ⟨((1/Real.sin θ:ℝ):ℂ)*(s:ℂ),?_,?_⟩
  · change ExactAmplification.run (prepare hN) (initial hN) P r (program m) = _
    rw [execution _ _ _ r hr hu, mul_smul]
    simpa only [zero_div,Complex.ofReal_zero,zero_smul,add_zero,g,Prod.smul_mk,smul_zero]
      using! he
  · rw [norm_mul,mul_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,sq_abs,sq_abs,div_pow,one_pow,mul_assoc,← hs']
    exact one_div_mul_cancel (pow_ne_zero _ hsp.ne')

theorem interior_sample (hN : 0 < N) (S : Finset (Fin N)) {a : ℝ}
    (ha : (S.card:ℝ)/N = a) (hp : 0 < a) (hu : a < 1) (i : Fin N) :
    read (promiseRun hN S (design a).1 (design a).2) i =
      if i ∈ S then 1 / (S.card:ℝ) else 0 := by
  obtain ⟨hθ,hl,hr,hb,hs,hm,_⟩ := parameters a hp hu
  obtain ⟨z,hv,hz⟩ := direction hN S ha hr hb hθ hl hs hm
  simp only [design,ite_eq_right hu.ne,hv,on_target]
  suffices ‖z‖^2 / N = 1 / (S.card:ℝ) by rw [this]
  have hc : (S.card:ℝ) ≠ 0 := by
    intro hf
    rw [hf,zero_div] at ha
    exact hp.ne ha
  rw [← ha,← mul_div_assoc,div_eq_iff (by positivity)] at hz
  rw [div_eq_div_iff (by positivity) hc]
  exact hz

end Qatlib.Papers.AmpEstBrass00.MainResults.Promise
