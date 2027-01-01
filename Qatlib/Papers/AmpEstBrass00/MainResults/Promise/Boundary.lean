/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Promise.Direction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Promise algorithm on empty and fully marked inputs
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


theorem full_design (hN : 0 < N) (S : Finset (Fin N)) :
    promiseRun hN S (design 1).1 (design 1).2 = (flat hN, 0) := by
  simp [design,promiseRun,ExactAmplification.run,ExactAmplification.step,
    flat,prepare,initial]

theorem empty_program (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (m : ℕ) :
    promiseRun hN ∅ r (program m) =
      ((sqrt (1-r):ℂ) • flat hN,(sqrt r:ℂ) • flat hN) := by
  let c := sqrt (1-r)
  let s := sqrt r
  let ψ := flat hN
  have hcs : c^2+s^2=1 := by
    unfold c s
    rw [Real.sq_sqrt (by linarith only [hu]),Real.sq_sqrt hr]
    ring
  have hp : operator ψ 0 c s ((c:ℂ) • ψ,(s:ℂ) • ψ) = ((c:ℂ) • ψ,(s:ℂ) • ψ) := by
    have he := (action ψ 0 c s 0 (flat_norm hN) (by simp) (by simp) hcs).2
    simpa using he
  change ExactAmplification.run (prepare hN) (initial hN) (marked ∅) r (program m) = _
  have h0 : marked (∅ : Finset (Fin N)) = 0 := promise_empty_projection N
  rw [h0,execution _ _ _ r hr hu]
  exact Function.iterate_fixed hp m

theorem full_read (hN : 0 < N) (S : Finset (Fin N)) (i : Fin N) :
    read (promiseRun hN S (design 1).1 (design 1).2) i = 1 / (N:ℝ) := by
  rw [full_design,read,flat,uniform_mass]
  simp

theorem empty_read (hN : 0 < N) {a : ℝ} (hp : 0 < a) (hu : a ≤ 1) (i : Fin N) :
    read (promiseRun hN ∅ (design a).1 (design a).2) i = 1 / (N:ℝ) := by
  rcases hu.eq_or_lt with rfl|h
  · exact full_read hN ∅ i
  obtain ⟨_,_,hr,hb,_⟩ := parameters a hp h
  simp only [design,ite_eq_right h.ne,empty_program hN hr hb,read,PiLp.smul_apply,
    norm_smul,mul_pow,flat,uniform_mass,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by linarith only [hb] : 0 ≤ 1-ratio a), Real.sq_sqrt hr]
  ring

theorem marked_read (hN : 0 < N) (S : Finset (Fin N)) (ht : 0 < S.card) (i : Fin N) :
    let a := (S.card:ℝ)/N
    read (promiseRun hN S (design a).1 (design a).2) i =
      if i ∈ S then 1 / (S.card:ℝ) else 0 := by
  intro a
  have hn : S.card ≤ N := by simpa using S.card_le_univ
  obtain ⟨hp,hu⟩ := promise_probability_domain N S.card hN ht hn
  rcases hn.eq_or_lt with h|h
  · have he : S = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin,h])
    have ha : a = 1 := by unfold a; rw [h,div_self (by positivity)]
    rw [ha,full_read,h,ite_eq_left (he.symm ▸ mem_univ i)]
  · exact interior_sample hN S rfl hp ((div_lt_one (by positivity)).mpr (by exact_mod_cast h)) i

end Qatlib.Papers.AmpEstBrass00.MainResults.Promise
