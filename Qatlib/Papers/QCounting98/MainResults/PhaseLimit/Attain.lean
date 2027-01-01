/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.PhaseLimit.Minimum

@[expose] public section

/-!
# The phase-matched word attains the exact lower bound for every input angle
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.PhaseLimit

open Real (pi sin cos)
open Qatlib.Papers.AmpEstBrass00.MainResults.Phases

variable {θ α φ ϕ : ℝ}

open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open AmplitudeAmplificationCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Qatlib.Papers.QCounting98.MainResults.Certainty
open Real (arcsin)

theorem ordinary_sequence (m : ℕ) : ordinary m = sequence (List.replicate m (pi,pi)) := by
  have hh : phase pi = -1 := Complex.exp_pi_mul_I
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ordinary, ih, List.replicate_succ, sequence, hh]

variable {S : Set ℤ}

/-- For the same oracle on the original space, the second method uses
the minimum possible number of phase pairs among all choices of angles. -/
theorem optimal (hz : (0 : ℤ) ∈ S) (basis : HilbertBasis S ℂ E)
    (A : E ≃ₗᵢ[ℂ] E) (χ : ℤ → Bool) (ht : 0 < θ) (hu : θ < pi/2)
    (ha : sin θ ^ 2 = ‖goodProjection basis χ (A (basis ⟨0, hz⟩))‖ ^ 2) :
    let P := goodProjection basis χ
    let e := basis ⟨0,hz⟩
    let exactWords : Set (List (ℝ × ℝ)) :=
      {ps | ‖P (run A e P (sequence ps) e)‖^2 = 1}
    IsLeast (List.length '' exactWords) ⌈ideal θ⌉₊ ∧
      IsLeast ((fun ps => calls (sequence ps)) '' exactWords) (2*⌈ideal θ⌉₊ + 1) := by
  intro P e exactWords
  let G := amplitudeEstimationGoodSubspace basis (fun i => χ i.val)
  obtain ⟨w, hs, hc, _, hw⟩ := second hz basis A χ ht hu ha
  have hseq : ∃ ps, w = sequence ps := by
    rcases hs with ⟨_, h⟩ | ⟨_, u, v, _, h⟩
    · exact ⟨_, h.trans (ordinary_sequence _)⟩
    exact ⟨(u,v) :: List.replicate ⌊ideal θ⌋₊ (pi,pi), by rw [h, adjusted, ordinary_sequence]; rfl⟩
  obtain ⟨ps, he⟩ := hseq
  rw [he, length] at hc
  have hps : ps ∈ exactWords := by rw [he] at hw; exact hw
  have lower (qs : List (ℝ × ℝ)) (hq : qs ∈ exactWords) :
      ⌈ideal θ⌉₊ ≤ qs.length ∧ 2*⌈ideal θ⌉₊ + 1 ≤ calls (sequence qs) :=
    minimum A e (basis.orthonormal.1 _) G ht hu ha.ge qs hq
  constructor
  · refine ⟨⟨ps, hps, by omega⟩, ?_⟩
    rintro _ ⟨qs,hq,rfl⟩
    exact (lower qs hq).1
  refine ⟨⟨ps,hps,(length ps).trans hc⟩, ?_⟩
  rintro _ ⟨qs,hq,rfl⟩
  exact (lower qs hq).2

end Qatlib.Papers.QCounting98.MainResults.PhaseLimit
