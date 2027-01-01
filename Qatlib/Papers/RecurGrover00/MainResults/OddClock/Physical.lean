/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.OddClock.Readout

@[expose] public section

/-!
# Small-weight physical counterexamples with the prescribed preparation reused
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.OddClock

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
open Written
variable {β w : ℝ}
open Qatlib.Foundations.QueryWordCore.Circuit
open Matrix

/-- No small-weight threshold guarantees an integer optimum or even the
prescribed integer gap. This uses the reference column itself as input and
reuses the same unitary throughout the program. -/
theorem arbitrarily_small (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : Matrix Example.Register Example.Register ℂ, A ∈ unitaryGroup _ ℂ ∧
      let s : Example.Register := .inl ()
      let η := ApplyGate A (Ket s)
      let w := mass (good η)
      let d := ω pi pi w
      let x := k η η
      let y := l η η
      let R := mass (residual (good η) (good η))
      Normalized η ∧ 0 < w ∧ w < δ ∧ w < 1 ∧ x = 1 ∧ y = 1 ∧
        peak R w (z₁ pi pi w x y) (z₂ pi pi w x y) = 1 ∧
        (∀ t : ℕ, let v := program A A s pi t
          IsUnitaryCircuit v ∧ QueryCount v = t ∧ GateCount v = 3*t+1 ∧
          MeasureProb (Run (generalizedPhaseQuery pi) v (Ket s))
            (generalizedMarkedEvent Unit Unit) < 1) ∧
        ¬ ∃ i j : ℕ, (j:ℝ)-i = pi/(2*d) := by
  obtain ⟨n,hn,hs⟩ := small hδ
  obtain ⟨hw,hu,_⟩ := frequency hn
  obtain ⟨hη,he,hx,hy,hp,ht,hg⟩ := obstruction hn
  obtain ⟨A,hA,ha⟩ := prepare (.inl ()) _ hη
  refine ⟨A,hA,?_⟩
  dsimp only
  rw [ha]
  refine ⟨hη,by rwa [he],by rwa [he],by rwa [he],hx,hy,?_,?_,hg⟩
  · rw [he]
    exact hp
  · intro t
    obtain ⟨hl,hq,hc⟩ := resources A A (.inl ()) pi t hA hA
    refine ⟨hl,hq,hc,?_⟩
    have h := (measured A hA (.inl ()) pi pi A (.inl ()) t).2
    rw [ha] at h
    exact h.trans_lt (ht t)

end Qatlib.Papers.RecurGrover00.MainResults.OddClock
