/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.OddClock.Prepared
public import Qatlib.Papers.RecurGrover00.MainResults.OddClock.Parity

@[expose] public section

/-!
# An unattained envelope on the paper's prescribed initialization
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.OddClock

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
open Written
variable {β w : ℝ}

/-- At every odd clock, the reference-prepared run has real envelope
one but fails to attain it at every integer. The exact paired gap is
impossible on the same instance. -/
theorem obstruction {n : ℕ} (hn : 1 ≤ n) :
    let w := weight n
    let η := Example.reference w
    let x := k η η
    let y := l η η
    let d := ω pi pi (mass (good η))
    let R := mass (residual (good η) (good η))
    Normalized η ∧ mass (good η) = w ∧ x = 1 ∧ y = 1 ∧
      peak R w (z₁ pi pi w x y) (z₂ pi pi w x y) = 1 ∧
      (∀ t : ℕ, generalizedSuccess pi pi η η t < 1) ∧
      ¬ ∃ i j : ℕ, (j:ℝ)-i = pi/(2*d) := by
  intro w η x y d R
  obtain ⟨hw,hu,hf⟩ := frequency hn
  have hη := Example.normalized_ref hw.le hu.le
  have he := Example.weight hw.le
  have hp : 0 < mass (good η) := by rwa [show mass (good η) = w from he]
  have hq : mass (good η) < 1 := by rwa [show mass (good η) = w from he]
  obtain ⟨hx,hy,_,_,hh⟩ := Repair.optimal η hη hp hq
  have hd : d = 2*angle n := by unfold d; rw [show mass (good η) = w from he,hf]
  rw [show mass (good η) = w from he] at hh
  refine ⟨hη,he,hx,hy,hh,?_,?_⟩
  · intro t
    have hs := success η hη hp hq t
    rw [hs]
    change sin (d/2+d*t)^2 < 1
    rw [hd]
    exact missed n t
  · rw [hd]
    exact gap n

end Qatlib.Papers.RecurGrover00.MainResults.OddClock
