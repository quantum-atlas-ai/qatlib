/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Modes.Roots
public import Qatlib.Papers.RecurGrover00.MainResults.Modes.Resolution

@[expose] public section

/-!
# The actual two-mode solution, with both initial means fixed by the input
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Modes

open Qatlib.Foundations.PureStateMath
open Component Word
open Real (pi sqrt)

variable {M L : Type} [Fintype M] [Fintype L]

/-- The numerator with λ₋ in Eq. (3.36). -/
def z₁ (β γ w : ℝ) (x y : ℂ) : ℂ :=
  coefficient (aa β γ w) (bb β w) (phase (plus β γ w)) (phase (minus β γ w))
    x y (phase (minus β γ w))

/-- The numerator with λ₊ and the same denominator in Eq. (3.37). -/
def z₂ (β γ w : ℝ) (x y : ℂ) : ℂ :=
  coefficient (aa β γ w) (bb β w) (phase (plus β γ w)) (phase (minus β γ w))
    x y (phase (plus β γ w))

/-- The reported eigenvectors are independent and satisfy both coordinate
equations for all nontrivial reference rotations on interior weights. -/
theorem basis (β γ : ℝ) {w : ℝ} (hw : 0 < w) (hu : w < 1) (hβ : phase β ≠ 1) :
    let p := phase (plus β γ w)
    let m := phase (minus β γ w)
    let a := aa β γ w
    let b := bb β w
    (m-a)/b - (p-a)/b ≠ 0 ∧ ∀ r ∈ ({p,m} : Set ℂ),
      a + b * ((r-a)/b) = r ∧ cc β γ w + dd β w * ((r-a)/b) = r * ((r-a)/b) :=
  ⟨independent (distinct γ hw hu hβ) (coupling hu hβ),
    columns (trace β γ hw.le hu.le) (determinant β γ w) (coupling hu hβ)⟩

/-- Equations (3.34)–(3.39) hold on the same measured orbit for every
normalized reference vector, including vectors with individual zero entries. -/
theorem solution (β γ : ℝ) (η a : QState (StateIndex M L)) (hη : Normalized η)
    (hw : 0 < mass (good η)) (hu : mass (good η) < 1) (hβ : phase β ≠ 1) (t : ℕ) :
    let w := mass (good η)
    let p := phase (plus β γ w)
    let m := phase (minus β γ w)
    let u := z₁ β γ w (k η a) (l η a)
    let v := z₂ β γ w (k η a) (l η a)
    let y := orbit β γ η a t
    k η y = u*p^t-v*m^t ∧
    l η y = (p-aa β γ w)/bb β w * u*p^t - (m-aa β γ w)/bb β w * v*m^t := by
  let w := mass (good η)
  let f := fun t => k η (orbit β γ η a t)
  let g := fun t => l η (orbit β γ η a t)
  have hs := system β γ η a hη hw hu
  have ht := trace β γ hw.le hu.le
  have hd := determinant β γ w
  have hp := distinct γ hw hu hβ
  exact ⟨solve f g hs ht hd hp t,
    second_coordinate f g hs ht hd hp (coupling hu hβ) t⟩

end Qatlib.Papers.RecurGrover00.MainResults.Modes
