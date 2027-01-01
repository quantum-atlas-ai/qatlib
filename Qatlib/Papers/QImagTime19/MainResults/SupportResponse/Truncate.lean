/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.SupportResponse.Connected

@[expose] public section

/-!
# A normalized readout from small connected physical supports
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.SupportResponse

open Finset
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion
open Qatlib.Papers.QImagTime19.MainResults.SupportSeries

variable {ι : Type} [DecidableEq ι] {P Q D E B : Finset ι}
  {i : ι} {a : ι → Finset ι} {d : ℕ} {b : ℝ}
variable {U : Finset ι} {w : ι → ℝ} {X : Finset ι → Finset ι → ℂ}
variable {J : Type} [DecidableEq J] {S T : Finset J} {label : ι → J}
variable [Fintype J]
variable {start : Finset J} {links : J → Finset J} {q l n : ℕ}

/-- It suffices to enumerate connected supports up to size q+l,
independently of how often each label appears in the ordered word. -/
theorem accuracy (hw : Weak U a w b) (hx : Laws U a w X)
    (hd : D ⊆ U) (hp : i ∉ D)
    (hs : ∀ j ∈ D, j ∈ a i → label j ∈ start)
    (hl : ∀ j ∈ D, ∀ k ∈ D, k ∈ a j → label k ∈ links (label j))
    (hi : w i ≤ 1) (hc : (a i).card ≤ n*q) (ht : 32*n*b ≤ 1)
    (R : Finset (Finset J))
    (hr : ∀ S, Attached start links S → S.card ≤ q+l → S ∈ R) :
    ‖X {i} D - ∑ S ∈ R, coeff (profile label X {i} D) S‖ ≤ 1 / 2^l := by
  have he : X {i} D = profile label X {i} D univ := by simp [profile,select]
  rw [he]
  apply truncate R (root hw hx hd hp hi hc ht label)
  intro S hn hS
  exact disconnected hw hx hd hp hs hl fun h => hn (hr S h hS.le)

end Qatlib.Papers.QImagTime19.MainResults.SupportResponse
