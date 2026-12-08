/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.Sharpness.StoppingTree
public import Mathlib.Data.Fin.Embedding

/-!
# A long certificate for the short-circuit example

[Turturean2026], §9.1, pp. 54–55. The uniform mean number of queries of the tree in
`StoppingTree` stays below two while certificates at the exceptional positive input must
specify every suffix coordinate.
-/

@[expose] public section

namespace Qatlib.Papers.Influence26
open Qatlib.Papers.Influence26 (Cube)

open Qatlib.Concepts.QueryComplexity.AdaptiveInfo.ClassicalDefs

/-- The exceptional positive instance has a negative leading sign and an all-positive suffix. -/
def exceptionalInput (n : ℕ) : Cube (n + 1) :=
  Fin.cons true (fun _ => false)

/-- Agreement with the input on the certificate forces the same Boolean output. -/
def IsCertificate {n : ℕ} (f : Cube n → Bool) (x : Cube n) (C : Finset (Fin n)) : Prop :=
  ∀ y, (∀ i ∈ C, y i = x i) → f y = f x

/-- Every suffix sign must occur in a certificate at the exceptional positive instance. -/
theorem exceptional_certificate_contains_suffix (n : ℕ) (C : Finset (Fin (n + 1)))
    (hc : IsCertificate (fun x => (run x (firstOrAllPositiveTree n)).1) (exceptionalInput n) C)
    (j : Fin n) : j.succ ∈ C := by
  classical
  by_contra hj
  let y := Function.update (exceptionalInput n) j.succ true
  have hagree : ∀ i ∈ C, y i = exceptionalInput n i := by
    intro i hi
    have hne : i ≠ j.succ := by
      rintro rfl
      exact hj hi
    exact Function.update_of_ne hne _ _
  have hx : (run (exceptionalInput n) (firstOrAllPositiveTree n)).1 = true :=
    (firstOrAllPositiveTree_accepts n _).2 (Or.inr (by intro k; simp [exceptionalInput]))
  have haccept := (firstOrAllPositiveTree_accepts n y).1 ((hc y hagree).trans hx)
  rcases haccept with hfirst | htail
  · have hne : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    simp [y, Function.update_of_ne hne, exceptionalInput] at hfirst
  · simpa [y] using htail j

/-- At least n of the n+1 coordinates are needed to certify this particular input. -/
theorem exceptional_certificate_card (n : ℕ) (C : Finset (Fin (n + 1)))
    (hc : IsCertificate (fun x => (run x (firstOrAllPositiveTree n)).1) (exceptionalInput n) C) :
    n ≤ C.card := by
  have hsub : (Finset.univ : Finset (Fin n)).map (Fin.succEmb n) ⊆ C := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact exceptional_certificate_contains_suffix n C hc j
  simpa using Finset.card_le_card hsub

/-- The suffix itself is a certificate, so the lower bound on its cardinality is attained. -/
theorem exceptional_suffix_is_certificate (n : ℕ) :
    IsCertificate (fun x => (run x (firstOrAllPositiveTree n)).1) (exceptionalInput n)
      ((Finset.univ : Finset (Fin n)).map (Fin.succEmb n)) := by
  intro y hagree
  have sameTail : ∀ j : Fin n, y j.succ = false := by
    intro j
    have hmem : j.succ ∈ (Finset.univ : Finset (Fin n)).map (Fin.succEmb n) :=
      Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
    simpa [exceptionalInput] using hagree j.succ hmem
  exact ((firstOrAllPositiveTree_accepts n _).2 (Or.inr sameTail)).trans
    ((firstOrAllPositiveTree_accepts n _).2 (Or.inr (by intro j; simp [exceptionalInput]))).symm

end Qatlib.Papers.Influence26
