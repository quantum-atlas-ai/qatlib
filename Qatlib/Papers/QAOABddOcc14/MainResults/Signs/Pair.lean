/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Signs.Turn
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Pair the assignments of one equation sign in (47)–(49)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Signs

variable {n : ℕ}

open Readout Incidence
open Real (pi)
open scoped BigOperators

variable {T : Finset (Triple n)} {p q : Triple n}

/-- A permutation of the assignment space preserves its uniform average. -/
theorem pair_mean {α : Type} [Fintype α] (e : Equiv.Perm α) (f g : α → ℝ)
    (c : ℝ) (h : ∀ i, f i + f (e i) = 2 * c * g i) :
    (𝔼 i, f i) = c * 𝔼 i, g i := by
  have he : (𝔼 i, f (e i)) = 𝔼 i, f i :=
    Fintype.expect_equiv e _ _ (fun _ => rfl)
  have h₂ : (𝔼 i, (f i + f (e i))) = 𝔼 i, 2 * c * g i :=
    Finset.expect_congr rfl fun i _ => h i
  rw [Finset.expect_add_distrib,he,← Finset.mul_expect] at h₂
  linarith

/-- Signed sine for a selected subset of the surviving neighbours. -/
def partialSignal (p : Triple n) (γ : ℝ) (x : Basis n) (S : Finset (Triple n))
    (ε : T → Bool) : ℝ :=
  entry ε p x * Real.sin (γ * (entry ε p x + ∑ a ∈ S, entry ε a x))

/-- A pair of opposite values at a new neighbouring equation contributes
exactly one cosine, without assumptions on overlaps among the other bits. -/
theorem pair_sum (γ : ℝ) (x : Basis n) (ε : T → Bool)
    {S : Finset (Triple n)} (hq : q ∈ T) (hs : q ∉ S) (hne : p ≠ q) :
    partialSignal p γ x (insert q S) ε +
      partialSignal p γ x (insert q S) (turn T q ε) =
    2 * Real.cos γ * partialSignal p γ x S ε := by
  have he : (∑ a ∈ S, entry (turn T q ε) a x) = ∑ a ∈ S, entry ε a x := by
    exact Finset.sum_congr rfl fun _ ha => turn_other (by rintro rfl; contradiction) _ _
  simp only [partialSignal, Finset.sum_insert hs, turn_self,turn_other hne,he]
  set d := entry ε p x
  set s := ∑ a ∈ S, entry ε a x
  rw [show γ * (d + (entry ε q x + s)) = γ * (d + s) + γ * entry ε q x by ring,
    show γ * (d + (-entry ε q x + s)) = γ * (d + s) - γ * entry ε q x by ring,
    Real.sin_add,Real.sin_sub]
  have hc : Real.cos (γ * entry ε q x) = Real.cos γ := by
    rcases entry_cases hq ε x with h|h <;> simp [h]
  rw [hc]; ring

/-- Iterate cancellation of the random signs. The center's contribution
does not require any independence among the exterior bits. -/
theorem sign_average (γ : ℝ) (x : Basis n) (hp : p ∈ T)
    (S : Finset (Triple n)) (hS : S ⊆ T) (hne : p ∉ S) :
    (𝔼 ε : T → Bool, partialSignal p γ x S ε) = Real.sin γ * Real.cos γ ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    have he (ε : T → Bool) : partialSignal p γ x ∅ ε = Real.sin γ := by
      rcases entry_cases hp ε x with h|h <;> simp [partialSignal,h]
    simp only [he,Fintype.expect_const,Finset.card_empty,pow_zero,mul_one]
  | @insert q S hq ih =>
    have h := Finset.insert_subset_iff.mp hS
    simp only [Finset.mem_insert,not_or] at hne
    rw [pair_mean (turn T q) _ (partialSignal p γ x S) (Real.cos γ)
      (fun ε => pair_sum _ _ ε h.1 hq hne.1),ih h.2 hne.2,Finset.card_insert_of_notMem hq,
      pow_succ]
    ring

end Qatlib.Papers.QAOABddOcc14.MainResults.Signs
