/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Promise.Boundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From the amplitude word to a uniform verified witness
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


/-- Execute the same design for the two inputs in the promise. -/
def output (hN : 0 < N) (S : Finset (Fin N)) (t : ℕ) :=
  promiseRun hN S (design ((t:ℝ)/N)).1 (design ((t:ℝ)/N)).2

/-- The validation bit returns an answer only for an actual marked label. -/
def validate (S : Finset (Fin N)) (i : Fin N) : Option (Fin N) :=
  if i ∈ S then some i else none

def probability (hN : 0 < N) (S : Finset (Fin N)) (t : ℕ) (y : Option (Fin N)) :=
  ∑ i ∈ univ.filter (fun i => validate S i = y), read (output hN S t) i

theorem normalized (hN : 0 < N) (ht : 0 < t) (hb : t ≤ N)
    (S : Finset (Fin N)) (hp : S.card = 0 ∨ S.card = t) :
    ‖(output hN S t).1‖^2 + ‖(output hN S t).2‖^2 = 1 := by
  rw [← read_total]
  rcases hp with h|h
  · obtain ⟨hl,hu⟩ := promise_probability_domain N t hN ht hb
    rw [card_eq_zero.mp h]
    simp only [output,empty_read hN hl hu,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  · subst t
    have hr (i : Fin N) : read (output hN S S.card) i =
        if i ∈ S then 1 / (S.card:ℝ) else 0 := marked_read hN S ht i
    simp_rw [hr]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    field_simp

theorem witness (hN : 0 < N) (ht : 0 < t) (S : Finset (Fin N))
    (h : S.card = t) (i : Fin N) :
    probability hN S t (some i) = if i ∈ S then 1 / (t:ℝ) else 0 := by
  subst t
  unfold probability
  by_cases hi : i ∈ S
  · have hf : univ.filter (fun j => validate S j = some i) = {i} := by
      ext j
      by_cases hj : j ∈ S
      · simp [validate,hj]
      · have hne : j ≠ i := by rintro rfl; exact hj hi
        simp [validate,hj,hne]
    rw [hf,sum_singleton]
    exact marked_read hN S ht i
  · have hf : univ.filter (fun j => validate S j = some i) = ∅ := by
      ext j
      by_cases hj : j ∈ S
      · have hne : j ≠ i := by rintro rfl; exact hi hj
        simp [validate,hj,hne]
      · simp [validate,hj]
    rw [hf,sum_empty,ite_eq_right hi]

theorem reject_empty (hN : 0 < N) (ht : 0 < t) (hb : t ≤ N) :
    probability hN ∅ t none = 1 := by
  unfold probability
  have hf : univ.filter (fun j : Fin N => validate ∅ j = none) = univ := by
    ext i
    simp [validate]
  rw [hf,read_total]
  exact normalized hN ht hb ∅ (.inl rfl)

theorem no_reject (hN : 0 < N) (ht : 0 < t) (S : Finset (Fin N)) (h : S.card = t) :
    probability hN S t none = 0 := by
  subst t
  apply sum_eq_zero
  intro i hi
  have hh := (mem_filter.mp hi).2
  have hm : i ∉ S := by simpa [validate] using hh
  exact (marked_read hN S ht i).trans (ite_eq_right hm)

end Qatlib.Papers.AmpEstBrass00.MainResults.Promise
