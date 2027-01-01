/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.BlockErrors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The block of other labels with the same fixed support

The number of these labels is at most D when an original site is
used at most D+1 times. At γ=1/√D the accumulated sine error is at
most γ and the cosine attenuation loses at most 2γ².
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Fixed

open Readout Estimate Greedy

variable {V P : Type} [Fintype P] {m D : ℕ}

/-- All labels that select the same fixed monomial, except the marked one. -/
def others [DecidableEq V] (A : Drive V P m) (u : Fin m) :=
  (Finset.univ.filter fun i => A.support i = A.support u).erase u

/-- Total coefficient at the marked monomial, as in (A.5). -/
def merged [DecidableEq V] (A : Drive V P m) (u : Fin m) (ω : Fin m → P) :=
  ∑ i, if A.support i = A.support u then A.amplitude i (ω i) else 0

variable {A : Drive V P m}

/-- Restoring the marked coordinate gives precisely the merged sum. -/
theorem restore [DecidableEq V] (A : Drive V P m) (u : Fin m) (γ : ℝ) (ω : Fin m → P) :
    2*γ*merged A u ω = total A γ (insert u (others A u)) ω := by
  rw [merged,← Finset.sum_filter,total,subtotal,others,Finset.insert_erase
    (show u ∈ Finset.univ.filter (fun i => A.support i = A.support u) by simp)]

/-- Incidence bound for the remaining block, without assuming distinct supports. -/
theorem size [DecidableEq V] (hd : A.degree (D+1)) (u : Fin m) :
    (others A u).card ≤ D := by
  obtain ⟨v,hv⟩ := A.active u
  refine (Finset.card_le_card ?_).trans (A.rest_single hd hv)
  intro i hi
  obtain ⟨hne,he⟩ := Finset.mem_erase.mp hi
  rw [Drive.rest,Drive.single]
  exact Finset.mem_erase.mpr ⟨hne,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by rw [(Finset.mem_filter.mp he).2]; exact hv⟩⟩

variable [DecidableEq P] (ha : A.bounded) (hc : A.centered) (hD : 0 < D)
include ha hc hD

/-- The unmarked sine aggregate at the paper's angle. -/
theorem small_sine {S : Finset (Fin m)} (hs : S.card ≤ D) :
    |sine A (phaseAngle D) S| ≤ phaseAngle D := by
  obtain ⟨hp,hu,he,_⟩ := phase_scale hD
  refine (cubic ha hc hp.le hu S).trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hs) (pow_nonneg hp.le 3)).trans_eq ?_)
  rw [pow_succ,← mul_assoc,he,one_mul]

/-- Explicit damping with arbitrary common variance bound. -/
theorem large_cosine {S : Finset (Fin m)} (hs : S.card ≤ D) {M : ℝ}
    (hM : 0 ≤ M) (hv : ∀ i ∈ S, A.second i ≤ M) :
    Real.exp (-2*M) ≤ cosine A (phaseAngle D) S + 2*phaseAngle D^2 := by
  obtain ⟨hp,hu,he,_⟩ := phase_scale hD
  let g := phaseAngle D
  have hn : (S.card:ℝ)*g^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (sq_nonneg g)).trans_eq he
  have hl : -2*M ≤ -2*g^2*M*S.card := by
    linarith only [mul_le_mul_of_nonneg_right hn hM]
  refine (Real.exp_le_exp.mpr hl).trans ((damp ha hc hp.le hu S hM hv).trans ?_)
  refine add_le_add le_rfl ?_
  have hs₂ := pow_le_pow_left₀ (by positivity : 0 ≤ (S.card:ℝ)*g^2) hn 2
  change (S.card:ℝ)*g^4 + (S.card:ℝ)^2*g^6 ≤ 2*g^2
  linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg g),
    mul_le_mul_of_nonneg_right hs₂ (sq_nonneg g)]

end Qatlib.Papers.QAOACSP16.MainResults.Fixed
