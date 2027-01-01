/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.FluxCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Peaks to either side of an arbitrary cut
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}

/-- The maximum on the left is a local maximum or is adjacent to the cut. -/
theorem left_max (x : ℕ → ℝ) (hk : k < n) :
    ∃ i ≤ k, (i = k ∨ Peak n x i) ∧ ∀ j ≤ k, x j ≤ x i := by
  obtain ⟨i,hi,hx⟩ := Finset.exists_max_image (Finset.Icc 0 k) x
    ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩⟩
  have hh := (Finset.mem_Icc.mp hi).2
  have he (j) (hj : j ≤ k) := hx j (Finset.mem_Icc.mpr ⟨Nat.zero_le _,hj⟩)
  refine ⟨i,hh,?_,he⟩
  rcases hh.eq_or_lt with h|h
  · exact Or.inl h
  exact Or.inr ⟨h.le.trans hk.le,he _ (by omega),fun _ => he _ h⟩

/-- The maximum on the right has the analogous property, also at the last site. -/
theorem right_max (x : ℕ → ℝ) (hk : k < n) :
    ∃ j ≤ n, k < j ∧ (j = k+1 ∨ Peak n x j) ∧ ∀ i, k < i → i ≤ n → x i ≤ x j := by
  obtain ⟨j,hj,hx⟩ := Finset.exists_max_image (Finset.Icc (k+1) n) x
    ⟨n,Finset.mem_Icc.mpr ⟨hk,le_rfl⟩⟩
  obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hj
  have he (i) (hi : k < i) (hi' : i ≤ n) := hx i (Finset.mem_Icc.mpr ⟨hi,hi'⟩)
  refine ⟨j,hr,hl,?_,he⟩
  rcases hl.eq_or_lt with h|h
  · exact Or.inl h.symm
  exact Or.inr ⟨hr,he _ (by omega) (by omega),fun hh => he _ (by omega) hh⟩

/-- Uniform cut comparison for all ordered positions and times strictly before the endpoint. -/
theorem uniform_flux (hw : Wells q t θ φ) (hq : 3 ≤ q) (hε : instantonAction q t θ φ < ε) :
    ∀ᶠ n in atTop, ∀ s x, Mode q n s x → ∀ k, k < n →
      ∀ i j, i ≤ k → k < j → j ≤ n →
        (x i*x j)^2 ≤ exp (n*ε)*flux n s x k := by
  apply all_limits
  intro U hU
  apply all_choices
  intro S
  apply all_choices
  intro X
  apply Ultrafilter.eventually_imp.mpr
  intro hm
  apply all_choices
  intro K
  apply Ultrafilter.eventually_imp.mpr
  intro hk
  obtain ⟨A,hA⟩ := ActionRate.select (P := fun n i =>
    i ≤ K n ∧ (i = K n ∨ Peak n (X n) i) ∧ ∀ j ≤ K n, X n j ≤ X n i)
    (hk.mono fun n h => left_max (X n) h)
  obtain ⟨B,hB⟩ := ActionRate.select (P := fun n j =>
    j ≤ n ∧ K n < j ∧ (j = K n+1 ∨ Peak n (X n) j) ∧ ∀ i, K n < i → i ≤ n → X n i ≤ X n j)
    (hk.mono fun n h => right_max (X n) h)
  have hr := cut_flux hw hq hU hm (hB.mono fun _ h => h.1) ((hA.and hB).mono
    fun _ h => ⟨h.1.1,h.2.2.1⟩) (hA.mono fun _ h => h.2.1) (hB.mono fun _ h => h.2.2.1) hε
  filter_upwards [hm,hk,hA,hB,hr] with n h hn hl ht he
  intro i j hi hj hj'
  have ha := (h.pos (hi.trans hn.le)).le
  have hb := (h.pos hj').le
  exact (pow_le_pow_left₀ (mul_nonneg ha hb)
    (mul_le_mul (hl.2.2 i hi) (ht.2.2.2 j hj hj') hb (h.pos (hl.1.trans hn.le)).le) 2).trans he

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
