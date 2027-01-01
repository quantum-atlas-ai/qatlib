/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.AbsorbingChain
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.TransitionGap
public import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Entrywise positivity, common limits and the arithmetic of the return times

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {K L : Matrix V V ℝ}
variable {a b d : ℝ} {x y z : V} {n m t : ℕ} {π : V → ℝ}


namespace Chain

/-- A finite transition matrix in row orientation, including self-loops. -/
structure Stochastic (K : Matrix V V ℝ) : Prop where
  /-- Each transition weight is nonnegative. -/
  nonneg : ∀ i j, 0 ≤ K i j
  /-- Each row is a probability distribution. -/
  rows : ∀ i, ∑ j, K i j = 1

/-- The simultaneous limits in (15), keeping full support separate. -/
def Common (K : Matrix V V ℝ) (π : V → ℝ) :=
  ∀ i j, Tendsto (fun n : ℕ => (K^n) i j) atTop (nhds (π j))

/-- Lengths that connect a given ordered pair with positive probability. -/
def lengths (K : Matrix V V ℝ) (i j : V) : Set ℕ :=
  {n | 0 < (K^n) i j}

/-- Irreducibility in Proposition 1. -/
def Irreducible (K : Matrix V V ℝ) :=
  ∀ i j, (lengths K i j).Nonempty

/-- The all-pairs period convention on page seven. -/
def Aperiodic (K : Matrix V V ℝ) :=
  ∀ i j, Nat.setGcd (lengths K i j) = 1

omit [DecidableEq V] in
/-- Composition of finite transition matrices. -/
theorem Stochastic.compose (h : Stochastic K) (h' : Stochastic L) : Stochastic (K*L) := by
  constructor
  · intro i j
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (h.nonneg i k) (h'.nonneg k j)
  · intro i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,h'.rows,mul_one,h.rows]

/-- The walk preserves the row sums at every integer time. -/
theorem Stochastic.power (h : Stochastic K) (n : ℕ) : Stochastic (K^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    constructor
    · intro i j
      rw [Matrix.one_apply]
      split <;> norm_num
    · intro i
      simp [Matrix.one_apply]
  | succ n ih => rw [pow_succ]; exact ih.compose h

/-- Positive transitions can be concatenated. -/
theorem Stochastic.concat (h : Stochastic K)
    (ha : n ∈ lengths K x y) (hb : m ∈ lengths K y z) : n+m ∈ lengths K x z := by
  change 0 < (K^(n+m)) x z
  rw [pow_add,Matrix.mul_apply]
  refine lt_of_lt_of_le (mul_pos (show 0 < (K^n) x y from ha) (show 0 < (K^m) y z from hb)) ?_
  exact Finset.single_le_sum
    (fun i _ => mul_nonneg ((h.power n).nonneg x i) ((h.power m).nonneg i z)) (Finset.mem_univ _)

/-- Eventual positivity forces the gcd of the admissible lengths to be one. -/
theorem consecutive {S : Set ℕ} (h : ∀ᶠ n in atTop, n ∈ S) : Nat.setGcd S = 1 := by
  obtain ⟨t,ht⟩ := eventually_atTop.1 h
  have ha := Nat.setGcd_dvd_of_mem (ht t le_rfl)
  have hb := Nat.setGcd_dvd_of_mem (ht (t+1) (by omega))
  exact Nat.dvd_one.mp (by simpa using Nat.dvd_sub hb ha)

/-- Full support restores the necessary half of Proposition 1. -/
theorem Common.necessary (h : Common K π) (hp : ∀ i, 0 < π i) :
    Irreducible K ∧ Aperiodic K := by
  have hg (i j : V) : ∀ᶠ n in atTop, n ∈ lengths K i j :=
    (h i j).eventually (lt_mem_nhds (hp j))
  exact ⟨fun i j => (hg i j).exists,fun i j => consecutive (hg i j)⟩

/-- Return times are closed under addition. -/
def returns (h : Stochastic K) (i : V) : AddSubmonoid ℕ where
  carrier := lengths K i i
  zero_mem' := by
    change 0 < (K^0) i i
    simp
  add_mem' := h.concat

/-- The numerical semigroup argument needs only the diagonal part of the period test. -/
theorem Stochastic.late (h : Stochastic K) (hi : Irreducible K)
    (ha : ∀ i, Nat.setGcd (lengths K i i) = 1) (i j : V) :
    ∀ᶠ n in atTop, n ∈ lengths K i j := by
  obtain ⟨r,hr⟩ := hi i j
  obtain ⟨s,hs⟩ := Nat.exists_mem_closure_of_ge (lengths K i i)
  filter_upwards [eventually_ge_atTop (s+r)] with n hn
  have he : n-r ∈ AddSubmonoid.closure (lengths K i i) :=
    hs _ (by omega) (by rw [ha]; exact one_dvd _)
  have hsub : AddSubmonoid.closure (lengths K i i) ≤ returns h i :=
    AddSubmonoid.closure_le.mpr (fun _ hh => hh)
  have hh : n-r ∈ lengths K i i := hsub he
  simpa only [Nat.sub_add_cancel (show r ≤ n by omega)] using h.concat hh hr

/-- A single power has all entries strictly positive. -/
theorem Stochastic.primitive (h : Stochastic K) (hi : Irreducible K)
    (ha : ∀ i, Nat.setGcd (lengths K i i) = 1) :
    ∃ n : ℕ, ∀ i j, 0 < (K^n) i j := by
  have hp : ∀ᶠ n in atTop, ∀ i j, n ∈ lengths K i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => h.late hi ha i j
  exact hp.exists

end Chain

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
