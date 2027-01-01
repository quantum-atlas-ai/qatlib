/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.MarkovPowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Column minima and the limiting law of a positive power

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

/-- Values already attained as lower bounds across an entire column. -/
def floors (K : Matrix V V ℝ) (j : V) : Set ℝ :=
  {a | ∃ n : ℕ, ∀ i, a ≤ (K^n) i j}

/-- The candidate limiting mass, defined directly from the original kernel. -/
def law (K : Matrix V V ℝ) (j : V) := sSup (floors K j)

omit [DecidableEq V] in
/-- A probability vector has no entry above one. -/
theorem Stochastic.le_one (h : Stochastic K) (i j : V) : K i j ≤ 1 :=
  (Finset.single_le_sum (f := fun k => K i k) (fun k _ => h.nonneg i k)
    (Finset.mem_univ j)).trans_eq (h.rows i)

/-- Zero supplies an initial lower bound. -/
theorem Stochastic.zero (h : Stochastic K) (j : V) : 0 ∈ floors K j :=
  ⟨0,fun i => (h.power 0).nonneg i j⟩

/-- All common lower bounds are at most one. -/
theorem Stochastic.bounded (h : Stochastic K) (j : V) : BddAbove (floors K j) := by
  refine ⟨1,?_⟩
  rintro _ ⟨n,hn⟩
  exact (hn j).trans ((h.power n).le_one j j)

/-- Any common column lower bound is a lower bound on its limiting mass. -/
theorem Stochastic.floor_le (h : Stochastic K) (hn : ∀ i, a ≤ (K^n) i y) :
    a ≤ law K y := le_csSup (h.bounded y) ⟨n,hn⟩

/-- Once a bound is reached it holds at every later time. -/
theorem Stochastic.preserve (h : Stochastic K) (hn : ∀ i, a ≤ (K^n) i y)
    (hm : n ≤ m) (i : V) : a ≤ (K^m) i y := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm,pow_add,Matrix.mul_apply]
  have he : a = ∑ j, (K^r) i j*a := by rw [← Finset.sum_mul,(h.power r).rows,one_mul]
  exact he.le.trans (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hn j) ((h.power r).nonneg i j))

/-- Every value below the supremum is eventually a strict common lower bound. -/
theorem Stochastic.above (h : Stochastic K) (ha : a < law K y) :
    ∀ᶠ n : ℕ in atTop, ∀ i, a < (K^n) i y := by
  obtain ⟨b,⟨n,hn⟩,hb⟩ := exists_lt_of_lt_csSup ⟨0,h.zero y⟩ ha
  filter_upwards [eventually_ge_atTop n] with m hm i
  exact hb.trans_le (h.preserve hn hm i)

/-- Excess at one entry gives a uniform improvement once a positive column is available. -/
theorem Stochastic.improve (h : Stochastic K)
    (hn : ∀ i, a ≤ (K^n) i y) (ht : ∀ i, d ≤ (K^t) i x) :
    a + d*((K^n) x y-a) ≤ law K y := by
  apply h.floor_le (n := t+n)
  intro i
  rw [pow_add,Matrix.mul_apply]
  have hb := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => (K^t) i j*((K^n) j y-a))
    (fun j _ => mul_nonneg ((h.power t).nonneg i j) (sub_nonneg.mpr (hn j))) (Finset.mem_univ x)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,(h.power t).rows,one_mul] at hb
  have he := mul_le_mul_of_nonneg_right (ht i) (sub_nonneg.mpr (hn x))
  linarith

/-- Positivity of a column in one power gives a positive lower bound uniform in its rows. -/
theorem column (hp : ∀ i, 0 < (K^t) i y) : ∃ d, 0 < d ∧ ∀ i, d ≤ (K^t) i y := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i => (K^t) i y)
    ⟨y,Finset.mem_univ _⟩
  exact ⟨_,hp i,fun j => hi j (Finset.mem_univ _)⟩

end Chain

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
