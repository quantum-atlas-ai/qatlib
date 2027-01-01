/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.CommonLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Stationarity, uniqueness, and the exact criterion for deciding the limiting law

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

/-- Detailed balance relative to a candidate limiting law. -/
def Reversible (K : Matrix V V ℝ) (π : V → ℝ) :=
  ∀ i j, π i * K i j = π j * K j i

/-- A stationary row remains fixed by every power of K. -/
theorem fixed_pow (h : π ᵥ* K = π) (n : ℕ) : π ᵥ* K^n = π := by
  induction n with
  | zero => rw [pow_zero,vecMul_one]
  | succ n ih => rw [pow_succ,← vecMul_vecMul,ih,h]

omit [DecidableEq V] in
/-- Reversibility implies stationarity independently of convergence. -/
theorem Reversible.fixed (h : Reversible K π) (hs : Stochastic K) : π ᵥ* K = π := by
  funext i
  change ∑ j, π j*K j i = π i
  simp_rw [fun j => h j i]
  rw [← Finset.mul_sum,hs.rows,mul_one]

/-- Every normalized invariant row is the common limit, if such a limit exists. -/
theorem Common.identify {ρ : V → ℝ} (h : Common K ρ) (hp : π ᵥ* K = π)
    (hn : ∑ x, π x = 1) : π = ρ := by
  funext j
  have ht : Tendsto (fun n : ℕ => (π ᵥ* K^n) j) atTop (nhds (∑ i, π i*ρ j)) :=
    tendsto_finsetSum _ fun i _ => (h i j).const_mul (π i)
  rw [← Finset.sum_mul,hn,one_mul] at ht
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    (congrFun (fixed_pow hp n) j).symm)) ht

/-- A positive power and detailed balance yield a limit without postulating convergence. -/
theorem reaches (hs : Stochastic K) (hi : Irreducible K)
    (hd : ∀ i, 0 < K i i) (hr : Reversible K π) (hn : ∑ i, π i = 1) :
    Common K π := by
  have ha (i : V) : Nat.setGcd (lengths K i i) = 1 := Nat.dvd_one.mp
    (Nat.setGcd_dvd_of_mem (show (1:ℕ) ∈ lengths K i i from by
      change 0 < (K^1) i i
      rw [pow_one]
      exact hd i))
  obtain ⟨_,ht⟩ := hs.primitive hi ha
  have hc := (hs.mixing ht).1
  rw [hc.identify (hr.fixed hs) hn]
  exact hc

variable [Nonempty V]

/-- The common limit must be invariant. No positivity hypothesis is needed for this step. -/
theorem Common.stationary (hc : Common K π) : π ᵥ* K = π := by
  obtain ⟨i⟩ := ‹Nonempty V›
  funext j
  have ht : Tendsto (fun n : ℕ => (K^(n+1)) i j) atTop (nhds ((π ᵥ* K) j)) := by
    simp only [pow_succ,Matrix.mul_apply]
    exact tendsto_finsetSum _ fun a _ => (hc i a).mul_const (K a j)
  exact tendsto_nhds_unique ht ((hc i j).comp (tendsto_add_atTop_nat 1))

end Chain

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
