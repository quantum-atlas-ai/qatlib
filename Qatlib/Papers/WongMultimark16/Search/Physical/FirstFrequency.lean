/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.FirstModes
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exactly timed first-stage transfer and normalization factors

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- Half of the leading resonant splitting, for p active cliques. -/
def firstCoupling (m p k : ℕ) := firstCenter k * Real.sqrt p * (ρ m)^3

/-- First stopping time for p active cliques and k marks per clique. -/
def firstTime (m p k : ℕ) := Real.pi/2 * m * Real.sqrt m * ρ p / firstCenter k

/-- The initial mode normalized to leading order on the whole graph. -/
def initialMode (F : Finset (Vertex m)) (β : ℝ) :=
  (ρ m:ℂ)^2 • incoming F β

/-- The intermediate mode normalized to leading order on the active rows. -/
def rowMode (R : Finset (Label m)) (F : Finset (Vertex m)) (β : ℝ) :=
  ((ρ R.card:ℂ)*ρ m) • outgoing R F β

/-- The prescribed time is nonnegative. -/
theorem firstTime_nonneg (m p k : ℕ) : 0 ≤ firstTime m p k := by
  unfold firstTime firstCenter ρ
  positivity

/-- Cancellation of the two powers of the time scale. -/
theorem time_scale (hm : 0 < m) (p k : ℕ) :
    2*firstTime m p k * (ρ m)^3 = Real.pi*ρ p/firstCenter k := by
  rw [firstTime]
  calc
    _ = Real.pi * ρ p / firstCenter k * ((m:ℝ)*(ρ m)^2) * (Real.sqrt m * ρ m) := by ring
    _ = _ := by rw [rho_square hm,sqrt_rho hm,mul_one,mul_one]

/-- The exchange clock uses the actual number of active rows. -/
theorem first_clock (hm : 0 < m) (hp : 0 < p) (k : ℕ) :
    firstCoupling m p k * firstTime m p k = Real.pi/2 := by
  have hn : firstCenter k ≠ 0 := by unfold firstCenter; positivity
  calc
    _ = (2*firstTime m p k*(ρ m)^3) * firstCenter k * Real.sqrt p / 2 := by
      unfold firstCoupling
      ring
    _ = _ := by rw [time_scale hm,div_mul_cancel₀ _ hn,mul_assoc,mul_comm (ρ p),
      sqrt_rho hp,mul_one]

/-- Outgoing normalization factor in the first equation. -/
theorem first_scale (hp : 0 < p) (m k : ℕ) :
    (firstCoupling m p k:ℂ) * ((ρ p:ℂ)*ρ m) = (ρ m:ℂ)^4 * firstCenter k := by
  have he : firstCoupling m p k * (ρ p*ρ m) = (ρ m)^4 * firstCenter k := by
    unfold firstCoupling
    calc
      _ = (Real.sqrt p * ρ p) * ((ρ m)^4 * firstCenter k) := by ring
      _ = _ := by rw [sqrt_rho hp,one_mul]
  exact_mod_cast he

/-- Input normalization factor in the reverse equation. -/
theorem return_scale (p m k : ℕ) :
    (firstCoupling m p k:ℂ) * (ρ m:ℂ)^2 =
      ((ρ p:ℂ)*(ρ m:ℂ)^3) * ((ρ m:ℂ)^2 * (firstCenter k:ℂ)*p) := by
  have he : firstCoupling m p k * (ρ m)^2 =
      (ρ p*(ρ m)^3) * ((ρ m)^2 * firstCenter k*p) := by
    unfold firstCoupling
    rw [← size_rho p]
    ring
  exact_mod_cast he

end Qatlib.Papers.WongMultimark16.Search.Physical
