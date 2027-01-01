/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.BinomialEdges
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The binomial tangent and the exact stationary cancellation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}
variable {p d z α β r : ℝ}

open QuantumSpike (average generator root root_pos root_sq mass_pos occupied vacant
  occupied_average vacant_average dress)
variable {f : ℕ → ℝ}

/-- The coefficients multiplying the unscaled spin and diagonal expectations
have the exact coherent correction factor. -/
theorem field_identity (hn : 0 < n) (s : ℝ) :
    n*scale n*field n s = 4*(1-s)*factor n := by
  unfold scale field factor
  rw [Nat.cast_choose_two ℝ,Nat.cast_sub hn,Nat.cast_one]
  field_simp
  ring

/-- Coefficient of the binomial generator after multiplying by n. -/
def gamma (n : ℕ) (s p : ℝ) := 2*(1-s)*factor n/spread p

/-- Diagonal tangent before the addition of the problem Hamiltonian. -/
def tangent (n : ℕ) (p : ℝ) (i : ℕ) := ((n:ℝ)-i)*p+i*(1-p)

/-- Exact cancellation of the linear term at a scalar stationary point.
This uses the physical finite cost, retaining its lower-order corrections. -/
theorem cancellation (hp : p ∈ Set.Ioo (0:ℝ) 1) (hb : Best 3 s p)
    (hn : 0 < n) (i : ℕ) :
    n*factor n*(2*(1-s)-V 3 s p) + n*s*cost 3 n i - gamma n s p*tangent n p i =
      s*residual n p i := by
  have he : 2*(1-s)*(2*p-1)+s*grad 3 p*spread p = 0 := by
    have hg : V₁ 3 s p = 0 := stationary hp hb
    have ht := clear_derivative s hp
    rw [hg] at ht
    unfold grad
    norm_num only [Nat.cast_ofNat]
    linarith only [ht]
  have hv : V 3 s p = (1-s)*(2-4*spread p)+s*gSym 3 p := rfl
  have hr := (spread_pos hp).ne'
  have h₁ := congrArg (fun z => factor n*((i:ℝ)-n*p)*z) he
  have h₂ := congrArg (fun z => 4*(1-s)*factor n*n*z) (spread_sq hp)
  rw [hv,gamma,tangent,residual,position]
  field_simp
  linarith only [h₁,h₂]

/-- The scaled problem contribution is a binomial average of the actual finite diagonal. -/
theorem dressed_problem (hp : p ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) (f : ℕ → ℝ) :
    scale n*mean (dress n p f) (symHP 3 n) = average n p (fun i => cost 3 n i*f i^2) := by
  rw [symHP,mean_diag,average,← Fin.sum_univ_eq_sum_range,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [dress,mul_pow,root_sq hp (Nat.le_of_lt_succ i.isLt),cost]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
