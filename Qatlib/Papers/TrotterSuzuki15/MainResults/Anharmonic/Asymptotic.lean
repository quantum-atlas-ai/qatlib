/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.FixedOrder
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact asymptotic of the rounded physical charge
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open UniformSpace (Completion)
open Coupled.Schrodinger
variable {q k m r : ℕ} {s t ε δ : ℝ} {U : ℝ → Gate (Hilbert 1)} {z : Hilbert 1}


open SourceTermCount
variable {C b : ℝ}

/-- Level exponent in the count at order index k+1. -/
def exponent (q k : ℕ) : ℝ :=
  (q:ℝ)/(4*((k+1:ℕ):ℝ)) + (q:ℝ)/4 - 1/2

/-- The leading coefficient for the actual schedule at fixed
q, k, time and precision. -/
def leading (k : ℕ) (C t ε : ℝ) :=
  coefficient k C * 5^(3*(k+1)) * t^(1+1/(2*((k+1:ℕ):ℝ))) / ε^(1/(2*((k+1:ℕ):ℝ)))

/-- Factoring out the precise level power leaves a positive
coefficient and at most one additional block. -/
theorem factored_count (k : ℕ) (hq : 2 ≤ q) (hC : 0 < C)
    (hm : 1 ≤ m) (ht : 0 ≤ t) (he : 0 < ε) :
    let N := ((scheme q k m C t ε).length:ℝ)
    let R := leading k C t ε * (m:ℝ)^exponent q k
    R ≤ N ∧ N ≤ R + 4*5^k := by
  have hh : leading k C t ε * (m:ℝ)^exponent q k =
      coefficient k C * eq17Bound (k+1) q m t ε := by
    unfold leading exponent eq17Bound
    ring
  dsimp only
  rw [hh]
  exact rounded_count k hq hC hm ht he

/-- A negative power of the integral cutoff tends to zero. -/
theorem decay (hb : 0 < b) :
    Tendsto (fun m : ℕ => (m:ℝ)^(-b)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hb).comp tendsto_natCast_atTop_atTop

/-- In the anharmonic range the exponent is positive at
every order, and the rounding contribution is lower order. -/
theorem exponent_pos (k : ℕ) (hq : 2 ≤ q) : 0 < exponent q k := by
  have h : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q:ℝ)/(4*((k+1:ℕ):ℝ)) := by positivity
  unfold exponent
  linarith

/-- The exact asymptotic of the pulse count including rounding,
at fixed physical parameters. This concerns the specific charged
list. Other simulations may have different lengths. -/
theorem leading_limit (k : ℕ) (hq : 2 ≤ q) (hC : 0 < C)
    (ht : 0 ≤ t) (he : 0 < ε) :
    Tendsto (fun m : ℕ => ((scheme q k m C t ε).length:ℝ)/(m:ℝ)^exponent q k)
      atTop (𝓝 (leading k C t ε)) := by
  let B := 4*(5:ℝ)^k
  let P := leading k C t ε
  have hu : Tendsto (fun m : ℕ => P+B*(m:ℝ)^(-exponent q k)) atTop (𝓝 P) := by
    simpa using (tendsto_const_nhds (x := P)).add ((decay (exponent_pos k hq)).const_mul B)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hn : 0 < (m:ℝ) := by exact_mod_cast hm
    exact (le_div_iff₀ (by positivity)).mpr (factored_count k hq hC hm ht he).1
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hn : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [Real.rpow_neg hn.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),add_mul,
    div_mul_cancel₀ _ (by positivity)]
  exact (factored_count k hq hC hm ht he).2

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
