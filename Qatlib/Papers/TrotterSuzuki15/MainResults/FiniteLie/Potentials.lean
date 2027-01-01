/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Regimes
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Directions
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Input
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial potentials on the common translation domain
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace PolynomialGauge
open DomainFlow.Gauge Polynomial
open scoped ContDiff
open UniformSpace (Completion)

/-- Ordinary polynomials are smooth real functions. -/
theorem smooth_eval (P : ℝ[X]) : ContDiff ℝ ∞ (fun x => P.eval x) := by
  simpa only [coe_aeval_eq_eval] using (P.contDiff_aeval (𝕜 := ℝ) ∞)

/-- Real smooth potentials need not have compact support.
For each domain packet a single cutoff suffices at all times. -/
theorem unbounded_origin (V : ℝ → ℝ) (h : ContDiff ℝ ∞ V) (v : Packet) :
    HasDerivAt (fun t => evolve V h t v) (potential V h v) 0 := by
  obtain ⟨b,hb⟩ := common_cutoff v
  let U := fun x => b x * V x
  have hu : ContDiff ℝ ∞ U := b.contDiff.mul h
  have hc : HasCompactSupport U := b.hasCompactSupport.mul_right
  have he (x : ℝ) : U x = V x ∨ v x = 0 := by
    rcases hb 0 (by simp) x with hp|hp
    · left
      have hm : b x = 1 := by exact_mod_cast (show (b x:ℂ) = 1 from hp)
      rw [show U x = b x * V x from rfl,hm,one_mul]
    exact Or.inr hp.2.1
  have hp : potential V h v = potential U hu v := by
    apply Packet.ext
    intro x
    rcases he x with hx|hx <;> simp only [potential_eval,hx,mul_zero]
  have hf : (fun t => evolve V h t v) = (fun t => evolve U hu t v) := by
    funext t
    apply Packet.ext
    intro x
    rcases he x with hx|hx <;> simp only [evolve_eval,hx,mul_zero]
  rw [hp,hf]
  exact evolve_origin U hu hc v

/-- The physical group of the polynomial potential iP on all
smooth compactly supported packets, with its actual L² derivative. -/
def multiplier (P : ℝ[X]) : Flow Packet where
  gen := potential (fun x => P.eval x) (smooth_eval P)
  act := evolve (fun x => P.eval x) (smooth_eval P)
  zero := by intro f;ext x;simp
  add := by
    intro s t f
    ext x
    simp only [evolve_eval,add_mul,Complex.ofReal_add,Complex.exp_add,mul_assoc]
  origin := unbounded_origin _ _

/-- Pointwise action of the polynomial generator. -/
theorem symbol_apply (P : ℝ[X]) (v : Packet) (x : ℝ) :
    (multiplier P).gen v x = ((P.eval x : ℝ):ℂ)*Complex.I*v x := rfl

/-- The spatial derivative of an evaluated polynomial agrees with
its formal derivative on the entire line. -/
theorem derivative_eval (P : ℝ[X]) :
    deriv (fun x => P.eval x) = (fun x => P.derivative.eval x) :=
  funext fun x => (P.hasDerivAt x).deriv

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
