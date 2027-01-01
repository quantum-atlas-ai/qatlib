/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.MeasuredCost
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Global
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Shears
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Pairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Three physical shears on the full open rotation arc
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}
open EvenCore.Population
open scoped Real
open Coupled

/-- The scalar denominators of a unit-frequency rotation stay
nonzero throughout the open arc from −π to π. -/
theorem denominator (ht : |t| < π) : 1 + cosine 1 t ≠ 0 := by
  have hc : 0 < Real.cos (t/2) := Real.cos_pos_of_mem_Ioo (by
    obtain ⟨hl,hr⟩ := abs_lt.mp ht
    constructor <;> linarith)
  have he : cosine 1 t = 2 * Real.cos (t/2)^2 - 1 := by
    simpa only [cosine,zero_lt_one,ite_true,Real.sqrt_one,one_mul,show 2*(t/2)=t by ring]
      using Real.cos_two_mul (t/2)
  rw [he]
  nlinarith [sq_pos_of_pos hc]

/-- A three-pulse rotation satisfies the exact strong equation
on the open arc, including the scalar phase. -/
theorem arc {g h : Flow (Wave 1)} (H : Oscillator g.gen h.gen)
    (ht : |t| < π) : Along (sector g h 1) t (h.gen + (1:ℝ) • g.gen) := by
  have hn := denominator ht
  have hu : HasDerivAt (outer 1) (Coupled.slope 1 t) t := by
    obtain ⟨hv,hd⟩ := clock_derivative 1 t
    have h' := (hv.const_mul 1).div (hd.const_add 1) hn
    unfold outer Coupled.slope
    convert h' using 1
    field_simp
    linear_combination -clock_identity 1 t
  have ha : Coupled.slope 1 t * sine 1 t = outer 1 t := by unfold outer Coupled.slope; ring
  have hb : 2*Coupled.slope 1 t = 1 + outer 1 t ^ 2 := by
    unfold outer Coupled.slope
    field_simp
    linear_combination -clock_identity 1 t
  have hc : cosine 1 t = 1 - outer 1 t * sine 1 t := by
    unfold outer
    field_simp
    linear_combination clock_identity 1 t
  have hv := (clock_derivative 1 t).1
  have hh := pulse_product g hu (pulse_product h hv (pulse_along g hu))
  rw [H.generator ha hb hc] at hh
  exact hh

/-- A single unit-frequency rotation on the entire open arc
is the restriction of the genuine group generated on Schwartz space. -/
theorem rotation {g h : Flow (Wave 1)} (H : Oscillator g.gen h.gen)
    (ht : |t| < π) : sector g h 1 t = joined (sector g h 1) t := by
  have hs := H.solution (by norm_num : (1:ℝ) ≤ 3)
  let f := globalFlow _ _ hs
  apply LinearIsometryEquiv.ext
  intro v
  let A := fun u => sector g h 1 (u*t) v
  let B := fun u => f.act (u*t) v
  have hm (u : ℝ) : HasDerivAt (fun x => x*t) t u := by
    simpa using (hasDerivAt_id' u).mul_const t
  have ha (u) (hu : u ∈ Icc (0:ℝ) 1) : HasDerivAt A (t • f.gen (A u)) u := by
    have hl : |u*t| < π := by
      rw [abs_mul,abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt ht
    exact (arc H hl v).scomp u (hm u)
  have hb (u) (_ : u ∈ Icc (0:ℝ) 1) : HasDerivAt B (t • f.gen (B u)) u := by
    have hx := f.velocity v (u*t)
    rw [← f.commutes] at hx
    exact hx.scomp u (hm u)
  have he := same_endpoint f.skew ha hb (by simp [A,B,hs.1,f.zero])
  simpa only [A,B,one_mul] using! he

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
