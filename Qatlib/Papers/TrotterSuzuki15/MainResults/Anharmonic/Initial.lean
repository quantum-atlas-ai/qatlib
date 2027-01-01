/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Paying the norm of the discarded component only once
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


namespace EvenPower
variable {d l : ℕ} {C : ℝ}


/-- A supplied invariant domain group implies the Schwartz
image condition for every realization with this generator. -/
theorem preserves_of_group (hu : Solves (generators (2*d)).sum U)
    (g : Flow (Wave 1)) (hg : g.gen = (generators (2*d)).sum) : Preserves U := by
  rw [← hg] at hu
  exact fun v t => ⟨g.act t v,orbit_agrees hu v t⟩

/-- The same estimate on true propagated low inputs holds
at every segment start. There is no cutoff in the hypothesis
on the intermediate states. -/
theorem Local.propagated (h : Local d k l C)
    (hs : 1 ≤ s) (hr : 0 < r) (ht : Short (2*d) s (t/r))
    (hu : Solves (generators (2*d)).sum U)
    {v : Wave 1} (hv : v ∈ levels position momentum s)
    (hg : RegularTarget d l U) :
    ‖U t (inclusion 1 v) - product (word (2*d) k r t) (inclusion 1 v)‖ ≤
      localBudget (2*d) k r C s t := by
  rw [← budget_identity hr]
  exact accumulate (gs := pulses (2*d)) (k := k) hr hu (inclusion 1 v)
    (fun j _ => h.closed hs ht hu (hg.admits hu _ hv))

/-- For even q and a regular target, the full discarded-norm
penalty is paid exactly once at the input. The bound is
independent of the number of subdivisions. -/
theorem Local.initial (h : Local d k l C)
    (hs : 1 ≤ s) (hm : (m:ℝ) ≤ s^4) (hr : 0 < r) (ht : Short (2*d) s (t/r))
    (hu : Solves (generators (2*d)).sum U) (hg : RegularTarget d l U)
    (hz : NearLow m δ z) :
    ‖U t z - product (word (2*d) k r t) z‖ ≤ localBudget (2*d) k r C s t + 2*δ := by
  obtain ⟨v,hv,hn,hz⟩ := hz
  exact perturbation _ _ (h.propagated hs hr ht hu (v := v) ⟨m,hm,hv,hn⟩ hg) hz

/-- At the selected subdivision count, an input error ε/4
suffices without reducing the allowance as r increases. -/
theorem Local.accurate (h : Local d k l C) (hC : 0 < C) (hm : 1 ≤ m)
    (ht : 0 ≤ t) (he : 0 < ε) (hu : Solves (generators (2*d)).sum U)
    (hg : RegularTarget d l U) (hz : ‖z‖ ≤ 1) (hb : NearLow m (ε/4) z) :
    ‖U t z - product (scheme (2*d) k m C t ε) z‖ ≤ ε := by
  have hm₀ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hs := width_ge hm₀
  have ha := (width_four (zero_le_one.trans hm₀)).ge
  have hr := subdivisions_pos (2*d) k C (width m) t ε
  have hd := demand_le (2*d) k C (width m) t ε
  rcases le_total ε 2 with h'|h'
  · exact (h.initial hs ha hr (step_short hC hs ht he h' hr hd) hu hg hb).trans
      (by linarith [product_charge hC hs ht he hr hd])
  exact large_precision hz h' _ _

end EvenPower

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
