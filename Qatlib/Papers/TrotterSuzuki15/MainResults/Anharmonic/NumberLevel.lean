/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.UniformTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A direct even-power bound on oscillator number inputs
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


/-- A normalized Schwartz eigenvector of the one-mode oscillator
at occupation j belongs to every harmonic input cutoff m≥j.
No assumption on its anharmonic trajectory enters. -/
theorem one_level {v : Wave 1} {j : ℕ} (hv : ‖v‖ = 1)
    (he : twiceEnergy position momentum 0 v = ((2*(j:ℝ)+1:ℝ):ℂ) • v)
    (hj : j ≤ m) {δ : ℝ} (hd : 0 ≤ δ) : NearLow m δ (inclusion 1 v) := by
  refine ⟨v,?_,hv.le,by simpa using hd⟩
  refine ⟨1,fun _ => v,fun _ => 1,fun _ _ => j,⟨fun _ => hv,?_⟩,fun _ _ => hj,?_,by simp⟩
  · exact fun i k h => (h (Subsingleton.elim i k)).elim
  intro _ i
  rw [Subsingleton.elim i 0]
  exact he

/-- On a number input the regular even-power theorem may use
m=j+1 in the cost, including the vacuum j=0. This m bounds
the initial level. It is not asserted to bound the support
of the physical trajectory. -/
theorem Local.number_input (h : Local d k l C) (hC : 0 < C) {j : ℕ}
    (ht : 0 ≤ t) (he : 0 < ε) (hu : Solves (generators (2*d)).sum U)
    (hg : RegularTarget d l U)
    {v : Wave 1} (hv : ‖v‖ = 1)
    (heig : twiceEnergy position momentum 0 v = ((2*(j:ℝ)+1:ℝ):ℂ) • v) :
    ‖U t (inclusion 1 v) -
      product (scheme (2*d) k (j+1) C t ε) (inclusion 1 v)‖ ≤ ε :=
  h.accurate hC (by omega) ht he hu hg (by rw [← norm_wave,hv])
    (one_level hv heig (by omega) (by positivity))

/-- Fixed-order physical simulation at all one-mode number
levels. The same constants work for every chosen realization
meeting the specified finite core or domain condition. -/
theorem all_levels (hd : 0 < d) (k : ℕ) :
    ∃ (l : ℕ) (C : ℝ), 0 < C ∧
      ∀ (j : ℕ) (t ε : ℝ), 0 ≤ t → 0 < ε →
        let w := scheme (2*d) k (j+1) C t ε
        (∀ G ∈ w, Allowed (generators (2*d)) G) ∧
        (w.length:ℝ) ≤ coefficient k C *
          SourceTermCount.eq17Bound (k+1) (2*d) ((j+1:ℕ):ℝ) t ε + 4*5^k ∧
        ∀ U, Solves (generators (2*d)).sum U → RegularTarget d l U →
          ∀ v : Wave 1, ‖v‖ = 1 →
          twiceEnergy position momentum 0 v = ((2*(j:ℝ)+1:ℝ):ℂ) • v →
          ‖U t (inclusion 1 v) - product w (inclusion 1 v)‖ ≤ ε := by
  obtain ⟨l,C,hC,h⟩ := finite_moments hd k
  refine ⟨l,C,hC,fun j t ε ht he => ?_⟩
  exact ⟨word_allowed _ _ _ _,(rounded_count k (by omega) hC (by omega) ht he).2,
    fun _ hu hg _ hv hh => h.number_input hC ht he hu hg hv hh⟩

end EvenPower

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
