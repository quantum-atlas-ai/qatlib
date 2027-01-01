/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Input
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Only finitely many energy moments enter at fixed order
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


/-- Schwartz inputs subject to a finite list of energy bounds.
The index l will be chosen once for the fixed degree and order. -/
def testClass (d l : ℕ) :=
  partialClass (position (M := 1)) momentum 0 d l

/-- The desired local estimate for all states passing the
finite list of energy tests. -/
def Local (d k l : ℕ) (C : ℝ) :=
  ∀ s : ℝ, 1 ≤ s → ∀ t : ℝ, Short (2*d) s t →
    ∀ v ∈ testClass d l s, ∀ U, Solves (generators (2*d)).sum U →
      ‖U t (inclusion 1 v) - product (word (2*d) k 1 t) (inclusion 1 v)‖ ≤
        C*t^(2*(k+1)+1)*s^(2*(2*d)+2*(k+1)*(2*d-2))

/-- A finite number of energy moments suffices for the fixed
pulse list. A sequence defeating all finite tests would itself
have every energy moment controlled, contradicting the local
defect theorem on that single class. -/
theorem finite_moments (hd : 0 < d) (k : ℕ) :
    ∃ (l : ℕ) (C : ℝ), 0 < C ∧ Local d k l C := by
  by_contra! hf
  have hh (l : ℕ) := hf l ((l:ℝ)+1) (by positivity)
  unfold Local at hh
  push Not at hh
  choose a ha t ht w hw V hV he using hh
  have hc := canonical 1
  have hr : Relation (position (0:Fin 1)) (momentum 0) := by
    unfold Relation
    rw [hc.xp,ite_eq_left rfl]
  have hu := sequence_class hc 0 hd a w hw
  have hv := hu.control hd hr (hc.position _) (hc.momentum _)
  obtain ⟨C,hC,hb⟩ := hv.segment hr (by omega)
    (pulses (2*d)) (pulse_directions (2*d)) k
  obtain ⟨j,hj⟩ := exists_nat_gt C
  have hg := hV j
  rw [← pulse_generators] at hg
  have h₁ := hb (a j) (ha j) (t j) (ht j) (w j) ⟨j,rfl,rfl⟩ _ hg.back
  have h₂ := he j
  rw [word_norm] at h₂
  apply h₂.not_ge
  refine h₁.trans ?_
  have ht₀ := (ht j).1
  have ha₀ := zero_le_one.trans (ha j)
  gcongr
  linarith

/-- Passing to the L² closure of the finite energy tests
does not change the single-segment bound. -/
theorem Local.closed (h : Local d k l C) (hs : 1 ≤ s) (ht : Short (2*d) s t)
    (hu : Solves (generators (2*d)).sum U)
    (hz : z ∈ closure (inclusion 1 '' testClass d l s)) :
    ‖U t z - product (word (2*d) k 1 t) z‖ ≤
      C*t^(2*(k+1)+1)*s^(2*(2*d)+2*(k+1)*(2*d-2)) := by
  let B := C*t^(2*(k+1)+1)*s^(2*(2*d)+2*(k+1)*(2*d-2))
  let S := {v : Hilbert 1 | ‖U t v - product (word (2*d) k 1 t) v‖ ≤ B}
  have hc : IsClosed S := isClosed_le
    ((U t).continuous.sub (product (word (2*d) k 1 t)).continuous).norm continuous_const
  apply closure_minimal _ hc hz
  rintro _ ⟨v,hv,rfl⟩
  exact h s hs t ht v hv U hu

end EvenPower

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
