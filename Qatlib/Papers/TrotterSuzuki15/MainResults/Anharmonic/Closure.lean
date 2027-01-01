/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Closed energy classes on the exact target orbit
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


/-- Domain invariance as an explicit property of a given
physical evolution. -/
def Preserves (U : ℝ → Gate (Hilbert 1)) :=
  ∀ (v : Wave 1) (t : ℝ), ∃ w : Wave 1, U t (inclusion 1 v) = inclusion 1 w

/-- Either finite graph approximation or preservation of the
Schwartz domain is sufficient. The former only uses a fixed
number of powers, chosen independently of all physical inputs. -/
def RegularTarget (d l : ℕ) (U : ℝ → Gate (Hilbert 1)) :=
  GraphCore d l U ∨ Preserves U

/-- Energy bounds on a single true orbit of a low vector can
be transferred in the graph norm. The test class allows one
unit of slack, so each required power is simultaneously bounded
on the approximating domain vector. -/
theorem GraphCore.closure (h : GraphCore d l U)
    (hu : Solves (generators (2*d)).sum U) (t : ℝ)
    {v : Wave 1} (hv : v ∈ levels position momentum s) :
    U t (inclusion 1 v) ∈ _root_.closure (inclusion 1 '' testClass d l s) := by
  refine Metric.mem_closure_iff.mpr fun η hη => ?_
  let z := fun j => U t (inclusion 1 ((energyOp d^j) v))
  obtain ⟨w,hw⟩ := h z (fun j _ => energy_chain hu v t j) (min η 1) (by positivity)
  refine ⟨inclusion 1 w,⟨w,⟨v,hv,fun j hj => ?_⟩,rfl⟩,?_⟩
  · have hh : ‖inclusion 1 ((energyOp d^j) w)‖ ≤ ‖z j‖ + 1 := by
      have hn := norm_sub_norm_le (inclusion 1 ((energyOp d^j) w)) (z j)
      rw [← dist_eq_norm] at hn
      exact sub_le_iff_le_add'.mp (hn.trans (hw j hj).le |>.trans (min_le_right _ _))
    rw [show z j = U t _ from rfl,LinearIsometryEquiv.norm_map] at hh
    exact hh
  have hh := (hw 0 (Nat.zero_le _)).trans_le (min_le_left _ _)
  rw [dist_comm]
  simpa [z] using hh

/-- A Schwartz image on its own supplies the same energy
control, by exact commutation at that time. -/
theorem low_image (hu : Solves (generators (2*d)).sum U)
    {v w : Wave 1} (hv : v ∈ levels position momentum s)
    (hw : U t (inclusion 1 v) = inclusion 1 w) (l : ℕ) :
    U t (inclusion 1 v) ∈ closure (inclusion 1 '' testClass d l s) := by
  rw [hw]
  refine subset_closure ⟨w,⟨v,hv,fun j _ => ?_⟩,rfl⟩
  change ‖(energyOp d^j) w‖ ≤ ‖(energyOp d^j) v‖+1
  rw [norm_wave,← power_image hu hw j,LinearIsometryEquiv.norm_map,← norm_wave]
  exact le_add_of_nonneg_right zero_le_one

/-- Every exact image of a low vector meets the closed
energy condition for a regular target. -/
theorem RegularTarget.admits (h : RegularTarget d l U)
    (hu : Solves (generators (2*d)).sum U) (t : ℝ)
    {v : Wave 1} (hv : v ∈ levels position momentum s) :
    U t (inclusion 1 v) ∈ closure (inclusion 1 '' testClass d l s) := by
  rcases h with h|h
  · exact h.closure hu t hv
  obtain ⟨w,hw⟩ := h v t
  exact low_image hu hv hw l

end EvenPower

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
