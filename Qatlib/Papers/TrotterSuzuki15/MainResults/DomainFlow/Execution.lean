/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Uniqueness
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Criterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An actual list of uniquely generated physical gates on the completion
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

open UniformSpace (Completion)

/-- One list of complete-space unitary gates. No basis truncation,
projection or choice of input state occurs in its construction. -/
def execution (hs : List (Flow D)) (k r : ℕ) (t : ℝ) : List (Gate (Completion D)) :=
  (repeatBlock (block hs k) r).map fun g => extend (g.act (t/r))

/-- Multiplication of gate lists, with the rightmost gate first. -/
def product : List (Gate D) → Gate D
  | [] => LinearIsometryEquiv.refl ℂ D
  | g::gs => (product gs).trans g

/-- Evaluation on the dense domain is exact for each finite list. -/
theorem product_coe (gs : List (Flow D)) (s : ℝ) (v : D) :
    product (gs.map fun g => extend (g.act s)) (v : Completion D) =
      (run gs s v : Completion D) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons,product,LinearIsometryEquiv.trans_apply,ih,extend_coe,run]

/-- The number of physical gates is exactly r times the stated
block length, with no additional charges for extending the domain. -/
theorem execution_length (hs : List (Flow D)) (k r : ℕ) (t : ℝ) :
    (execution hs k r t).length = r*(2*hs.length*5^k) := by
  rw [execution,List.length_map,repeat_length,block_length]

/-- Every gate is a real-time exponential of one of the original
generators. The strongly continuous unitary group realizing that
generator on the full space is unique. -/
theorem execution_times (hs : List (Flow D)) (k r : ℕ) (t : ℝ) :
    ∀ G ∈ execution hs k r t, ∃ f ∈ hs, ∃ a : ℝ, |a| < 1 ∧
      ∃! U : ℝ → Gate (Completion D), Generated f.gen U ∧
        (∀ z, Continuous (fun s => U s z)) ∧ G = U (a*(t/r)) := by
  intro G hG
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hG
  obtain ⟨f,hf,a,ha,he⟩ := pulse_times hs k r g hg
  exact ⟨f,hf,a,ha,fun s => extend (f.act s),
    ⟨f.generated,f.generated.continuous,by rw [he]⟩,fun _ h => h.1.unique⟩

/-- The physical state error bound transfers to the full
completion for any ambient target with the given generator. -/
theorem Simulates.physical {hs : List (Flow D)} {X : Flow D} {v : D}
    {k r : ℕ} {t ε : ℝ} (h : Simulates hs X v k r t ε)
    {U : ℝ → Gate (Completion D)} (hu : Generated X.gen U) :
    ‖U t (v : Completion D) - product (execution hs k r t) (v : Completion D)‖ ≤ ε := by
  rw [hu.agrees,execution,product_coe,← Completion.coe_sub,Completion.norm_coe]
  exact h.2.2

/-- Arbitrary full-space inputs within distance δ of a certified
input cost at most 2δ additional state error. This estimate uses
only the unitaries and leaves the physical list unchanged. -/
theorem perturbation (A B : Gate D) {v w : D} {ε δ : ℝ}
    (h : ‖A v - B v‖ ≤ ε) (hd : dist w v ≤ δ) :
    ‖A w - B w‖ ≤ ε + 2*δ := by
  rw [← dist_eq_norm] at h ⊢
  have h₁ := dist_triangle (A w) (A v) (B w)
  have h₂ := dist_triangle (A v) (B v) (B w)
  rw [LinearIsometryEquiv.dist_map] at h₁ h₂
  linarith only [h₁,h₂,h,hd,dist_comm w v]

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
