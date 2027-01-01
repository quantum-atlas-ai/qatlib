/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Regimes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The norm-power comparison on the fixed-order schedule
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
variable {C : ℝ}

/-- Exact improvement in the cutoff exponent relative to the
norm substitution discussed immediately after (17). -/
theorem exponent_saving (q k : ℕ) :
    (q:ℝ)/2 * (1 + 1/(2*((k+1:ℕ):ℝ))) - exponent q k = (q:ℝ)/4 + 1/2 := by
  unfold exponent
  push_cast
  field_simp
  ring

/-- At each fixed order the physical list length divided by
the norm-substitution level power tends to zero. This comparison
concerns two powers and gives no classical runtime lower bound. -/
theorem better_power (k : ℕ) (hq : 2 ≤ q) (hC : 0 < C) (ht : 0 ≤ t) (he : 0 < ε) :
    Tendsto (fun m : ℕ => ((scheme q k m C t ε).length:ℝ) /
      (m:ℝ)^((q:ℝ)/2 * (1 + 1/(2*((k+1:ℕ):ℝ))))) atTop (𝓝 0) := by
  refine below hq hC ht he ?_
  rw [← sub_pos,exponent_saving]
  positivity

/-- Common constants for all the stated degrees at each
fixed order. The same physical list has the charge, convergence
rate and error bound. No uniform claim as k varies is needed. -/
theorem source_range (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ 0 < coefficient k C ∧
      ∀ q : ℕ, 3 ≤ q → q ≤ 6 → ∀ t ε : ℝ, 0 < t → 0 < ε →
        Tendsto (fun m : ℕ => ((scheme q k m C t ε).length:ℝ)/(m:ℝ)^exponent q k)
          atTop (𝓝 (leading k C t ε)) ∧
        ∀ m : ℕ, 1 ≤ m →
          let r := subdivisions q k C (width m) t ε
          let w := scheme q k m C t ε
          0 < r ∧ w.length = r*(4*5^k) ∧ (∀ G ∈ w, Allowed (generators q) G) ∧
          (w.length:ℝ) ≤ coefficient k C * eq17Bound (k+1) q m t ε + 4*5^k ∧
          ∀ U, Solves (generators q).sum U → ∀ z, ‖z‖ ≤ 1 →
            LowOrbit U z m t (ε/(4*r)) → ‖U t z - product w z‖ ≤ ε := by
  obtain ⟨C,hC,hv⟩ := through_sextic k
  refine ⟨C,hC,coefficient_pos k hC,fun q hq hq' t ε ht he => ?_⟩
  have hq₀ : 2 ≤ q := by omega
  refine ⟨leading_limit k hq₀ hC ht.le he,fun m hm => ?_⟩
  exact ⟨subdivisions_pos _ _ _ _ _ _,word_length _ _ _ _,word_allowed _ _ _ _,
    (rounded_count k hq₀ hC hm ht.le he).2,fun _ hu _ hz hb =>
    (hv q hq₀ hq').uniform_accuracy hC hm ht.le he hu hz hb⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
