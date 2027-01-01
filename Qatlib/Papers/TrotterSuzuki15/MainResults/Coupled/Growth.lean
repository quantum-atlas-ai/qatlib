/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Literal
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Counts
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Source bounds and the occupation-independent list on standard L²
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Schrodinger
open UniformSpace (Completion)
open MeasureTheory
variable {M : ℕ}

/-- For positive time the prefactor recovering the displayed
shapes can depend on that fixed time. It is independent of M,
the cutoff, the precision and the Suzuki order parameter. -/
theorem time_bound (hm : 0 < M) {t : ℝ} (ht : 0 < t) :
    54*(M:ℝ)^2*(1+|t|) ≤ 54*(1+1/t)*((M:ℝ)^4*t) := by
  have hM : (1:ℝ) ≤ M := by exact_mod_cast hm
  rw [abs_of_pos ht]
  calc
    _ ≤ 54*(M:ℝ)^4*(1+t) := by
      gcongr
      norm_num
    _ = _ := by field_simp;ring

/-- One physical word works for all the cutoff and precision
parameters simultaneously. At fixed positive time the same
constant compares its cost to both source shapes throughout the
regime ε ≤ m M⁴t. The displayed optimizer is used only as a bound
on the count of the exact witness. -/
theorem fixed_time (hm : 0 < M) {κ t : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1) (ht : 0 < t) :
    ∃ w : List (Gate (Hilbert M)), Correct κ t w ∧
      (w.length:ℝ) ≤ 54*(M:ℝ)^2*(1+t) ∧
      ∀ m ε : ℝ, 0 ≤ m → 0 < ε → ε ≤ m*((M:ℝ)^4*t) →
        (w.length:ℝ) ≤ 54*(1+1/t) * displayed M m t ε ∧
        ∀ k : ℕ, 0 < k → (w.length:ℝ) ≤ 54*(1+1/t) * Fock.shape k m ((M:ℝ)^4*t) ε := by
  obtain ⟨w,hw,_,hl⟩ := physical_product hm hk hk' t
  have hb := hl.trans (time_bound hm ht)
  rw [abs_of_pos ht] at hl
  refine ⟨w,hw,hl,fun m ε hn he hr => ?_⟩
  have hr' : 1 ≤ m*((M:ℝ)^4*t)/ε := (le_div_iff₀ he).mpr (by rwa [one_mul])
  obtain ⟨ha,hk⟩ := source_shapes hm hn ht he hr'
  exact ⟨hb.trans (mul_le_mul_of_nonneg_left ha (by positivity)),
    fun k hK => hb.trans (mul_le_mul_of_nonneg_left (hk k hK) (by positivity))⟩

/-- At all signed times, for the original physical model, a
single word already has zero error on all inputs and its length
is subpolynomial in the local occupation scale at every power. -/
theorem no_cutoff (hm : 0 < M) (t : ℝ) :
    ∃ w : List (Gate (Hilbert M)), Correct 1 t w ∧
      (w.length:ℝ) ≤ 54*(M:ℝ)^2*(1+|t|) ∧
      (∀ U, Solves (generator M 1) U → ∀ f, ‖U t f - product w f‖ = 0) ∧
      ∀ α : ℝ, 0 < α → Tendsto (fun m : ℕ => (w.length:ℝ)/(m:ℝ)^α) atTop (𝓝 0) := by
  obtain ⟨w,hw,hl⟩ := page_four hm t
  refine ⟨w,hw,hl,fun _ hu => hw.zero_error hu,fun α hα => ?_⟩
  exact tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)

/-- A universal comparison constant is valid once M²t≥1.
This estimate keeps the actual elementary word in the conclusion
along with the full-space physical evolution. -/
theorem uniform_bounds (hm : 0 < M) {m t ε : ℝ} (hn : 0 ≤ m)
    (ht : 0 < t) (he : 0 < ε) (hr : 1 ≤ m*((M:ℝ)^4*t)/ε) (ht' : 1 ≤ (M:ℝ)^2*t) :
    ∃ w : List (Gate (Hilbert M)), Correct 1 t w ∧
      (w.length:ℝ) ≤ 108*displayed M m t ε ∧
      ∀ k : ℕ, 0 < k → (w.length:ℝ) ≤ 108*Fock.shape k m ((M:ℝ)^4*t) ε := by
  obtain ⟨w,hw,ha,hk⟩ := (canonical M).absorbed hm (available M)
    zero_le_one le_rfl hn ht he hr ht'
  exact ⟨w.map realize,correct hw,by rwa [List.length_map],by rwa [List.length_map]⟩

end Schrodinger

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
