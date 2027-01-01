/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Physical
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Growth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact simulation at fixed symplectic coefficients and decomposition
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open Schrodinger
open UniformSpace (Completion)
variable {M : ℕ}

/-- Each coefficient array specifies one active generator.
Multiplying these skew generators by i gives the corresponding
symmetrically ordered real Hamiltonians. -/
def term (v : Pair M → ℝ) := combination position momentum v

/-- A list of active terms with arbitrary real coefficient arrays.
One term may itself couple multiple modes. -/
def terms (vs : List (Pair M → ℝ)) := vs.map term

/-- The coefficient description automatically gives physical
quadratics in the finite Lie algebra. -/
theorem terms_mem (vs : List (Pair M → ℝ)) : ∀ X ∈ terms vs, X ∈ algebra M := by
  intro X hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
  exact (combination_iff position momentum _).mpr ⟨v,rfl⟩

/-- The general linear combinations on page 4 admit exact
products of the originally listed terms. At fixed decomposition
and signed time the same list works for every occupation cutoff,
precision and L² input. Its normalized length tends to zero for
every positive power of the cutoff. -/
theorem general_combinations (vs : List (Pair M → ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ∃ w : List (Gate (Hilbert M)),
      Solution (terms vs) t w ∧ (w.length:ℝ) ≤ C*(1+|t|) ∧
      (∀ U, Solves (terms vs).sum U → ∀ f, ‖U t f - product w f‖ = 0) ∧
      ∀ α : ℝ, 0 < α → Tendsto (fun m : ℕ => (w.length:ℝ)/(m:ℝ)^α) atTop (𝓝 0) := by
  obtain ⟨C,hC,hw⟩ := exact_product _ (terms_mem vs)
  refine ⟨C,hC,fun t => ?_⟩
  obtain ⟨w,hw,hl⟩ := hw t
  refine ⟨w,hw,hl,fun _ hu => hw.zero_error hu,fun α hα => ?_⟩
  exact tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)

/-- Both printed shapes bound the same exact word up to an
additive constant and a factor depending on the fixed list.
The comparison has no implied uniformity in the mode count,
the chosen directions or their coefficients. -/
theorem fixed_parameters (hm : 0 < M) (vs : List (Pair M → ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∃ w : List (Gate (Hilbert M)),
      Solution (terms vs) t w ∧
      ∀ m ε : ℝ, 0 ≤ m → 0 < ε → ε ≤ m*((M:ℝ)^4*t) →
        (w.length:ℝ) ≤ C*(1 + displayed M m t ε) ∧
        ∀ k : ℕ, 0 < k → (w.length:ℝ) ≤ C*(1 + Fock.shape k m ((M:ℝ)^4*t) ε) := by
  obtain ⟨C,hC,hw⟩ := exact_product _ (terms_mem vs)
  refine ⟨C,hC,fun t ht => ?_⟩
  obtain ⟨w,hw,hl⟩ := hw t
  rw [abs_of_pos ht] at hl
  have hM : (1:ℝ) ≤ M := by exact_mod_cast hm
  have htM : t ≤ (M:ℝ)^4*t := le_mul_of_one_le_left ht.le (one_le_pow₀ hM)
  refine ⟨w,hw,fun m ε hn he hr => ?_⟩
  obtain ⟨ha,hb⟩ := source_shapes (m := m) hm hn ht he ((le_div_iff₀ he).mpr (by rwa [one_mul]))
  refine ⟨hl.trans ?_,fun k hk => hl.trans ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith only [htM,ha]) hC.le
  exact mul_le_mul_of_nonneg_left (by linarith only [htM,hb k hk]) hC.le

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
