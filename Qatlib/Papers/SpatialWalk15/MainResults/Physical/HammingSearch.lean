/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.HammingCeiling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The same high-connectivity graphs succeed after common calibration

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Hamming

variable {q r k : ℕ} {a b c d ε γ t : ℝ}


/-- The graph orders grow without bound. -/
theorem orders : Tendsto (fun q : ℕ => q^3) atTop atTop :=
  tendsto_atTop_mono (fun q => Nat.le_self_pow (by decide : 3 ≠ 0) q) tendsto_id

/-- Single rate and single time with the same lower probability at
all potential marks. The time is bounded explicitly on both sides. -/
theorem tuned :
    ∀ᶠ q : ℕ in atTop, ∃ γ t : ℝ, 0 < γ ∧ Real.sqrt ((q:ℝ)^3) ≤ t ∧
      t ≤ 3*Real.pi*Real.sqrt ((q:ℝ)^3) ∧ ∀ i, 1/10 ≤ hit (graph q) i γ t := by
  have h₁ := rho_limit.comp orders
  have h₂ : Tendsto (fun q : ℕ => readCost (2/3)*ρ (q^3)) atTop (𝓝 0) := by
    simpa using h₁.const_mul (readCost (2/3))
  filter_upwards [eventually_ge_atTop 3,h₁.eventually_le_const (by norm_num : (0:ℝ)<1/2),
    h₂.eventually_le_const (by norm_num : (0:ℝ)<1/10)] with q hq hr hs
  have hd := valency_pos hq
  have hn : 0 < Fintype.card (Word q) := by rw [order]; exact pow_pos (by omega) _
  obtain ⟨γ,t,hγ,hl,hu,hh⟩ := symmetric_gap (transitive q) (gap hq)
    (by positivity) hn (by rw [order]; exact hr)
  rw [order] at hl hu
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hf : 0 < Real.sqrt ((q:ℝ)^3) := by positivity
  rw [ρ,Nat.cast_pow,← div_eq_inv_mul,le_div_iff₀ hf] at hl
  rw [ρ,Nat.cast_pow,← div_eq_inv_mul,div_le_iff₀ hf] at hu
  refine ⟨γ,t,hγ,?_,?_,?_⟩
  · exact (le_mul_of_one_le_left hf.le (by linarith [Real.pi_gt_three])).trans hl
  · exact hu.trans_eq (by ring)
  intro i
  have he := hh i
  rw [order,show floorProb (2/3) = 1/5 by norm_num [floorProb]] at he
  linarith

/-- A single connected family separates the calibration guaranteed
by Lemma 1 from the bare reciprocal of the top degree. The successful
procedure does not use the mark, whereas the unsuccessful one may
even be granted mark-specific waiting times. -/
theorem separation (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop,
      ConnectedBand (graph q) (valency q) (2/3) ∧
      Gap (scaledGraph (graph q) (valency q)) (initial (Word q)) (2/3) ∧
      (∃ γ t : ℝ, 0 < γ ∧ Real.sqrt ((q:ℝ)^3) ≤ t ∧
        t ≤ 3*Real.pi*Real.sqrt ((q:ℝ)^3) ∧ ∀ i, 1/10 ≤ hit (graph q) i γ t) ∧
      ∀ (ψ : EuclideanSpace ℂ (Word q)), ‖ψ‖ = 1 → ∀ τ : Word q → ℝ,
        (∑ i, fromInput (graph q) i (1/(valency q:ℝ)) (τ i) ψ)/((q:ℝ)^3) < ε := by
  filter_upwards [eventually_ge_atTop 6,tuned,ceiling_zero.eventually (gt_mem_nhds he)]
    with q hq ht hu
  have hh : 3 ≤ q := by omega
  exact ⟨connected hh,gap hh,ht,fun _ hx τ => (arbitrary_ceiling hq hx τ).trans_lt hu⟩

end Hamming

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
