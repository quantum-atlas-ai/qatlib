/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.WalkScore
public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.WalkWord

@[expose] public section

/-!
# The independent-set limit, Equation (45)

The variational value is a supremum because the walk times range over
all reals. An explicit alternating program reaches any target accuracy,
with no compactness assumption on those times.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

open Matrix
open scoped Matrix.Norms.L2Operator

namespace LegalWalk

open Independent
open Qatlib.Papers.SwitchAdiab12.MainResults.Evolution (U)

variable {V : Type} [Fintype V] (G : SimpleGraph V)

open Qatlib.Papers.SwitchAdiab12.MainResults.Evolution (U)

/-- A finite alternating product for the two-stage legal walk. -/
def product (τ : ℝ) (p : ℕ) :=
  pulses (op (mixer G)) (op (driver G)) τ (p : ℝ)⁻¹ p *
    pulses (op (-driver G)) (op (mixer G)) τ (p : ℝ)⁻¹ p

/-- The compiled product uses 2p cost phases and 2p+1 walk times. -/
theorem product_word (τ : ℝ) (p : ℕ) : Realizes G (2*p) (product G τ p) := by
  rw [two_mul]
  exact second_program G τ _ (first_program G τ _ p) p

/-- At every fixed runtime the legal two-stage product converges to the
joined physical propagator in operator norm. -/
theorem product_limit (τ : ℝ) : Tendsto (product G τ) atTop (𝓝 (joined G τ)) := by
  have hm := self_op (mixer_hermitian G)
  exact (trotter_limit τ hm (self_op (driver_hermitian G))).mul
    (trotter_limit τ (initial_self G) hm)

/-- In physical time the actual piecewise Hamiltonian drives the mean
cardinality to the independence number as the half-duration grows. -/
theorem physical_limit :
    Tendsto (fun τ => Adiabatic.energy (op (driver G))
      (U (fun t => op (path G (2*τ) t)) 1 (2*τ) (vacuum G))) atTop (𝓝 (G.indepNum : ℝ)) := by
  rw [← walk_peak]
  refine (joined_limit G).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with τ hτ
  rw [joined_physical G hτ]

/-- A single choice of runtime gives near-optimal legal schedules at
every sufficiently fine mesh, with phases in the prescribed interval. -/
theorem attainable {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∃ b : Fin (2*p+1) → ℝ, ∃ γ : Fin (2*p) → ℝ,
      (∀ i, γ i ∈ Icc (0 : ℝ) (2*Real.pi)) ∧
        (G.indepNum : ℝ) - ε < mean G b γ := by
  have hl := joined_limit G
  rw [walk_peak] at hl
  obtain ⟨τ,_,h⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hl.eventually (lt_mem_nhds (sub_lt_self (G.indepNum : ℝ) hε)))).exists
  have ht := ((word_continuous (op (driver G)) (vacuum G)).tendsto _).comp
    (product_limit G τ)
  filter_upwards [ht.eventually (lt_mem_nhds h)] with p hp
  obtain ⟨b,γ,hγ,he⟩ := (product_word G τ p).constrained
  refine ⟨b,γ,hγ,?_⟩
  rw [← energy_state,← program_energy,he]
  exact hp

/-- Equation (45) for the supremum over the original legal circuits at
p = n+1. The limit is the graph independence number for every finite graph. -/
theorem equation45 : Tendsto (best G) atTop (𝓝 (G.indepNum : ℝ)) := by
  refine limit_of_approximation G (cost_upper G) ?_
  intro ε hε
  obtain ⟨p,b,γ,_,he⟩ := (attainable G hε).exists
  exact ⟨2*p,b,γ,he.le⟩

end LegalWalk

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
