/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.PhysicalMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Equivalence of measured and existential low-support conditions
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}


namespace Population
variable {u v w z : Hilbert 1}
variable {f g : Wave 1}
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "D₁" => Coupled.Schrodinger.derivative (M := 1) 0
variable {p x' : Hilbert 1}
local notation "P₁" => Coupled.Schrodinger.momentum (M := 1) 0


/-- A low-support witness has vanishing amplitudes at every
higher energy. Its finite expansion may use arbitrary phases. -/
theorem low_orthogonal (h : Low Coupled.Schrodinger.position momentum n f) (hm : n < m) :
    inner ℂ (inclusion 1 (mode m)) (inclusion 1 f) = 0 := by
  obtain ⟨r,e,a,ν,he,hν,hl,rfl⟩ := h
  rw [map_sum,inner_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hn : Number (ν j 0) (e j) := ⟨he.1 j,by rw [harmonic_eq];exact hl j 0⟩
  rw [map_smul,inner_smul_right]
  have hx : inner ℂ (inclusion 1 (mode m)) (inclusion 1 (e j)) = 0 :=
    (number_mode m).orthogonal hn (ne_of_gt (lt_of_le_of_lt (hν j 0) hm))
  rw [hx,mul_zero]

/-- No low approximation can have smaller squared state error
than the total probability of the omitted outcomes. -/
theorem tail_le_error (h : Low Coupled.Schrodinger.position momentum n f) (z : Hilbert 1) :
    tail mode (n+1) z ≤ ‖z - inclusion 1 f‖^2 := by
  have hh := (physical_modes.shifted (n+1)).tsum_inner_products_le (z - inclusion 1 f)
  refine le_trans (le_of_eq ?_) hh
  unfold tail
  apply tsum_congr
  intro j
  rw [inner_sub_right,low_orthogonal h (by omega),sub_zero]

/-- Equivalence between the original near-low predicate and
the directly measured probability, including exact support. -/
theorem near_iff (hz : ‖z‖ ≤ 1) (hε : 0 ≤ ε) :
    NearLow n ε z ↔ tail mode (n+1) z ≤ ε^2 := by
  refine ⟨?_,near_of_tail hz hε⟩
  rintro ⟨f,hf,_,hd⟩
  rw [dist_eq_norm] at hd
  exact (tail_le_error hf z).trans (pow_le_pow_left₀ (norm_nonneg _) hd 2)

/-- The uniform trajectory cutoff is equivalent to a bound
on the actual occupation measurement at each exact time. -/
theorem orbit_iff (hz : ‖z‖ ≤ 1) (hε : 0 ≤ ε) :
    LowOrbit U z n t ε ↔ ∀ s ∈ Icc 0 t, tail mode (n+1) (U s z) ≤ ε^2 := by
  exact forall_congr' fun s => forall_congr' fun _ =>
    near_iff (by rw [LinearIsometryEquiv.norm_map];exact hz) hε

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
