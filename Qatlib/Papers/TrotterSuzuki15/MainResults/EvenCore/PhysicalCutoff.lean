/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.RetainedLow
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The number-state cutoff and the actual exponentials of equation (17)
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


/-- A threshold coefficient at least one guarantees that the
initial level is retained and that the cost parameter is positive. -/
theorem input_le (hd : 0 < d) (hC : 1 ≤ C) (hn : C*((m:ℝ)+1)^d ≤ (n : ℝ)) :
    m+1 ≤ n := by
  have hl : ((m+1:ℕ):ℝ) ≤ (n : ℝ) := by
    rw [Nat.cast_succ]
    refine le_trans ?_ hn
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hC)
    exact le_self_pow₀ (by simp) hd.ne'
  exact_mod_cast hl

/-- At a fixed state tolerance δ one coefficient K suffices
for the whole trajectory, uniformly in the input level. -/
theorem trajectory_cutoff (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (m n : ℕ), K*((m:ℝ)+1)^d ≤ (n : ℝ) →
      ∀ (f : Wave 1), Number m f → ∀ s : ℝ,
        let z := evolution d s (inclusion 1 f)
        tail mode (n+1) z ≤ δ^2 ∧ ‖z - inclusion 1 (retained (n+1) z)‖ ≤ δ := by
  obtain ⟨C,_,h⟩ := tolerance hd
  refine ⟨max 1 (C/δ),le_max_left _ _,fun m n hn f hf s => ?_⟩
  have hh := h m f hf s mode physical_modes (n+1) δ hδ (by
    rw [← div_mul_eq_mul_div]
    refine le_trans ?_ (hn.trans (by exact_mod_cast Nat.le_succ n))
    gcongr
    exact le_max_right _ _)
  refine ⟨hh,?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) hδ.le,truncation]
  exact hh

/-- The same cutoff can be used in the physical product
formula. The state accuracy ε is independent of the requested
trajectory tolerance δ since the simulation proof uses only
the initial support. All pulses act on the full physical space. -/
theorem physical_cost (hd : 0 < d) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ 0 < coefficient k C ∧
      ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 1 ≤ K ∧
        ∀ (m n : ℕ), K*((m:ℝ)+1)^d ≤ (n : ℝ) →
        ∀ (f : Wave 1), Number m f → ∀ (t ε : ℝ), 0 ≤ t → 0 < ε →
          let r := subdivisions (2*d) k C (width n) t ε
          let w := scheme (2*d) k n C t ε
          (∀ s : ℝ, let z := evolution d s (inclusion 1 f)
            tail mode (n+1) z ≤ δ^2 ∧ ‖z - inclusion 1 (retained (n+1) z)‖ ≤ δ) ∧
          0 < r ∧ w = steps (pulses (2*d)) k r t ∧ w.length = r*(4*5^k) ∧
          (∀ G ∈ w, Allowed (generators (2*d)) G) ∧
          (w.length:ℝ) ≤ coefficient k C * eq17Bound (k+1) (2*d) n t ε + 4*5^k ∧
          ‖evolution d t (inclusion 1 f) - product w (inclusion 1 f)‖ ≤ ε := by
  obtain ⟨_,C,hC,hc,h⟩ := even_simulation hd k
  refine ⟨C,hC,hc,fun δ hδ => ?_⟩
  obtain ⟨K,hK,hp⟩ := trajectory_cutoff hd hδ
  refine ⟨K,hK,fun m n hn f hf t ε ht he => ?_⟩
  have hi := input_le hd hK hn
  obtain ⟨hr,hw,hl,ha,hb,hz⟩ := h n t ε (by omega) ht he
  refine ⟨hp m n hn f hf,hr,hw,hl,ha,hb,hz _ hf.norm.le ?_⟩
  exact one_level hf.1 (by rw [← harmonic_eq]; exact hf.2) (by omega) (by positivity)

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
