/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.AmbientLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The number measurement and the actual harmonic expectation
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


/-- The j-th summand of the oscillator expectation in the
normalized number basis. -/
def term (z : Hilbert 1) (j : ℕ) :=
  ((2*(j:ℝ)+1)/2)*‖inner ℂ (inclusion 1 (mode j)) z‖^2

/-- The harmonic graph expectation is exactly the sum of the
measured occupation weights, including the ground energy. -/
theorem Applied.moment (h : Applied 1 z w) : HasSum (term z) (mean z w) := by
  have hs := RCLike.hasSum_re ℂ (numberBasis.hasSum_inner_mul_inner w z)
  rw [inner_re_symm w z] at hs
  refine (hs.div_const 2).congr_fun fun j => ?_
  rw [numberBasis_apply,h,(number_mode j).2,map_smul,inner_smul_right,
    ← inner_conj_symm z (inclusion 1 (mode j)),mul_assoc,
    ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul]
  change term z j = ((2*(j:ℝ)+1)*‖inner ℂ (inclusion 1 (mode j)) z‖^2)/2
  rw [term,div_mul_eq_mul_div]

/-- On every actual number input both number moments and
discarded probabilities are controlled for all times. A single
constant works at every occupation including the vacuum. -/
theorem physical_moment (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (z : Hilbert 1), Level m z → ∀ t : ℝ,
      let u := evolution d t z
      ∃ w : Hilbert 1, Applied 1 u w ∧ HasSum (term u) (mean u w) ∧
        0 ≤ mean u w ∧ mean u w ≤ C*((m:ℝ)+1)^d ∧
        ∀ n : ℕ, tail mode n u ≤ (C*((m:ℝ)+1)^d/(2*(n:ℝ)+1))^2 := by
  obtain ⟨C,hC,h⟩ := number_domain hd
  refine ⟨C,hC,fun m z hz t => ?_⟩
  obtain ⟨f,hf,rfl⟩ := hz.smooth
  obtain ⟨w,hw,hb⟩ := h m f hf t
  refine ⟨w,hw,hw.moment,hw.nonnegative,?_,fun n => ?_⟩
  · have hi := re_inner_le_norm (𝕜 := ℂ) (evolution d t (inclusion 1 f)) w
    rw [LinearIsometryEquiv.norm_map,hf.norm,one_mul] at hi
    unfold mean
    linarith [norm_nonneg w]
  rw [div_pow,le_div_iff₀ (by positivity),mul_comm]
  exact (physical_modes.markov hw n).trans (pow_le_pow_left₀ (norm_nonneg _) hb 2)

/-- Fixed probability version with the exact power m^d for
positive m. The constant can depend on the probability and d,
and is independent of time and of both level indices. -/
theorem source_tail (hd : 0 < d) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ), 1 ≤ m → ∀ z : Hilbert 1, Level m z →
      ∀ (t : ℝ) (n : ℕ), K*(m:ℝ)^d ≤ (n : ℝ) →
        tail mode n (evolution d t z) ≤ ε := by
  obtain ⟨K,hK,h⟩ := positive_levels hd hε
  refine ⟨K,hK,fun m hm z hz t n hn => ?_⟩
  obtain ⟨f,hf,rfl⟩ := hz.smooth
  exact h m hm f hf t mode physical_modes n hn

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
