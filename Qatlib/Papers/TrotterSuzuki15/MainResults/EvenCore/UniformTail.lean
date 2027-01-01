/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.EnergyTail
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform physical cutoffs at fixed probability or controlled state error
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


/-- A tolerance in state norm calls for an inverse tolerance
in the cutoff scale. The estimate holds simultaneously for
all physical times. -/
theorem tolerance (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (f : Wave 1), Number m f → ∀ (t : ℝ)
        (φ : ℕ → Wave 1), Modes φ → ∀ (n : ℕ) (δ : ℝ), 0 < δ →
      C*((m:ℝ)+1)^d/δ ≤ (n : ℝ) →
        tail φ n (evolution d t (inclusion 1 f)) ≤ δ^2 := by
  obtain ⟨C,hC,h⟩ := probability hd
  refine ⟨C,hC,fun m f hf t φ hφ n δ hδ hn => ?_⟩
  refine (h m f hf t φ hφ n).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  rw [div_le_iff₀ (by positivity),mul_comm δ]
  rw [div_le_iff₀ hδ] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n]) hδ.le)

/-- For every prescribed probability threshold there is one
constant that works for all input levels and all times. This
is the uniform interpretation of the cutoff in the paper. -/
theorem uniform_tail (hd : 0 < d) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ) (f : Wave 1), Number m f → ∀ (t : ℝ)
        (φ : ℕ → Wave 1), Modes φ → ∀ n : ℕ, K*((m:ℝ)+1)^d ≤ (n : ℝ) →
      tail φ n (evolution d t (inclusion 1 f)) ≤ ε := by
  obtain ⟨C,hC,h⟩ := tolerance hd
  refine ⟨C/Real.sqrt ε,by positivity,fun m f hf t φ hφ n hn => ?_⟩
  have hh := h m f hf t φ hφ n (Real.sqrt ε) (by positivity) (by rwa [div_mul_eq_mul_div] at hn)
  rwa [Real.sq_sqrt hε.le] at hh

/-- On positive levels the cutoff can equivalently be written
with m^d as in the asymptotic statement. The preceding result
additionally covers the vacuum. -/
theorem positive_levels (hd : 0 < d) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (f : Wave 1), Number m f →
      ∀ (t : ℝ) (φ : ℕ → Wave 1), Modes φ → ∀ n : ℕ, K*(m:ℝ)^d ≤ (n : ℝ) →
        tail φ n (evolution d t (inclusion 1 f)) ≤ ε := by
  obtain ⟨K,hK,h⟩ := uniform_tail hd hε
  refine ⟨K*2^d,by positivity,fun m hm f hf t φ hφ n hn => h m f hf t φ hφ n ?_⟩
  rw [mul_assoc,← mul_pow] at hn
  refine le_trans ?_ hn
  gcongr
  linarith [(show (1:ℝ) ≤ m by exact_mod_cast hm)]

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
