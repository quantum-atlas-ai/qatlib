/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Occupations
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Born tail bounds for the actual harmonic energy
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


/-- Number eigenvectors in the physical realization. This
predicate does not assume completeness. -/
def Modes (φ : ℕ → Wave 1) :=
  Orthonormal ℂ (fun j => inclusion 1 (φ j)) ∧ ∀ j, Number j (φ j)

/-- Probability of observing a level at or above n, with each
number eigenvector measured in the physical Hilbert space. -/
def tail (φ : ℕ → Wave 1) (n : ℕ) (z : Hilbert 1) : ℝ :=
  ∑' j : ℕ, ‖inner ℂ (inclusion 1 (φ (j+n))) z‖^2

variable {φ : ℕ → Wave 1}

/-- Bessel's inequality applies to each infinite occupation tail. -/
theorem Modes.shifted (h : Modes φ) (n : ℕ) :
    Orthonormal ℂ (fun j : ℕ => inclusion 1 (φ (j+n))) :=
  h.1.comp (fun j => j+n) (fun _ _ he => Nat.add_right_cancel he)

/-- The probability sum converges for every physical vector. -/
theorem Modes.summable (h : Modes φ) (n : ℕ) (z : Hilbert 1) :
    Summable (fun j : ℕ => ‖inner ℂ (inclusion 1 (φ (j+n))) z‖^2) :=
  (h.shifted n).inner_products_summable z

/-- Measuring the graph image multiplies the amplitude in
absolute value by the corresponding oscillator eigenvalue. -/
theorem measured (hw : Applied 1 z w) {f : Wave 1} (hf : Number m f) :
    ‖inner ℂ (inclusion 1 f) w‖ =
      (2*(m:ℝ)+1)*‖inner ℂ (inclusion 1 f) z‖ := by
  rw [norm_inner_symm,hw,hf.2,map_smul,inner_smul_right,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (by positivity),norm_inner_symm]

/-- A second moment form of Markov's bound, for the entire
upper tail in the physical representation. -/
theorem Modes.markov (h : Modes φ) (hw : Applied 1 z w) (n : ℕ) :
    (2*(n:ℝ)+1)^2 * tail φ n z ≤ ‖w‖^2 := by
  rw [tail,← tsum_mul_left]
  refine tsum_le_of_sum_le' (by positivity) fun s => ?_
  refine (Finset.sum_le_sum (s := s) ?_).trans ((h.shifted n).sum_inner_products_le w)
  intro j _
  rw [measured hw (h.2 _),mul_pow]
  gcongr
  exact Nat.le_add_left _ _

/-- Uniform occupation bound, with explicit dependence on the
input level, the first discarded index and the even degree. -/
theorem probability (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (f : Wave 1), Number m f → ∀ (t : ℝ)
        (φ : ℕ → Wave 1), Modes φ → ∀ n : ℕ,
      tail φ n (evolution d t (inclusion 1 f)) ≤ (C*((m:ℝ)+1)^d/(2*(n:ℝ)+1))^2 := by
  obtain ⟨C,hC,h⟩ := number_domain hd
  refine ⟨C,hC,fun m f hf t φ hφ n => ?_⟩
  obtain ⟨w,hw,hb⟩ := h m f hf t
  rw [div_pow,le_div_iff₀ (by positivity),mul_comm]
  exact (hφ.markov hw n).trans (pow_le_pow_left₀ (norm_nonneg _) hb 2)

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
