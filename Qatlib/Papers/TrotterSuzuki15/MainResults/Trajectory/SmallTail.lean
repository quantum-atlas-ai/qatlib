/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Small trajectory populations do not control the unbounded energy
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


/-- A superposition with mass δ at one arbitrarily high level and
the rest of the mass in the vacuum. -/
def spike (δ : ℝ) (n : ℕ) : core :=
  (Real.sqrt (1-δ):ℂ) • vacuum + (Real.sqrt δ:ℂ) • ket n

/-- Exact probabilities for the two occupied levels. -/
theorem spike_prob {δ : ℝ} (hd : δ ∈ Icc 0 1) {n : ℕ} (hn : 0 < n) (i : ℕ) :
    ‖(spike δ n : State) i‖^2 =
      (if i = 0 then 1-δ else 0) + (if i = n then δ else 0) := by
  have hd' := sub_nonneg.mpr hd.2
  have hd0 := hd.1
  have he : (spike δ n : State) i =
      (Real.sqrt (1-δ):ℂ) * (Pi.single 0 (1:ℂ) : ℕ → ℂ) i + (Real.sqrt δ:ℂ)*(Pi.single n (1:ℂ) : ℕ → ℂ) i := rfl
  rw [he]
  by_cases hi : i = 0
  · subst i
    simp [Ne.symm hn.ne',Real.sq_sqrt hd']
  by_cases hj : i = n
  · subst i
    simp [hn.ne',Real.sq_sqrt hd0]
  simp [hi,hj]

/-- The two-level example is a normalized physical state. -/
theorem spike_norm {δ : ℝ} (hd : δ ∈ Icc 0 1) {n : ℕ} (hn : 0 < n) :
    ‖(spike δ n : State)‖ = 1 := by
  have he : ‖(spike δ n : State)‖^2 = 1 := by
    rw [← (sum_sq _).tsum_eq,tsum_eq_sum (s := ({0,n} : Finset ℕ))]
    · rw [Finset.sum_pair hn.ne'.symm]
      simp [spike_prob hd hn,hn.ne',Ne.symm hn.ne']
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    simp [spike_prob hd hn,hi.1,hi.2]
  nlinarith [norm_nonneg (spike δ n : State)]

/-- Number measurements have the same law throughout a harmonic
trajectory. -/
theorem target_probability (t : ℝ) (v : State) (i : ℕ) :
    ‖target t v i‖^2 = ‖v i‖^2 := by
  change ‖phase t i * v i‖^2 = _
  rw [norm_mul,phase_norm,one_mul]

/-- The small probability tail persists for all times and is exactly
δ above any fixed occupied-level threshold m below the spike. -/
theorem spike_tail {δ : ℝ} (hd : δ ∈ Icc 0 1) {m n : ℕ} (hn : m < n) (t : ℝ) :
    numberTail (target t (spike δ n)) (m+1) = δ := by
  have hn' : 0 < n := by omega
  rw [numberTail,tsum_eq_single n]
  · rw [ite_eq_left (show m+1 ≤ n from hn),target_probability,spike_prob hd hn']
    simp [hn'.ne']
  intro i hi
  rw [target_probability,spike_prob hd hn']
  split
  · simp [show i ≠ 0 by omega]
  rfl

/-- The mean energy grows proportionally to the remote occupation. -/
theorem spike_energy {δ : ℝ} (hd : δ ∈ Icc 0 1) {n : ℕ} (hn : 0 < n) :
    ((n:ℝ)+1/2)*δ ≤ pairing (spike δ n) (hamiltonian 1 (spike δ n)) := by
  have hs := harmonic_sum (spike δ n)
  have h := hs.summable.sum_le_tsum ({n} : Finset ℕ) (fun _ _ => by positivity)
  rw [hs.tsum_eq,Finset.sum_singleton,spike_prob hd hn] at h
  simpa [hn.ne'] using h

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
