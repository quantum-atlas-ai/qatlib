/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Short-log sampling and the classical lattice target

[EkerHaastad2017], §4.3–4.4 of [arXiv:1702.00249v1](https://arxiv.org/pdf/1702.00249v1).
The two index registers give the joint Fourier fiber amplitude. Good pairs give a lattice
point whose last coordinate is the hidden logarithm. The probability corollary assumes the
pair count and individual probability estimates of Lemmas 1 and 2.
-/

@[expose] public section

namespace Qatlib.Papers.ShortDlog17

open scoped BigOperators

/-- The two measurement outcomes have widths m + ℓ and ℓ. -/
abbrev Sample (m ℓ : ℕ) := Fin (2 ^ (m + ℓ)) × Fin (2 ^ ℓ)

/-- Two-register Fourier amplitude in the group-value fiber e. The preparation and Fourier
normalizations together give the reciprocal of the product of the two register sizes. -/
noncomputable def fiberAmplitude {m ℓ r : ℕ} (d : ℤ)
    (outcome : Sample m ℓ) (e : Fin r) : ℂ :=
  (∑ a : Fin (2 ^ (m + ℓ)), ∑ b : Fin (2 ^ ℓ),
    if ((a.val : ℤ) - d * b.val) % r = e.val then
      Complex.exp (2 * Real.pi * Complex.I *
        ((a.val : ℂ) * outcome.1.val + (2 : ℂ) ^ m * b.val * outcome.2.val) /
        (2 : ℂ) ^ (m + ℓ))
    else 0) / ((2 : ℂ) ^ (m + ℓ) * (2 : ℂ) ^ ℓ)

/-- Marginal probability of the two measured index registers in the stated amplitude model. -/
noncomputable def sampleProbability {m ℓ : ℕ} (r : ℕ) (d : ℤ) (outcome : Sample m ℓ) : ℝ :=
  ∑ e : Fin r, Complex.normSq (fiberAmplitude d outcome e)

/-- The source's centered phase numerator after collecting the coefficient of the second
Fourier summation variable. -/
def deviation {m ℓ : ℕ} (d : ℤ) (outcome : Sample m ℓ) : ℤ :=
  (d * outcome.1.val + (2 : ℤ) ^ m * outcome.2.val).bmod (2 ^ (m + ℓ))

/-- Definition 1 uses the closed centered window of radius one quarter of 2 to the m. -/
def GoodPair {m ℓ : ℕ} (d : ℤ) (outcome : Sample m ℓ) : Prop :=
  4 * |deviation d outcome| ≤ (2 : ℤ) ^ m

/-- The first s coordinates are the outcome-dependent rows and the last is the log coordinate. -/
abbrev LatticeVector (s : ℕ) := (Fin s → ℤ) × ℤ

/-- Integer row span in Definition 3, with the coefficient of the first row in the last slot. -/
def InLattice {m ℓ s : ℕ} (samples : Fin s → Sample m ℓ) (u : LatticeVector s) : Prop :=
  ∃ t : Fin s → ℤ, ∀ i,
    u.1 i = u.2 * (samples i).1.val + (2 : ℤ) ^ (m + ℓ) * t i

/-- The target vector for the classical lattice search. -/
def target {m ℓ s : ℕ} (samples : Fin s → Sample m ℓ) (i : Fin s) : ℤ :=
  (-((2 : ℤ) ^ m * (samples i).2.val)).bmod (2 ^ (m + ℓ))

/-- Squared Euclidean distance from a lattice vector to the target with last coordinate zero. -/
noncomputable def squaredDistance {m ℓ s : ℕ} (samples : Fin s → Sample m ℓ)
    (u : LatticeVector s) : ℝ :=
  (u.2 : ℝ) ^ 2 + ∑ i, ((u.1 i - target samples i : ℤ) : ℝ) ^ 2

/-- Good samples put the log vector in the classical search ball. The squared-radius
coefficient s/16 follows from the quarter-width window and also implies the source's s/4 bound. -/
theorem exists_close_lattice_vector {m ℓ s : ℕ} (samples : Fin s → Sample m ℓ) (d : ℤ)
    (hd₀ : 0 < d) (hd : d < (2 : ℤ) ^ m) (hgood : ∀ i, GoodPair d (samples i)) :
    ∃ u : LatticeVector s, InLattice samples u ∧ u.2 = d ∧
      squaredDistance samples u < (1 + (s : ℝ) / 16) * (2 : ℝ) ^ (2 * m) := by
  let u : LatticeVector s := (fun i => target samples i + deviation d (samples i), d)
  have hmod (i : Fin s) :
      Int.ModEq ((2 ^ (m + ℓ) : ℕ) : ℤ) (u.1 i) (d * (samples i).1.val) := by
    let q : ℕ := 2 ^ (m + ℓ)
    let a : ℤ := (2 : ℤ) ^ m * (samples i).2.val
    let b : ℤ := d * (samples i).1.val
    have ht : Int.ModEq (q : ℤ) ((-a).bmod q) (-a) := Int.bmod_emod
    have he : Int.ModEq (q : ℤ) ((b + a).bmod q) (b + a) := Int.bmod_emod
    change Int.ModEq (q : ℤ) ((-a).bmod q + (b + a).bmod q) b
    convert ht.add he using 1
    ring
  have hlattice : InLattice samples u := by
    classical
    have h (i : Fin s) : ∃ t : ℤ, u.1 i - d * (samples i).1.val = (2 : ℤ) ^ (m + ℓ) * t := by
      have hdvd := Int.modEq_iff_dvd.mp (hmod i).symm
      exact_mod_cast hdvd
    choose t ht using h
    refine ⟨t, fun i => ?_⟩
    change u.1 i = d * (samples i).1.val + (2 : ℤ) ^ (m + ℓ) * t i
    linarith only [ht i]
  refine ⟨u, hlattice, rfl, ?_⟩
  have hdR : (d : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast hd
  have hdR₀ : 0 < (d : ℝ) := by exact_mod_cast hd₀
  have hdSq : (d : ℝ) ^ 2 < ((2 : ℝ) ^ m) ^ 2 := by nlinarith
  have hterm (i : Fin s) : ((u.1 i - target samples i : ℤ) : ℝ) ^ 2 ≤
      ((2 : ℝ) ^ m / 4) ^ 2 := by
    have hdiff : u.1 i - target samples i = deviation d (samples i) := by
      simp [u]
    have hb : 4 * |(deviation d (samples i) : ℝ)| ≤ (2 : ℝ) ^ m := by
      exact_mod_cast (show 4 * |deviation d (samples i)| ≤ (2 : ℤ) ^ m from hgood i)
    rw [hdiff, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  have hsum : (∑ i, ((u.1 i - target samples i : ℤ) : ℝ) ^ 2) ≤
      (s : ℝ) * ((2 : ℝ) ^ m / 4) ^ 2 := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s))) (fun i _ => hterm i)
  unfold squaredDistance
  change (d : ℝ) ^ 2 + _ < _
  rw [Nat.mul_comm 2 m, pow_mul]
  nlinarith

/-- Finite set of measurement pairs in the good centered window. -/
noncomputable def goodPairs {m ℓ : ℕ} (d : ℤ) : Finset (Sample m ℓ) := by
  classical
  exact Finset.univ.filter (GoodPair d)

/-- Total probability of the good measurement pairs in the amplitude model. -/
noncomputable def goodProbability {m ℓ : ℕ} (r : ℕ) (d : ℤ) : ℝ :=
  ∑ z ∈ goodPairs (m := m) (ℓ := ℓ) d, sampleProbability r d z

/-- The single-execution success threshold follows from the two separate counting
and probability estimates in Lemmas 1 and 2. -/
theorem goodProbability_ge_one_eighth {m ℓ : ℕ} (r : ℕ) (d : ℤ)
    (hcount : (2 : ℝ) ^ (m + ℓ) ≤ 2 * ((goodPairs (m := m) (ℓ := ℓ) d).card : ℝ))
    (hprob : ∀ z : Sample m ℓ, GoodPair d z →
      1 / (4 * (2 : ℝ) ^ (m + ℓ)) ≤ sampleProbability r d z) :
    1 / 8 ≤ goodProbability (m := m) (ℓ := ℓ) r d := by
  classical
  let good := goodPairs (m := m) (ℓ := ℓ) d
  have hq : 0 < 4 * (2 : ℝ) ^ (m + ℓ) := by positivity
  calc
    1 / 8 ≤ (good.card : ℝ) / (4 * (2 : ℝ) ^ (m + ℓ)) := by
      apply (le_div_iff₀ hq).mpr
      linarith only [show (2 : ℝ) ^ (m + ℓ) ≤ 2 * (good.card : ℝ) from hcount]
    _ = ∑ _z ∈ good, (1 : ℝ) / (4 * (2 : ℝ) ^ (m + ℓ)) := by
      simp [div_eq_mul_inv]
    _ ≤ goodProbability r d := by
      apply Finset.sum_le_sum
      intro z hz
      exact hprob z (Finset.mem_filter.mp (show z ∈ goodPairs d from hz)).2

/-- The total index-register qubits, excluding the group register and work qubits. -/
def indexQubits (m ℓ : ℕ) : ℕ := (m + ℓ) + ℓ

/-- The lattice has one coordinate per sample plus the log coordinate. -/
theorem card_lattice_coordinate_slots (s : ℕ) : Fintype.card (Fin s ⊕ Unit) = s + 1 := by
  simp


/-- Finite trajectories in the independent repetition model of the two-register
sampler, retaining only runs whose outputs all fall in the centered window. -/
noncomputable def goodTrajectories {m ℓ : ℕ} (d : ℤ) (s : ℕ) :
    Finset (Fin s → Sample m ℓ) :=
  Fintype.piFinset (fun _ => goodPairs d)

/-- The mass of a trajectory in the independent repetition model is the product
of its individual Fourier readout masses. -/
noncomputable def trajectoryMass {m ℓ s : ℕ} (r : ℕ) (d : ℤ)
    (samples : Fin s → Sample m ℓ) : ℝ :=
  ∏ i, sampleProbability r d (samples i)

/-- The product law makes the mass of the all-good event the single-run mass
raised to the number of executions. -/
theorem good_trajectory_mass_eq {m ℓ : ℕ} (r : ℕ) (d : ℤ) (s : ℕ) :
    (∑ samples ∈ goodTrajectories (m := m) (ℓ := ℓ) d s, trajectoryMass r d samples) =
      goodProbability (m := m) (ℓ := ℓ) r d ^ s := by
  exact (Finset.sum_pow' (goodPairs d) (sampleProbability r d) s).symm

/-- An all-good trajectory supplies a bounded-distance vector with the correct log.
The same model bounds the mass of trajectories with such a vector and uses one
pair of index registers per run. The input estimates are Lemmas 1 and 2.
This establishes a success bound for the all-good event, before subset selection
or any claim about the cost of lattice enumeration. -/
theorem independent_trajectories_lattice_readout {m ℓ : ℕ} (r s : ℕ) (d : ℤ)
    (hd₀ : 0 < d) (hd : d < (2 : ℤ) ^ m)
    (hcount : (2 : ℝ) ^ (m + ℓ) ≤ 2 * ((goodPairs (m := m) (ℓ := ℓ) d).card : ℝ))
    (hprob : ∀ z : Sample m ℓ, GoodPair d z →
      1 / (4 * (2 : ℝ) ^ (m + ℓ)) ≤ sampleProbability r d z) :
    ∃ successful : Finset (Fin s → Sample m ℓ),
      (1 / 8 : ℝ) ^ s ≤ ∑ samples ∈ successful, trajectoryMass r d samples ∧
      (∀ samples ∈ successful, ∃ u : LatticeVector s, InLattice samples u ∧ u.2 = d ∧
        squaredDistance samples u < (1 + (s : ℝ) / 16) * (2 : ℝ) ^ (2 * m)) ∧
      (∑ _i : Fin s, indexQubits m ℓ) = s * (m + ℓ + ℓ) := by
  classical
  refine ⟨goodTrajectories d s, ?_, ?_, ?_⟩
  · rw [good_trajectory_mass_eq]
    exact pow_le_pow_left₀ (by norm_num) (goodProbability_ge_one_eighth r d hcount hprob) s
  · intro samples hs
    apply exists_close_lattice_vector samples d hd₀ hd
    intro i
    exact (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hs) i)).2
  · simp [indexQubits]

end Qatlib.Papers.ShortDlog17
