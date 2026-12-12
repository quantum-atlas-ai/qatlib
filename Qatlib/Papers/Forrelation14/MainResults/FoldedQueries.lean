/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Forrelation14.MainResults.OutputMass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw

/-!
# Coherent phase queries for Forrelation

[Forrelation14], Proposition 6 and §7 ([arXiv:1411.5729v1](https://arxiv.org/abs/1411.5729v1)).
The two control branches share a phase query to the tuple of Boolean functions at each
round. The right branch traverses the suffix in reverse. An absent right query in the
last round acts as the identity. The cost model counts a coherently addressed phase
query as one oracle call and treats a controlled Hadamard as a two-qubit gate.
-/

@[expose] public section

set_option autoImplicit false

open Qatlib.Papers.Forrelation14.MainResults
open Qatlib.Papers.Forrelation14.MainResults.Model
open scoped BigOperators

namespace Qatlib.Papers.Forrelation14.MainResults.FoldedQueries

variable {n : ℕ}

/-- The phase oracle multiplies each computational basis amplitude by the Boolean sign. -/
def phaseQuery (f : Cube n → Bool) (v : RealCube n) : RealCube n :=
  fun x => v x * sign (f x)

/-- The all-zero computational basis state. -/
def zeroRegister (n : ℕ) : RealCube n :=
  fun x => if x = (fun _ => false) then 1 else 0

/-- The Walsh kernel is symmetric. -/
private theorem walsh_symmetric (x y : Cube n) : walsh x y = walsh y x := by
  have hd : dot x y = dot y x := by
    unfold dot
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  simp only [walsh, hd]

/-- The first Hadamard layer prepares the uniform register. -/
private theorem hadamard_zero (n : ℕ) :
    hadamardOf (zeroRegister n) = fun _ => 1 / Real.sqrt ((2 : ℝ) ^ n) := by
  funext x
  unfold hadamardOf
  simp [zeroRegister, ite_mul, walsh_symmetric (fun _ : Fin n => false) x, walsh_zero_right]

/-- The normalized Walsh transform is self-adjoint on real amplitudes. -/
private theorem hadamard_inner (v w : RealCube n) :
    (∑ x, hadamardOf v x * w x) = ∑ x, v x * hadamardOf w x := by
  simp only [hadamardOf, div_mul_eq_mul_div, ← mul_div_assoc, ← Finset.sum_div,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [walsh_symmetric y x]
  ring

/-- Moving a phase query from one side of a real overlap to the other preserves it. -/
private theorem phase_inner (f : Cube n → Bool) (v w : RealCube n) :
    (∑ x, v x * phaseQuery f w x) = ∑ x, phaseQuery f v x * w x := by
  apply Finset.sum_congr rfl
  intro x _
  simp only [phaseQuery]
  ring

/-- A branch applies a register Hadamard before each query in traversal order. -/
private noncomputable def runBranch (fs : List (Cube n → Bool)) (v : RealCube n) : RealCube n :=
  fs.foldl (fun state f => phaseQuery f (hadamardOf state)) v

/-- A branch preserves squared norm through each Hadamard and phase query. -/
private theorem branch_mass (fs : List (Cube n → Bool)) (v : RealCube n) :
    (∑ x, runBranch fs v x ^ 2) = ∑ x, v x ^ 2 := by
  induction fs generalizing v with
  | nil => rfl
  | cons f fs ih =>
    change (∑ x, runBranch fs (phaseQuery f (hadamardOf v)) x ^ 2) = _
    rw [ih, ← hadamardOf_sum_sq v]
    apply Finset.sum_congr rfl
    intro x _
    cases h : f x <;> simp [phaseQuery, sign, h]

/-- A single coherently addressed phase query with an optional inactive control branch. -/
structure QueryRound (n : ℕ) where
  left : Cube n → Bool
  right : Option (Cube n → Bool)

/-- A round applies a shared Hadamard when both branches query, or a controlled Hadamard
when only the left branch queries, followed by the coherently addressed phase query. -/
noncomputable def QueryRound.run (round : QueryRound n) (v : RealCube n × RealCube n) :
    RealCube n × RealCube n :=
  (phaseQuery round.left (hadamardOf v.1),
    match round.right with
    | none => v.2
    | some f => phaseQuery f (hadamardOf v.2))

/-- Pair each forward query with the next backward query, if there is one. -/
def pairRounds : List (Cube n → Bool) → List (Cube n → Bool) → List (QueryRound n)
  | [], _ => []
  | f :: fs, gs => ⟨f, gs.head?⟩ :: pairRounds fs gs.tail

/-- The paired schedule has one round for each forward query. -/
private theorem pair_rounds_length (fs gs : List (Cube n → Bool)) :
    (pairRounds fs gs).length = fs.length := by
  induction fs generalizing gs with
  | nil => rfl
  | cons f fs ih => simp [pairRounds, ih]

/-- When the backward schedule is no longer, both branches execute in full. -/
private theorem pair_rounds_run (fs gs : List (Cube n → Bool)) (h : gs.length ≤ fs.length)
    (v w : RealCube n) :
    (pairRounds fs gs).foldl (fun state round => round.run state) (v, w) =
      (runBranch fs v, runBranch gs w) := by
  induction fs generalizing gs v w with
  | nil =>
    have hg : gs = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst gs
    rfl
  | cons f fs ih =>
    cases gs with
    | nil =>
      exact ih [] (Nat.zero_le _) (phaseQuery f (hadamardOf v)) w
    | cons g gs =>
      exact ih gs (by simpa using h) (phaseQuery f (hadamardOf v))
        (phaseQuery g (hadamardOf w))

/-- The controlled query schedule traverses the first `⌈k/2⌉` oracles forward and the rest
backward. Each written round makes one phase query to the coherently addressed input. -/
def foldedRounds {k : ℕ} (f : Fin k → Cube n → Bool) : List (QueryRound n) :=
  let fs := List.ofFn f
  pairRounds (fs.take ((k + 1) / 2)) (fs.drop ((k + 1) / 2)).reverse

/-- The number of queries in the executed folded schedule is `⌈k/2⌉`. -/
theorem folded_query_count {k : ℕ} (f : Fin k → Cube n → Bool) :
    (foldedRounds f).length = (k + 1) / 2 := by
  rw [foldedRounds, pair_rounds_length, List.length_take, List.length_ofFn, Nat.min_eq_left]
  omega

/-- Hadamard gate count for the schedule, including control preparation and measurement-basis
rotation and the final controlled data layer. Each data layer uses exactly `n` gates. -/
def foldedGateCount {k : ℕ} (f : Fin k → Cube n → Bool) : ℕ :=
  n * ((foldedRounds f).length + 1) + 2

/-- The data Hadamards use at most `n(k+1)` gates, with two additional control gates. -/
theorem folded_gate_bound {k : ℕ} (f : Fin k → Cube n → Bool) :
    foldedGateCount f ≤ n * (k + 1) + 2 := by
  rw [foldedGateCount, folded_query_count]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left n (by omega)) 2

/-- On nonempty input registers and tuples, the gate count is at most `4 n k`. -/
theorem folded_gate_bound_mul {k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (f : Fin k → Cube n → Bool) : foldedGateCount f ≤ 4 * (n * k) := by
  have h : n ≤ n * k := by simpa using Nat.mul_le_mul_left n hk
  calc
    _ ≤ n * (k + 1) + 2 := folded_gate_bound f
    _ = n * k + n + 2 := by simp [Nat.mul_add]
    _ ≤ _ := by omega

/-- The plus outcome of the executed folded circuit, with the initial and final control
Hadamards together supplying a factor of `1/2` on each branch amplitude. -/
noncomputable def foldedPlusMass {k : ℕ} (f : Fin k → Cube n → Bool) : ℝ :=
  let v := (foldedRounds f).foldl (fun state round => round.run state)
    (zeroRegister n, zeroRegister n)
  ∑ x, ((hadamardOf v.1 x + v.2 x) / 2) ^ 2

/-- Moving a reversed branch across the overlap reconstructs forward execution. -/
private theorem reverse_overlap (fs : List (Cube n → Bool)) (v w : RealCube n) :
    (∑ x, hadamardOf v x * runBranch fs.reverse w x) =
      ∑ x, hadamardOf (runBranch fs v) x * w x := by
  induction fs generalizing v w with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.reverse_cons, runBranch, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [phase_inner, ← hadamard_inner]
    exact ih (phaseQuery f (hadamardOf v)) w

/-- An additional Hadamard at the end of the forward execution gives the public recurrence. -/
private theorem forward_amplitude {k : ℕ} (f : Fin k → Cube n → Bool) :
    hadamardOf (runBranch (List.ofFn f) (zeroRegister n)) = forrelationAmplitude n k f := by
  induction k with
  | zero => simpa [runBranch, forrelationAmplitude] using hadamard_zero n
  | succ k ih =>
    rw [List.ofFn_succ_last]
    simp only [runBranch, List.foldl_append, List.foldl_cons, List.foldl_nil, forrelationAmplitude]
    change hadamardOf (phaseQuery (f (Fin.last k))
      (hadamardOf (runBranch (List.ofFn fun j => f j.castSucc) (zeroRegister n)))) = _
    rw [ih]
    rfl

/-- The folded control measurement accepts with the probability in Proposition 6. -/
theorem folded_plus_mass {k : ℕ} (hk : 0 < k) (f : Fin k → Cube n → Bool) :
    foldedPlusMass f = (1 + kfoldForrelation f) / 2 := by
  let fs := List.ofFn f
  let left := fs.take ((k + 1) / 2)
  let right := fs.drop ((k + 1) / 2)
  have hle : right.reverse.length ≤ left.length := by
    simp [left, right, fs]
    omega
  let z := zeroRegister n
  change (∑ x, ((hadamardOf ((pairRounds left right.reverse).foldl
    (fun state round => round.run state) (z, z)).1 x + ((pairRounds left right.reverse).foldl
    (fun state round => round.run state) (z, z)).2 x) / 2) ^ 2) = _
  rw [pair_rounds_run _ _ hle]
  have hz : (∑ x, z x ^ 2) = 1 := by simp [z, zeroRegister, ite_pow]
  have hnorm₀ := branch_mass left z
  have hnorm₁ := branch_mass right.reverse z
  let a := hadamardOf (runBranch left z)
  let b := runBranch right.reverse z
  have hoverlap : (∑ x, a x * b x) = kfoldForrelation f := by
    change (∑ x, hadamardOf (runBranch left z) x * runBranch right.reverse z x) = _
    rw [reverse_overlap]
    have happ : runBranch right (runBranch left z) = runBranch fs z := by
      unfold runBranch
      rw [← List.foldl_append, show left ++ right = fs from List.take_append_drop _ _]
    rw [happ]
    change (∑ x, hadamardOf (runBranch (List.ofFn f) (zeroRegister n)) x * z x) = _
    rw [forward_amplitude]
    simp_rw [← kfoldForrelationAt_eq_amplitude hk]
    simp [z, zeroRegister, mul_ite, kfoldForrelationAt, kfoldForrelation, walsh_zero_right]
  change (∑ x, ((a x + b x) / 2) ^ 2) = _
  have hnorma : (∑ x, a x ^ 2) = 1 := by
    dsimp only [a]
    rw [hadamardOf_sum_sq, hnorm₀, hz]
  have hnormb : (∑ x, b x ^ 2) = 1 := hnorm₁.trans hz
  have h (x : Cube n) : ((a x + b x) / 2) ^ 2 =
      (a x ^ 2 + b x ^ 2 + 2 * (a x * b x)) / 4 := by ring
  simp_rw [h]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hnorma, hnormb, hoverlap]
  ring

/-- After the independent one-quarter rejection, the executed circuit meets both promise
thresholds of Proposition 6. -/
theorem folded_promise_error {k : ℕ} (hk : 0 < k) (f : Fin k → Cube n → Bool) :
    (|kfoldForrelation f| ≤ 1 / 100 → (3 / 4) * foldedPlusMass f < 2 / 5) ∧
    (3 / 5 ≤ kfoldForrelation f → 3 / 5 ≤ (3 / 4) * foldedPlusMass f) := by
  rw [folded_plus_mass hk]
  exact kfold_Forrelation_solvable_error_four_tenths _

/-- The Fourier Sampling outcome mass after two register Hadamards and one intervening phase
query, followed by measurement in the computational basis. -/
noncomputable def fourierSamplingMass (f : Cube n → Bool) (y : Cube n) : ℝ :=
  hadamardOf (phaseQuery f (hadamardOf (zeroRegister n))) y ^ 2

/-- For every outcome, the one-query Fourier Sampling circuit has exactly the target mass. -/
theorem fourier_sampling_mass (f : Cube n → Bool) (y : Cube n) :
    fourierSamplingMass f y = walshCoeff f y ^ 2 := by
  rw [fourierSamplingMass, hadamard_zero]
  congr 1
  simp only [hadamardOf, phaseQuery, walshCoeff, one_div, mul_assoc, ← Finset.mul_sum]
  rw [mul_comm ((Real.sqrt ((2 : ℝ) ^ n))⁻¹), ← div_eq_mul_inv, div_div,
    ← pow_two, Real.sq_sqrt (by positivity)]

end Qatlib.Papers.Forrelation14.MainResults.FoldedQueries
