/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Sites
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Combining native execution and numerical parameter counts

The two counts have different units. Their sum below gives equal
weight to an exact scalar operation and to a single elementary
gate, a convention for interpreting Eq. (36) of arXiv:1901.07653v3.
The full numerical count includes the two-level work of `totalWork`.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Givens

open Matrix
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath (Reg bitVecEquiv)
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate)
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open SiteOrder PhysicalGates LocalSupport Synthesis

open Sequence

variable {N L q : ℕ} {T : ℕ → Finset (Fin N)}
    {U : ℕ → Matrix (Reg N) (Reg N) ℂ}

/-- A single exponential upper bound on the native gate count. -/
theorem gateBound_exp (q : ℕ) : gateBound q ≤ 256 * 16^q := by
  calc
    _ ≤ (256*q^2 + 4*q + 6) * 4^q := gateBound_size q
    _ ≤ 256*(q+1)^2*4^q := Nat.mul_le_mul_right _ (by linarith only [Nat.zero_le q])
    _ ≤ 256*(2^q)^2*4^q :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self _))
    _ = _ := by
      rw [← pow_mul, mul_comm q, pow_mul, mul_assoc, ← mul_pow,
        show (2:ℕ)^2 * 4 = 16 by decide]

/-- Compatibility with the `64^q` scale of the dense fit. Matrix
exponential evaluation and data acquisition are separate operations. -/
theorem combined_bound (q : ℕ) : workBound q + gateBound q ≤ 21 * 64^q := by
  match q with
  | 0 => decide
  | 1 => decide
  | n+2 =>
    apply (Nat.add_le_add (workBound_cubic _) (gateBound_exp _)).trans
    rw [pow_add,pow_add,pow_add]
    linarith only [Nat.pow_le_pow_left (by decide : 8 ≤ 64) n,
      Nat.pow_le_pow_left (by decide : 16 ≤ 64) n, Nat.zero_le (64^n)]

/-- Actual gate list at each index, with one physical site available
for phases when the support is empty. -/
def nativeSteps (i : Fin N) (T : ℕ → Finset (Fin N)) (U : ℕ → Matrix (Reg N) (Reg N) ℂ)
    (j : ℕ) : List (ReflectionGate N) :=
  (compileSites i (T j) (U j)).value

/-- Complete scalar work for the first `L` matrices. -/
def nativeTotalWork (i : Fin N) (T : ℕ → Finset (Fin N))
    (U : ℕ → Matrix (Reg N) (Reg N) ℂ) (L : ℕ) : ℕ :=
  ∑ j ∈ Finset.range L, (compileSites i (T j) (U j)).work

/-- Partition without charging either computation twice. -/
theorem nativeTotalWork_eq (i : Fin N) (T : ℕ → Finset (Fin N))
    (U : ℕ → Matrix (Reg N) (Reg N) ℂ) (L : ℕ) :
    nativeTotalWork i T U L = totalWork T U L +
      ∑ j ∈ Finset.range L, (placeWord i (T j) (plan (T j) (U j)).value).work := by
  rw [nativeTotalWork,totalWork,← Finset.sum_add_distrib]
  rfl

/-- Uniform bounds on the actual list and parameter counts at this
prefix. These apply to changing supports. -/
theorem native_bound (i : Fin N) (h : ∀ j < L, LocalUnitary (splitSites (T j)) (U j))
    (hs : ∀ j < L, (T j).card ≤ q) :
    let w := schedule (nativeSteps i T U) L
    GateCount (reflectionCompile w) ≤ L * gateBound q ∧
      nativeTotalWork i T U L ≤ L * workBound q ∧
      nativeTotalWork i T U L + GateCount (reflectionCompile w) ≤ L * (21 * 64^q) := by
  intro w
  have hg : GateCount (reflectionCompile w) ≤ L * gateBound q := by
    rw [show w = schedule (nativeSteps i T U) L from rfl, total_count]
    calc
      _ ≤ ∑ _ ∈ Finset.range L, gateBound q := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        exact (compileSites_spec i (h j hj')).2.2.1.trans (gateBound_mono (hs j hj'))
      _ = _ := by simp
  have hw : nativeTotalWork i T U L ≤ L * workBound q := by
    calc
      _ ≤ ∑ _ ∈ Finset.range L, workBound q := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        exact (compileSites_spec i (h j hj')).2.2.2.1.trans (workBound_mono (hs j hj'))
      _ = _ := by simp
  refine ⟨hg,hw,(Nat.add_le_add hw hg).trans ?_⟩
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (combined_bound q)

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
