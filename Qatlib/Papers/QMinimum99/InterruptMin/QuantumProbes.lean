/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.QMinimum99.InterruptMin.ClassicalProbes
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdversarySearch.MarkedSupport.MarkedColumns
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

/-!
# Quantum query optimality on injective minimum-finding tables

[DurrHoyer1996], §1 p. 1 cites the search lower bound for its optimality
benchmark. A change at one address changes only those columns of a coherent
table query. The hybrid bound on complete measured records therefore applies
to a finite adaptive program with arbitrary workspace and intermediate instruments.
-/

@[expose] public section

namespace Qatlib.Papers.QMinimum99

open Qatlib Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.AdversarySearch.MarkedSupport
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open scoped Classical BigOperators ComplexOrder

variable {D N R : ℕ} {A W : Type}

/-- Reversible full-entry lookup, using a value-dependent involution on the
answer register and preserving both the queried address and workspace. -/
def lookupPerm (e : Fin D ≃ Fin N × A × W) (act : ℕ → A → A) (T : Fin N → ℕ)
    (j : Fin D) : Fin D :=
  e.symm ((e j).1, act (T (e j).1) (e j).2.1, (e j).2.2)

/-- An involutive answer action makes the complete table lookup involutive. -/
theorem lookup_involutive (e : Fin D ≃ Fin N × A × W) (act : ℕ → A → A)
    (ha : ∀ v, Function.Involutive (act v)) (T : Fin N → ℕ) :
    Function.Involutive (lookupPerm e act T) := by
  intro j
  simp [lookupPerm, ha _ _]

/-- The swap encoding realizes full-value access with an N+1 dimensional
answer register. Starting in zero it loads the exact table entry. -/
theorem lookup_zero (e : Fin D ≃ Fin N × Fin (N+1) × W)
    (T : Fin N → Fin (N+1)) (i : Fin N) (w : W) :
    lookupPerm e (fun v => Equiv.swap 0 (Fin.ofNat (N+1) v)) (fun j => (T j).val)
      (e.symm (i, 0, w)) = e.symm (i, T i, w) := by
  simp [lookupPerm]

/-- The channel for a coherent table lookup acts by conjugation by its physical permutation. -/
noncomputable def lookupChannel (e : Fin D ≃ Fin N × A × W) (act : ℕ → A → A)
    (ha : ∀ v, Function.Involutive (act v)) (T : Fin N → ℕ) : QuantumChannel D D :=
  oracleChannel (permMatrix (lookupPerm e act T)) (permMatrix_unitary (lookup_involutive e act ha T))

private theorem guess_bound {X : Type} [Fintype X] (hN : 0 < N)
    (law : Fin N → FinDist X) (base : FinDist X) (decode : X → Fin N) :
    (∑ z : Fin N, (1/(N : ℝ)) * ∑ p : X, if decode p = z then (law z).prob p else 0) ≤
      1/(N : ℝ) + 2 * ∑ z : Fin N, (1/(N : ℝ)) *
          ((∑ p : X, |(law z).prob p - base.prob p|)/2) := by
  have nonneg : 0 ≤ 1/(N : ℝ) := by positivity
  have hp (z : Fin N) (p : X) : (if decode p = z then (law z).prob p else 0) ≤
      (if decode p = z then base.prob p else 0) + |(law z).prob p-base.prob p| := by
    split_ifs
    · linarith [le_abs_self ((law z).prob p-base.prob p)]
    · simp
  have hb : (∑ z : Fin N, (1/(N : ℝ)) * ∑ p : X, if decode p = z then base.prob p else 0) = 1/N := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp [base.sum_one]
  calc
    _ ≤ ∑ z : Fin N, (1/(N : ℝ)) * ∑ p : X,
          ((if decode p = z then base.prob p else 0) + |(law z).prob p-base.prob p|) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hp z p) nonneg
    _ = _ := by
      simp only [Finset.sum_add_distrib, mul_add, hb]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring

/-- Any finite adaptive quantum protocol identifying the minimum with average
success at least one half on the injective hard family uses at least √N/16
coherent full-entry probes for N≥4. Support requests have a fixed table-independent answer. -/
theorem quantum_minimum_lower (hN : 4 ≤ N) (e : Fin D ≃ Fin N × A × W)
    (act : ℕ → A → A) (ha : ∀ v, Function.Involutive (act v))
    (S : ℝ → Fin R) (P : Program D R) (ρ : Operator D) (hρ : ρ.PosSemidef)
    (ht : (Matrix.trace ρ).re = 1) (decode : Path P → Fin N)
    (hsuccess : (1/2 : ℝ) ≤ ∑ z : Fin N, (1/(N : ℝ)) *
      ∑ p : Path P, if decode p = z then
        (pathLaw (fun _ => lookupChannel e act ha (hiddenTable z)) S P ρ hρ ht).prob p else 0) :
    Real.sqrt N/16 ≤ queryDepth P := by
  let original := fun i : Fin N => i.val+1
  let U := fun z : Fin N => permMatrix (lookupPerm e act (hiddenTable z))
  let V := permMatrix (lookupPerm e act original)
  have hu z : U z ∈ Matrix.unitaryGroup (Fin D) ℂ := permMatrix_unitary (lookup_involutive _ _ ha _)
  have hv : V ∈ Matrix.unitaryGroup (Fin D) ℂ := permMatrix_unitary (lookup_involutive _ _ ha _)
  have col : ∀ (_ : Bool) (z : Fin N) (j : Fin D), some (e j).1 ≠ some z →
      ∀ i, U z i j = V i j := by
    intro mode z j hj i
    have hn : (e j).1 ≠ z := fun h => hj (congrArg some h)
    simp [U, V, permMatrix, lookupPerm, hiddenTable, original, hn]
    rfl
  have hn : 0 < N := by omega
  have hb := marked_adaptive_hybrid hn (fun _ j => some (e j).1) (fun z _ => U z) (fun _ => V)
    (fun z _ => hu z) (fun _ => hv) col S P ρ hρ
  rw [ht, mul_one] at hb
  have hg := guess_bound hn (fun z => pathLaw (fun _ => lookupChannel e act ha (hiddenTable z)) S P ρ hρ ht)
    (pathLaw (fun _ => lookupChannel e act ha original) S P ρ hρ ht) decode
  have h := hsuccess.trans hg
  have he : (1/2 : ℝ) ≤ 1/(N : ℝ) + 2 * ((2/Real.sqrt N) * (queryDepth P : ℝ)) :=
    h.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)))
  have hn4 : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hinv : 1/(N:ℝ) ≤ 1/4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hq : (1/4 : ℝ) ≤ (4 * queryDepth P)/Real.sqrt N := by
    calc
      _ ≤ 2 * ((2/Real.sqrt N) * (queryDepth P : ℝ)) := by linarith
      _ = _ := by ring
  have := (le_div_iff₀ hs).mp hq
  linarith

end Qatlib.Papers.QMinimum99
