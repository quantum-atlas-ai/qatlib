/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Pauli.Blocks
public import Qatlib.Papers.QAOACSP16.MainResults.Pauli.Ground
public import Qatlib.Papers.QAOACSP16.MainResults.Readout.Drive
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Independent Pauli Hamiltonians and their classical encoding

Distinct nonidentity words, arbitrary real weights and separate
finite laws give the full noncommuting operator in Corollary 7.
The cost maximized by the circuit is the negative energy of an
explicit product state.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Pauli

open Matrix Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Readout

/-- Random weighted sum of distinct nonidentity Pauli words. -/
structure Model (V P : Type) [Fintype V] [Fintype P] (m : ℕ) where
  /-- Local symbols in the order I,X,Y,Z. -/
  symbol : Fin m → V → Fin 4
  /-- The Pauli expansion lists each term once. -/
  distinct : Function.Injective symbol
  /-- The trace term has been removed. -/
  active : ∀ i, (sites (symbol i)).Nonempty
  /-- Individual independent parameter laws. -/
  law : Fin m → FinDist P
  /-- Real coefficient at the given parameter. -/
  weight : Fin m → P → ℝ

namespace Model

variable {V P : Type} [Fintype V] [Fintype P] {m k d : ℕ} (H : Model V P m)

/-- A sample of the actual Hermitian matrix. -/
def operator (ω : Fin m → P) :=
  ∑ i, (H.weight i (ω i) : ℂ) • word (H.symbol i)

/-- Every realization is Hermitian. -/
theorem hermitian (ω : Fin m → P) : (H.operator ω).IsHermitian := by
  rw [operator,Matrix.IsHermitian,Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (word_hermitian (H.symbol i)).smul (by
    simp [IsSelfAdjoint])

/-- Signed classical objective associated to this model. -/
def drive : Drive (V × Bool) P m where
  support := fun i => support (H.symbol i)
  active := fun i => nonempty _ (H.active i)
  law := H.law
  amplitude := fun i p => -H.weight i p * radius ^ (sites (H.symbol i)).card

/-- The transformation introduces no collisions between supports. -/
theorem distinct_supports : Function.Injective H.drive.support := injective.comp H.distinct

/-- At most two bits are used for each of the k qubits of a term. -/
theorem arity (h : ∀ i, (sites (H.symbol i)).card ≤ k) (i : Fin m) :
    (H.drive.support i).card ≤ 2*k :=
  (width _).trans (Nat.mul_le_mul_left _ (h i))

variable [DecidableEq V]

/-- Each bit is incident to at most the given number of terms per qubit. -/
theorem degree (hd : ∀ v, (Finset.univ.filter fun i => v ∈ sites (H.symbol i)).card ≤ d) :
    H.drive.degree d := by
  intro p
  refine le_trans (Finset.card_le_card ?_) (hd p.1)
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,site_mem _ (Finset.mem_filter.mp hi).2⟩

/-- The physical Hamiltonian has vanishing trace. -/
theorem trace_zero (ω : Fin m → P) : (H.operator ω).trace = 0 := by
  rw [operator,Matrix.trace_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.trace_smul,traceless _ (H.active i),smul_zero]

/-- Exact product state energy for every string of 2n bits. -/
theorem energy (ω : Fin m → P) (x : V × Bool → Bool) :
    star (state x) ⬝ᵥ H.operator ω *ᵥ state x = ↑(-H.drive.cost ω x) := by
  rw [operator,Matrix.sum_mulVec,dotProduct_sum,Drive.cost,← Finset.sum_neg_distrib,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,expectation]
  unfold drive
  push_cast
  ring

/-- A string with a large classical score witnesses a low-energy
product state and hence a bound on the true spectral minimum. -/
theorem bound (ω : Fin m → P) (x : V × Bool → Bool) :
    ground (H.operator ω) ≤ -H.drive.cost ω x := by
  have h := ground_le (H.operator ω) (state_unit x)
  rwa [H.energy,Complex.ofReal_re] at h

end Model

end Qatlib.Papers.QAOACSP16.MainResults.Pauli
