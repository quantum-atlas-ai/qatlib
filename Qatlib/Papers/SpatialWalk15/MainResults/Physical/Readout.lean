/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.DenseNetwork
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Embedding the one-excitation sector into two explicit qubits

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

variable {G : SimpleGraph V} [DecidableRel G.Adj]

variable {l i j : V} {D : Finset V}

/-- Alice's qubit, Bob's qubit, and a register recording the remaining
excitation or vacuum. Some basis directions are unused. -/
abbrev Receivers (V : Type) := Fin 2 × Fin 2 × Option V

/-- Basis encoding of a single excitation, with Alice at i and Bob at j. -/
def address (i j k : V) : Receivers V :=
  if k = i then (1,0,none) else if k = j then (0,1,none) else (0,0,some k)

omit [Fintype V] in
/-- The environment label ensures the encoding is injective. -/
theorem address_injective (i j : V) : Function.Injective (address i j) := by
  intro k l h
  unfold address at h
  split_ifs at h <;> simp_all

/-- The two distinguished coordinates and their spectator register. -/
def decode (i j : V) : EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ (Receivers V) where
  toFun x := ∑ k, x k • ket (address i j k)
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum,mul_smul]

/-- Applying the encoding to any single vertex. -/
theorem decode_ket (i j k : V) : decode i j (ket k) = ket (address i j k) := by
  change ∑ l, ket k l • ket (address i j l) = _
  simp [ket_at,ite_smul]

/-- Matrix elements at the encoded addresses reproduce the original
state amplitudes. -/
theorem decode_at (i j k : V) (x : EuclideanSpace ℂ V) :
    ⟪ket (address i j k),decode i j x⟫_ℂ = x k := by
  change ⟪ket (address i j k),∑ l, x l • ket (address i j l)⟫_ℂ = _
  rw [inner_sum]
  simp [inner_smul_right,read_ket,ket_at,(address_injective i j).eq_iff,mul_ite]

/-- The encoding is an isometry on the entire single-excitation sector. -/
theorem decode_inner (i j : V) (x y : EuclideanSpace ℂ V) :
    ⟪decode i j x,decode i j y⟫_ℂ = ⟪x,y⟫_ℂ := by
  change ⟪∑ k, x k • ket (address i j k),decode i j y⟫_ℂ = _
  rw [sum_inner]
  simp only [inner_smul_left,decode_at]
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The Bell target becomes the symmetric |10⟩, |01⟩ pair with the
rest of the network in its vacuum. -/
theorem decode_bell (h : i ≠ j) :
    decode i j (bell i j) = signedPair (ket ((1,0,none) : Receivers V))
      (ket (0,1,none)) 1 := by
  rw [bell,signedPair,map_smul,map_add,map_smul,decode_ket,decode_ket]
  simp [address,h.symm,signedPair]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
