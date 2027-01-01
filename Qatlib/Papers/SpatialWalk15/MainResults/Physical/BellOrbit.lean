/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.LocalPauli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All four Bell targets by acting on one qubit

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

open scoped Kronecker
open QubitPauli

/-- Even or odd parity and either relative sign, with vacuum in all
other sites. The two booleans index the four standard Bell vectors. -/
def bellTarget (V : Type) [Fintype V] [DecidableEq V] (even minus : Bool) :
    EuclideanSpace ℂ (Receivers V) :=
  let σ : ℝ := if minus then -1 else 1
  if even then signedPair (ket (0,0,none)) (ket (1,1,none)) σ
  else signedPair (ket (0,1,none)) (ket (1,0,none)) σ

/-- Apply X to select even parity, followed by Z for a negative sign. -/
def bellGate (even minus : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if minus then pauliZ else 1)*(if even then pauliX else 1)

/-- Each choice is a unitary operation on Alice alone. -/
theorem gate_unitary (even minus : Bool) :
    bellGate even minus ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Submonoid.mul_mem
  · cases minus
    · exact Submonoid.one_mem _
    exact pauliZ_unitary
  cases even
  · exact Submonoid.one_mem _
  exact pauliX_unitary

/-- Identity on the tensor product. -/
theorem alice_identity (V : Type) [DecidableEq V] :
    alice V 1 = (1 : Matrix (Receivers V) (Receivers V) ℂ) := by
  rw [alice,one_kronecker_one]

/-- Each local gate sends the embedded symmetric excitation to the
corresponding parity and sign. -/
theorem bell_orbit (h : i ≠ j) (even minus : Bool) :
    op (alice V (bellGate even minus)) (decode i j (bell i j)) =
      bellTarget V even minus := by
  rw [decode_bell h,bellGate,alice_mul,map_mul]
  change op (alice V (if minus then pauliZ else 1))
    (op (alice V (if even then pauliX else 1))
      (signedPair (ket (1,0,none)) (ket (0,1,none)) 1)) = _
  cases even <;> cases minus <;>
    simp [bellTarget,signedPair,alice_identity,map_add,alice_x,alice_z,add_comm]

/-- Every Bell target has norm one, independently of the number of
unused environment coordinates. -/
theorem target_unit (V : Type) [Fintype V] [DecidableEq V] (even minus : Bool) :
    ‖bellTarget V even minus‖ = 1 := by
  have hu (k l : Receivers V) (h : k ≠ l) (σ : ℝ) (hs : σ^2 = 1) :
      ‖signedPair (ket k) (ket l) σ‖ = 1 := by
    have hp := rho_pos (by decide : 0 < 2)
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [signedPair,scale_norm,abs_of_pos hp,mul_pow,norm_add_sq (𝕜 := ℂ),inner_smul_right,
      ket_off h,mul_zero,map_zero,ket_norm,scale_norm,ket_norm,mul_one,sq_abs,hs,rho_sq]
    norm_num
  cases even <;> cases minus <;> exact hu _ _ (by simp) _ (by norm_num)

/-- Equality for any state of the network, including states with
amplitude still outside the two receivers. -/
theorem bell_invariant (h : i ≠ j) (even minus : Bool) (x : EuclideanSpace ℂ V) :
    ⟪bellTarget V even minus,op (alice V (bellGate even minus)) (decode i j x)⟫_ℂ =
      ⟪bell i j,x⟫_ℂ := by
  rw [← bell_orbit h,unitary_pair (alice_unitary V (gate_unitary _ _)),decode_inner]

/-- Full-network probability with a final operation on Alice. -/
def readBell (G : SimpleGraph V) [DecidableRel G.Adj] (l i j : V) (d t : ℝ)
    (even minus : Bool) :=
  ‖⟪bellTarget V even minus,op (alice V (bellGate even minus))
    (decode i j (walk (bellMatrix G l i j d) t (ket l)))⟫_ℂ‖^2

/-- The end-to-end preparation bound covers all four targets on the
same graph at the same time. -/
theorem four_targets {f : ℕ → unitInterval} (h : DenseRange f) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      Whp f (fun n G => ∀ l i j, Triple G l i j → ∀ even minus,
        |readBell G l i j (scale n (f n)) (searchTime n) even minus - 1| ≤ e n) := by
  obtain ⟨e,he,hp⟩ := dense_peaks h
  refine ⟨e,he,hp.mono (Eventually.of_forall ?_)⟩
  intro n G hg l i j ht even minus
  rw [readBell,bell_invariant ht.2.2.1]
  exact hg.2 l i j ht

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
