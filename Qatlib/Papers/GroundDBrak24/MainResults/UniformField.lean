/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.GroundDBrak24.MainResults.ZField
public import Qatlib.Papers.GroundDBrak24.MainResults.ParityLayers
import Qatlib.Concepts.Circuit.Synthesis.CircuitImpl.MultiControl.ElementaryCommutation

/-!
# Uniform magnetic field and exchange interactions

For the uniform-field case of Eqs. (52)–(54) in [GroundDBrak24] the
total Z operator commutes with the exchange terms. Its evolution can be
applied exactly in a separate sweep. The statement holds for both open
and cyclic chains and permits a signed overall exchange coupling.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.UniformField

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliYBool)
open Qatlib.Concepts.CircuitImpl.MultiControl (source_wireGate_commute)
open Qatlib.Concepts.TensorRegisters.RegisterModel (partitionLift)
open Qatlib.Papers.ManyBodySim96.MainResults (partitionLift_mul partitionLift_add)
open Qatlib.Concepts.CostModels.Reflection (count pair count_append)
open BondMatrices (Qubit first second)
open BondEmbedding SegmentProgram BondEdges PauliBond PauliFactors
open RegisterTrotter ChainProgram ParityLayers ZField

variable {n m : ℕ}

private theorem pair_commute :
    Commute (PauliX ⊗ₖ PauliX + pauliYBool ⊗ₖ pauliYBool)
      (first PauliZ + second PauliZ) := by
  rw [Commute, SemiconjBy]
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [first, second, PauliX, PauliZ, permMatrix, pauliYBool, Matrix.mul_apply,
      Matrix.one_apply, Fintype.sum_prod_type]

/-- The XXZ exchange conserves the sum of its two local Z components. -/
theorem bond_commute (e : Edge n) (Δ : ℝ) :
    Commute (e.term Δ) (wireGate n e.a PauliZ + wireGate n e.b PauliZ) := by
  have hx : Commute (e.component 0 + e.component 1)
      (wireGate n e.a PauliZ + wireGate n e.b PauliZ) := by
    have hc := congrArg (partitionLift (splitPair e.distinct)) pair_commute.eq
    rw [partitionLift_mul, partitionLift_mul, partitionLift_add, partitionLift_add,
      pair_first, pair_second, pair_tensor, pair_tensor] at hc
    exact hc
  have hz (i : Fin n) : Commute (e.component 2) (wireGate n i PauliZ) :=
    (z_commute e.a i).mul_left (z_commute e.b i)
  rw [e.term_eq]
  exact hx.add_left (((hz e.a).add_right (hz e.b)).smul_left _)

private theorem outside (e : Edge n) (i : Fin n) (ha : i ≠ e.a) (hb : i ≠ e.b)
    (Δ : ℝ) : Commute (e.term Δ) (wireGate n i PauliZ) := by
  have hc (A : Qubit) :
      Commute (wireGate n e.a A * wireGate n e.b A) (wireGate n i PauliZ) :=
    Commute.mul_left (source_wireGate_commute _ _ ha.symm _ _)
      (source_wireGate_commute _ _ hb.symm _ _)
  rw [Edge.term, pair_xxz]
  exact ((hc PauliX).add_left (hc pauliYBool)).add_left ((hc PauliZ).smul_left _)

/-- The full uniform field commutes with each bond separately. No schedule
or evenness condition is needed for this identity. -/
theorem term_commute (e : Edge n) (Δ B : ℝ) :
    Commute (e.term Δ) (field (fun _ => B)) := by
  have hb : e.b ∈ (Finset.univ : Finset (Fin n)).erase e.a := by simp [e.distinct.symm]
  rw [field, ← Finset.smul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ e.a),
    ← Finset.add_sum_erase _ _ hb, ← add_assoc]
  refine ((bond_commute e Δ).add_right ?_).smul_right _
  apply Commute.sum_right
  intro i hi
  obtain ⟨hib,hia⟩ := Finset.mem_erase.mp hi
  exact outside e i (Finset.mem_erase.mp hia).1 hib Δ

/-- The unitary of a uniform field can be separated without any additional
Trotter approximation. -/
theorem exchange_commute (E : Fin m → Edge n) (Δ B : ℝ) :
    Commute (hamiltonian E Δ) (field (fun _ => B)) :=
  Commute.sum_left _ _ _ (fun i _ => term_commute (E i) Δ B)

/-- Exchange and uniform field, with the field present on every site. -/
def model (E : Fin m → Edge n) (Δ J B : ℝ) : RegOp n :=
  (J : ℂ) • hamiltonian E Δ + field (fun _ => B)

/-- This physical Hamiltonian is Hermitian for all real couplings. -/
theorem model_hermitian (E : Fin m → Edge n) (Δ J B : ℝ) : (model E Δ J B).IsHermitian :=
  ((hamiltonian_hermitian E Δ).smul (by simp [IsSelfAdjoint] : IsSelfAdjoint (J : ℂ))).add
    (field_hermitian _)

/-- Triangle bound with the actual numbers of bonds and sites. -/
theorem model_norm_le (E : Fin m → Edge n) (Δ J B : ℝ) :
    ‖model E Δ J B‖ ≤ |J| * (m * (2 + |Δ|)) + n * |B| := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hamiltonian_norm_le E Δ) (abs_nonneg _)
  · simpa using field_norm_le (fun _ : Fin n => B)

/-- The signed time of the exchange is `J*t`. In the positive-exponent
convention one evaluates this identity at `−t`. -/
theorem exact_split (E : Fin m → Edge n) (Δ J B t : ℝ) :
    HamiltonianEvolution (model E Δ J B) t =
      HamiltonianEvolution (field (fun _ => B)) t *
      HamiltonianEvolution (hamiltonian E Δ) (J*t) := by
  rw [model, add_comm, ← scaled_evolution]
  unfold HamiltonianEvolution
  rw [smul_add, Matrix.exp_add_of_commute _ _
    ((((exchange_commute E Δ B).symm.smul_right (J : ℂ)).smul_left _).smul_right _)]

/-- The symmetric exchange schedule followed by the exact field layer. -/
def withField (s : Synthesis) (E : Fin m → Edge n) (Δ J B t : ℝ) (M : ℕ) :
    List (ReflectionGate n) :=
  compile s Δ (secondPlan E (J*t) M) ++ (fieldPulses (fun _ : Fin n => B) t).map emit

/-- Appending the uniform field leaves the entangling-gate count unchanged. -/
theorem field_step_execution (s : Synthesis) (E : Fin m → Edge n) (h : TwoLayers E)
    (Δ J B t : ℝ) (M : ℕ) :
    Realizes (withField s E Δ J B t M) (M * ((2*((m+1)/2) + m/2) * s.cost))
      (HamiltonianEvolution (field (fun _ => B)) t *
        strangStep (oddLayer E) (evenLayer E) Δ (J*t) M ^ M) :=
  (second_execution s E h Δ (J*t) M).append (field_execution _ t)

/-- The exchange and field phases in the separate implementation. -/
def withFieldPulses (E : Fin m → Edge n) (Δ J B t : ℝ) (M : ℕ) : List (Pulse n) :=
  phaseTable Δ (secondPlan E (J*t) M) ++ fieldPulses (fun _ : Fin n => B) t

/-- With independent Pauli rotations the same literal circuit uses two
extra phase instructions per site, beyond its pair-gate count. -/
theorem field_phase_table (E : Fin m → Edge n) (Δ J B t : ℝ) (M : ℕ) :
    (withFieldPulses E Δ J B t M).map emit = withField .separate E Δ J B t M ∧
    (angles (withFieldPulses E Δ J B t M)).length =
      count pair (withField .separate E Δ J B t M) + n * 2 := by
  have ht := phase_table_spec Δ (secondPlan E (J*t) M)
  have ha (u v : List (Pulse n)) : angles (u ++ v) = angles u ++ angles v :=
    List.filterMap_append
  unfold withFieldPulses withField
  rw [List.map_append, ht.1, ha, List.length_append, field_angles, ht.2,
    count_append, (field_execution _ _).2.1, add_zero]
  exact ⟨rfl,rfl⟩

/-- The field is unitary and exact, so it preserves the entire error norm
against the physical exchange-plus-field evolution. -/
theorem field_step_error (s : Synthesis) (E : Fin m → Edge n) (h : TwoLayers E)
    (Δ J B t : ℝ) (M : ℕ) (hM : 0 < M) :
    ‖reflectionProgramMatrix (withField s E Δ J B t M) -
      HamiltonianEvolution (model E Δ J B) t‖ ≤
      (|J*t|^3 / (M : ℝ)^2) *
        strangConstant (hamiltonian (oddLayer E) Δ) (hamiltonian (evenLayer E) Δ) := by
  rw [withField, reflectionProgramMatrix_append, (field_execution _ _).2.2,
    exact_split, ← mul_sub, CStarRing.norm_mem_unitary_mul _
      (hamiltonianEvolution_unitary (field_hermitian _) _)]
  exact second_error s E h Δ (J*t) M hM

end Qatlib.Papers.GroundDBrak24.MainResults.UniformField
