/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.GroundDBrak24.MainResults.ZField

/-!
# Compiling the diagonal optimization Hamiltonian

In [GroundDBrak24], Eqs. (44) and (59) describe the nearest-neighbor
Ising generator with a field on every site. Equation (60) gives a
two-CNOT construction for each interacting pair. We count the entire
emitted program and distinguish the total divided by the number of
sites from physical parallel depth.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.DiagonalIsing

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open BondCZ BondEmbedding BondProgram BondEdges SegmentProgram PauliBond PauliFactors ZField

variable {n m : ℕ}

/-- The coupling on one specified bond. -/
def interaction (e : Edge n) (J : ℝ) : RegOp n :=
  (J : ℂ) • (wireGate n e.a PauliZ * wireGate n e.b PauliZ)

/-- The classical Ising generator on an indexed family of interacting pairs. -/
def generator (E : Fin m → Edge n) (B : Fin n → ℝ) (J : Fin m → ℝ) : RegOp n :=
  field B + ∑ i, interaction (E i) (J i)

/-- The periodic generator is exactly Eq. (59) with the wrapped successor. -/
theorem ring_generator (hn : 2 ≤ n) (B J : Fin n → ℝ) :
    generator (ringEdge hn) B J =
      ∑ i, ((B i : ℂ) • wireGate n i PauliZ +
        (J i : ℂ) • (wireGate n i PauliZ * wireGate n (ringEdge hn i).b PauliZ)) := by
  rw [Finset.sum_add_distrib]
  rfl

/-- Site fields and ZZ products give a Hermitian operator for real coefficients. -/
theorem generator_hermitian (E : Fin m → Edge n) (B : Fin n → ℝ) (J : Fin m → ℝ) :
    (generator E B J).IsHermitian := by
  refine (field_hermitian B).add ?_
  unfold IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [interaction, conjTranspose_smul, conjTranspose_mul, wireGate_conjTranspose,
    wireGate_conjTranspose, pauliZ_conjTranspose, Complex.star_def, Complex.conj_ofReal,
    (z_commute (E i).b (E i).a).eq]

/-- Every local Z commutes with the entire interaction on any edge. -/
theorem z_interaction (i : Fin n) (e : Edge n) (J : ℝ) :
    Commute (wireGate n i PauliZ) (interaction e J) :=
  ((z_commute i e.a).mul_right (z_commute i e.b)).smul_right _

/-- All ZZ interactions commute, even when their two bonds share an endpoint. -/
theorem interactions_commute (e f : Edge n) (J K : ℝ) :
    Commute (interaction e J) (interaction f K) :=
  ((z_interaction e.a f K).mul_left (z_interaction e.b f K)).smul_left _

/-- The site fields and the entire coupling sum commute for arbitrary weights. -/
theorem field_interactions_commute (E : Fin m → Edge n) (B : Fin n → ℝ) (J : Fin m → ℝ) :
    Commute (field B) (∑ i, interaction (E i) (J i)) :=
  Commute.sum_left _ _ _ (fun i _ => Commute.sum_right _ _ _
    (fun j _ => (z_interaction i (E j) (J j)).smul_left _))

/-- One instance of Eq. (60) for every edge. -/
def pairWord (E : Fin m → Edge n) (J : Fin m → ℝ) (t : ℝ) : List (ReflectionGate n) :=
  ordered fun i => zzWord (E i).a (E i).b (J i * t)

/-- The pair portion of the program is exact, using two CNOTs per interaction. -/
theorem pair_execution (E : Fin m → Edge n) (J : Fin m → ℝ) (t : ℝ) :
    Realizes (pairWord E J t) (m * 2)
      (HamiltonianEvolution (∑ i, interaction (E i) (J i)) t) := by
  rw [← commuting_product (fun i => interaction (E i) (J i))
    (fun _ _ _ => interactions_commute _ _ _ _)]
  apply ordered_spec
  intro i
  obtain ⟨hl,hc,_,he⟩ := zz_execution (E i).distinct (J i * t)
  refine ⟨hl,hc,?_⟩
  rw [he, pair_tensor, interaction, scaled_evolution]

/-- Full Ising circuit, retaining every interaction slot even at zero angle. -/
def isingWord (E : Fin m → Edge n) (B : Fin n → ℝ) (J : Fin m → ℝ) (t : ℝ) :
    List (ReflectionGate n) :=
  pairWord E J t ++ (fieldPulses B t).map emit

/-- Exact simulation of the whole diagonal Hamiltonian without Trotter steps. -/
theorem ising_execution (E : Fin m → Edge n) (B : Fin n → ℝ) (J : Fin m → ℝ) (t : ℝ) :
    Realizes (isingWord E B J t) (m * 2) (HamiltonianEvolution (generator E B J) t) := by
  have h := (pair_execution E J t).append (field_execution B t)
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  unfold generator HamiltonianEvolution
  rw [smul_add, Matrix.exp_add_of_commute _ _
    (((field_interactions_commute E B J).smul_left _).smul_right _)]

/-- For the ring there are `2n` CZ instructions in the literal program.
The quotient by the number of qubits is two. It is a normalized count. -/
theorem ring_ising_cz (hn : 2 ≤ n) (B J : Fin n → ℝ) (t : ℝ) :
    let gs := translate (isingWord (ringEdge hn) B J t)
    czCount gs = 2*n ∧ czCount gs / n = 2 ∧
      program gs = HamiltonianEvolution (generator (ringEdge hn) B J) t := by
  intro gs
  have h := (ising_execution (ringEdge hn) B J t).cz
  exact ⟨h.2.1.trans (Nat.mul_comm _ _), h.2.1 ▸ Nat.mul_div_cancel_left 2 (by omega),
    h.2.2⟩

/-- When all couplings vanish, omitting the pair blocks gives the same
evolution using only the independent one-qubit pulses. -/
theorem no_couplings (E : Fin m → Edge n) (B : Fin n → ℝ) (t : ℝ) :
    Realizes ((fieldPulses B t).map emit) 0
      (HamiltonianEvolution (generator E B (fun _ => 0)) t) := by
  simpa [generator, interaction] using field_execution B t

end Qatlib.Papers.GroundDBrak24.MainResults.DiagonalIsing
