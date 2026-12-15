/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.LieStrang.CommutatorProductFormula
public import Qatlib.Concepts.Dynamics.Evolution.InteractionEvo.CayleyTransform
public import Qatlib.Concepts.Linear.Transforms.QsvtCore.HamiltonianSim.HermitianEvolutionLipschitzGily

@[expose] public section

/-!
# Implemented first-order grid propagation

The time-evolution step of [KassalEtAl2008] consists of a potential phase word followed by a
Fourier transform, a kinetic phase word, and the inverse Fourier transform. This module gives
a norm bound and counts the actual input instructions of the repeated word. The phase words
are supplied with exact matrix interpretations for the rounded energies. Spatial truncation
is represented by a separate comparison to a reference on the same finite space.
-/

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Concepts.QsvtCore.HamiltonianSim

namespace Qatlib.Papers.ChemDynamics08.MainResults

/-- Interpret a word in execution order, with each instruction acting on the output of its
predecessor. The labels are ignored by the matrix interpreter. -/
noncomputable def gridStep {D : ℕ}
    (potential forward kinetic backward : List (Operator D × ℕ)) : Operator D :=
  pfInterpret (potential ++ forward ++ kinetic ++ backward)

/-- Repeat the four instruction lists of the first-order split step. -/
def gridWord {D : ℕ} (r : ℕ)
    (potential forward kinetic backward : List (Operator D × ℕ)) :
    List (Operator D × ℕ) :=
  (List.replicate r (potential ++ forward ++ kinetic ++ backward)).flatten

/-- The exact list length charges each supplied instruction at every step. -/
theorem grid_word_length {D : ℕ} (r : ℕ)
    (potential forward kinetic backward : List (Operator D × ℕ)) :
    (gridWord r potential forward kinetic backward).length =
      r * (potential.length + forward.length + kinetic.length + backward.length) := by
  simp [gridWord, List.length_flatten, List.map_replicate, Nat.add_assoc]

/-- A pointwise potential rounding error also bounds the operator-norm error of the diagonal
matrices. -/
theorem diagonal_potential_error {D : ℕ} (v vq : Fin D → ℝ) (hv : ℝ) (hv0 : 0 ≤ hv)
    (h : ∀ x, |vq x - v x| ≤ hv) :
    ‖(Matrix.diagonal (fun x => (vq x : ℂ)) : Operator D) -
      Matrix.diagonal (fun x => (v x : ℂ))‖ ≤ hv := by
  have heq : (Matrix.diagonal (fun x => (vq x : ℂ)) : Operator D) -
      Matrix.diagonal (fun x => (v x : ℂ)) =
      Matrix.diagonal (fun x => ((vq x - v x : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Complex.ofReal_sub]
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [heq, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hv0]
  intro x
  change ‖((vq x - v x : ℝ) : ℂ)‖ ≤ hv
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact h x

/-- Repeating the implemented first-order grid step gives a joint splitting, energy rounding,
and spatial comparison bound. The assembly has one instruction for each entry of the supplied
words for the potential, forward Fourier, kinetic, and backward Fourier passes. The kinetic
certificate is for the complete momentum-basis pass, in its actual execution order. -/
theorem compiled_grid_simulation {D r : ℕ} (hr : 0 < r)
    (T Tq reference : Operator D) (v vq : Fin D → ℝ) (t hK hV hGrid : ℝ)
    (potential forward kinetic backward : List (Operator D × ℕ))
    (hT : T.IsHermitian) (hTq : Tq.IsHermitian)
    (hkin : ‖Tq - T‖ ≤ hK)
    (hv0 : 0 ≤ hV) (hpot : ∀ x, |vq x - v x| ≤ hV)
    (hpotential : pfInterpret potential =
      HamiltonianEvolution (Matrix.diagonal (fun x => (vq x : ℂ))) (t / r))
    (hkinetic : pfInterpret backward * pfInterpret kinetic * pfInterpret forward =
      HamiltonianEvolution Tq (t / r))
    (hgrid : ‖HamiltonianEvolution (T + Matrix.diagonal (fun x => (v x : ℂ))) t -
      reference‖ ≤ hGrid) :
    ‖pfInterpret (gridWord r potential forward kinetic backward) - reference‖ ≤
        t ^ 2 / (2 * (r : ℝ)) * ‖pfComm Tq (Matrix.diagonal (fun x => (vq x : ℂ)))‖ +
        |t| * (hK + hV) + hGrid ∧
    (gridWord r potential forward kinetic backward).length =
      r * (potential.length + forward.length + kinetic.length + backward.length) := by
  let V : Operator D := Matrix.diagonal fun x => (v x : ℂ)
  let Vq : Operator D := Matrix.diagonal fun x => (vq x : ℂ)
  have hv : V.IsHermitian := by simp [V, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  have hvq : Vq.IsHermitian := by simp [Vq, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  have hstep : gridStep potential forward kinetic backward = pfLie Vq Tq (t / r) := by
    simp only [gridStep, pfInterpret_append, pfLie]
    rw [← mul_assoc (pfInterpret kinetic) (pfInterpret forward) (pfInterpret potential)]
    rw [← mul_assoc (pfInterpret backward) (pfInterpret kinetic * pfInterpret forward)
      (pfInterpret potential), ← mul_assoc (pfInterpret backward) (pfInterpret kinetic)
      (pfInterpret forward), hpotential, hkinetic]
  have hrun : pfInterpret (gridWord r potential forward kinetic backward) =
      (pfLie Vq Tq (t / r)) ^ r := by
    rw [gridWord, pfInterpret_repeat]
    exact congrArg (fun U : Operator D => U ^ r) hstep
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsplit : ‖pfInterpret (gridWord r potential forward kinetic backward) -
      HamiltonianEvolution (Vq + Tq) t‖ ≤ t ^ 2 / (2 * (r : ℝ)) * ‖pfComm Tq Vq‖ := by
    have hs : pfLie Vq Tq (t / r) ∈ unitaryGroup (Fin D) ℂ :=
      (unitaryGroup _ _).mul_mem
        (hamiltonianEvolution_unitary hTq _) (hamiltonianEvolution_unitary hvq _)
    have he := hamiltonianEvolution_unitary (hvq.add hTq) (t / r)
    have ht : (r : ℝ) * (t / r) = t := by field_simp
    rw [hrun, ← ht, ← pf_evolution_pow, ht]
    calc
      _ ≤ (r : ℝ) * ‖pfLie Vq Tq (t / r) - HamiltonianEvolution (Vq + Tq) (t / r)‖ :=
        pf_unitary_power_error _ _ hs he r
      _ ≤ (r : ℝ) * ((t / (r : ℝ)) ^ 2 / 2 * ‖pfComm Tq Vq‖) :=
        mul_le_mul_of_nonneg_left (product_formula_lie_two_term D Vq Tq _ hvq hTq) hr0.le
      _ = _ := by field_simp
  have hround : ‖HamiltonianEvolution (Vq + Tq) t -
      HamiltonianEvolution (T + V) t‖ ≤ |t| * (hK + hV) := by
    have hdiff : ‖Vq + Tq - (T + V)‖ ≤ hK + hV := by
      rw [show Vq + Tq - (T + V) = (Tq - T) + (Vq - V) by abel]
      exact (norm_add_le _ _).trans
        (add_le_add hkin (diagonal_potential_error v vq hV hv0 hpot))
    exact (hermitianEvolutionLipschitz_answer _ _ _ (hvq.add hTq) (hT.add hv) t).trans
      (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _))
  refine ⟨?_, grid_word_length r potential forward kinetic backward⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (HamiltonianEvolution (Vq + Tq) t) _).trans
    (add_le_add hsplit ((norm_sub_le_norm_sub_add_norm_sub _
      (HamiltonianEvolution (T + V) t) _).trans (add_le_add hround hgrid))) |>.trans_eq
    (by abel)

/-- The first-order schedule attains splitting tolerance `ε` with at most
`2 + t² * ‖[Tq,Vq]‖ / (2 * ε)` steps. -/
theorem grid_step_budget {D : ℕ} (Tq Vq : Operator D) (t ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ t ^ 2 / (2 * (r : ℝ)) * ‖pfComm Tq Vq‖ ≤ ε ∧
      (r : ℝ) ≤ 2 + t ^ 2 * ‖pfComm Tq Vq‖ / (2 * ε) := by
  let a := t ^ 2 * ‖pfComm Tq Vq‖ / (2 * ε)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  refine ⟨Nat.ceil a + 1, by omega, ?_, ?_⟩
  · have hr : (0 : ℝ) < ((⌈a⌉₊ + 1 : ℕ) : ℝ) := by positivity
    have hle : a ≤ ((⌈a⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil a]
    have hd := (div_le_iff₀ (by positivity : 0 < 2 * ε)).mp hle
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * ((⌈a⌉₊ + 1 : ℕ) : ℝ))]
    linarith
  · change (((⌈a⌉₊ + 1 : ℕ) : ℝ)) ≤ 2 + a
    push_cast
    linarith [Nat.ceil_lt_add_one ha]

/-- The kinetic operator obtained by applying the inverse Fourier transform to a diagonal
momentum-basis energy operator. -/
noncomputable def gridKinetic {D : ℕ} (U : Matrix.unitaryGroup (Fin D) ℂ)
    (k : Fin D → ℝ) : Operator D :=
  (U : Operator D) * Matrix.diagonal (fun x => (k x : ℂ)) * (U : Operator D)ᴴ

/-- A Hermitian diagonal momentum energy remains Hermitian after the Fourier basis change. -/
private theorem grid_kinetic_hermitian {D : ℕ} (U : Matrix.unitaryGroup (Fin D) ℂ)
    (k : Fin D → ℝ) : (gridKinetic U k).IsHermitian := by
  have hs : star (fun x : Fin D => (k x : ℂ)) = fun x => (k x : ℂ) := by
    funext x
    exact Complex.conj_ofReal _
  simp [gridKinetic, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.diagonal_conjTranspose, hs, mul_assoc]

/-- Position and momentum rounding bounds both enter the error of the same four-pass word.
The two phase lists implement the given diagonal phase tables, and the Fourier lists implement
the forward and inverse transforms. This permits exact finite-grid arithmetic or independently
certified gate implementations of the supplied tables. -/
theorem fourier_grid_simulation {D r : ℕ} (hr : 0 < r)
    (U : Matrix.unitaryGroup (Fin D) ℂ) (reference : Operator D)
    (k kq v vq : Fin D → ℝ) (t hK hV hGrid : ℝ)
    (potential forward kinetic backward : List (Operator D × ℕ))
    (hk0 : 0 ≤ hK) (hk : ∀ x, |kq x - k x| ≤ hK)
    (hv0 : 0 ≤ hV) (hv : ∀ x, |vq x - v x| ≤ hV)
    (hp : pfInterpret potential = Matrix.diagonal
      (fun x => Complex.exp (((-(t / r * vq x) : ℝ) : ℂ) * Complex.I)))
    (hf : pfInterpret forward = (U : Operator D)ᴴ)
    (hkword : pfInterpret kinetic = Matrix.diagonal
      (fun x => Complex.exp (((-(t / r * kq x) : ℝ) : ℂ) * Complex.I)))
    (hb : pfInterpret backward = (U : Operator D))
    (hgrid : ‖HamiltonianEvolution (gridKinetic U k +
      Matrix.diagonal (fun x => (v x : ℂ))) t - reference‖ ≤ hGrid) :
    ‖pfInterpret (gridWord r potential forward kinetic backward) - reference‖ ≤
        t ^ 2 / (2 * (r : ℝ)) *
          ‖pfComm (gridKinetic U kq) (Matrix.diagonal (fun x => (vq x : ℂ)))‖ +
        |t| * (hK + hV) + hGrid ∧
    (gridWord r potential forward kinetic backward).length =
      r * (potential.length + forward.length + kinetic.length + backward.length) := by
  refine compiled_grid_simulation hr (gridKinetic U k) (gridKinetic U kq) reference
    v vq t hK hV hGrid potential forward kinetic backward
    (grid_kinetic_hermitian U k) (grid_kinetic_hermitian U kq) ?_ hv0 hv ?_ ?_ hgrid
  · have hu := Qatlib.Foundations.OperatorErrors.OperatorError.l2_norm_unitary_le_one U.property
    have huv : ‖(U : Operator D)ᴴ‖ ≤ 1 := by simpa only [← Matrix.star_eq_conjTranspose, norm_star] using hu
    rw [gridKinetic, gridKinetic, ← sub_mul, ← mul_sub]
    exact Qatlib.Foundations.OperatorErrors.OperatorError.l2_norm_sandwich_le _ _ _
      hu huv |>.trans (diagonal_potential_error k kq hK hk0 hk)
  · rw [hp, Qatlib.Concepts.InteractionEvo.CayleyTransform.cayley_evolution_diagonal]
  · rw [hf, hb, hkword, gridKinetic,
      Qatlib.Concepts.InteractionEvo.CayleyTransform.cayley_evolution_conjugate,
      Qatlib.Concepts.InteractionEvo.CayleyTransform.cayley_evolution_diagonal]

end Qatlib.Papers.ChemDynamics08.MainResults
