/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HadamardAnn19.NativeReduction.Actual

@[expose] public section

/-!
# Quadratic Hamiltonian for Hadamard completion

Section IV.F of arXiv:1902.07890v3 keeps some columns fixed. Their mutual
Gram energy is constant. Every fixed/missing inner product is affine in the
missing Boolean entries, so its square needs no conjunction ancillas.
Only pairs of missing columns use the original quadratic reduction.
-/

set_option autoImplicit false

open Qatlib.Foundations.BooleanEnergy.HadamardGram
open Qatlib.Foundations.BooleanEnergy.PenaltyExact
open Qatlib.Foundations.BooleanEnergy.QuboForms
open scoped BigOperators

namespace Qatlib.Papers.HadamardAnn19.MainResults.FixedColumnCompletion

variable {M K U : ℕ}

/-- Inner product between a fixed sign column and a missing sign column. -/
def crossDot (known : Fin M → Fin K → Bool) (missing : Fin M → Fin U → Bool)
    (p : Fin K × Fin U) : ℝ :=
  ∑ r, spin (known r p.1) * spin (missing r p.2)

/-- Sum of squared inner products across fixed and missing columns. -/
def crossEnergy (known : Fin M → Fin K → Bool) (missing : Fin M → Fin U → Bool) : ℝ :=
  ∑ p : Fin K × Fin U, crossDot known missing p ^ 2

/-- The three disjoint classes of unordered column-pair energies. -/
def completionEnergy (known : Fin M → Fin K → Bool) (missing : Fin M → Fin U → Bool) : ℝ :=
  energy missing + energy known + crossEnergy known missing

/-- A fixed/missing inner product is affine in the missing column's Boolean entries. -/
def crossAffine (known : Fin M → Fin K → Bool) (p : Fin K × Fin U) :
    Affine (Variable M U) :=
  ∑ r : Fin M, spin (known r p.1) • (one - (2 : ℝ) • coordinate (.inl (r, p.2)))

private theorem crossAffine_eval (known : Fin M → Fin K → Bool)
    (p : Fin K × Fin U) (x : Configuration M U) :
    affineEval x (crossAffine known p) = crossDot known (main x) p := by
  simp only [crossAffine, crossDot, map_sum, map_smul, map_sub, smul_eq_mul,
    affineEval_one, affineEval_variable]
  rfl

/-- Compile free/free pairs using the original QUBO, mixed pairs using squares of affine forms,
and fixed/fixed pairs using a constant. -/
def completionQuadratic (δ : ℝ) (known : Fin M → Fin K → Bool) : Quadratic (Variable M U) :=
  hadamardQuadratic δ + energy known • multiply one one +
    ∑ p : Fin K × Fin U, multiply (crossAffine known p) (crossAffine known p)

/-- Evaluating the compiled QUBO gives the three classes of pair energy exactly. -/
theorem completion_quadratic_eval (δ : ℝ) (known : Fin M → Fin K → Bool)
    (x : Configuration M U) :
    quadraticEval x (completionQuadratic δ known) =
      paperEnergy δ x + energy known + crossEnergy known (main x) := by
  simp only [completionQuadratic, map_add, map_smul, map_sum, smul_eq_mul, hadamardQuadratic_eval,
    quadraticEval_multiply, affineEval_one, mul_one, crossAffine_eval, crossEnergy, pow_two]

private theorem completion_valid_eval (δ : ℝ) (known : Fin M → Fin K → Bool)
    (x : Configuration M U) (hx : Valid x) :
    quadraticEval x (completionQuadratic δ known) = completionEnergy known (main x) := by
  rw [completion_quadratic_eval, paperEnergy_eq_squareEnergy, squareEnergy_valid _ _ hx]
  rfl

/-- Ground configurations of the completion QUBO are exactly valid ancillary assignments
whose missing columns minimize the fixed-column Gram objective. -/
theorem completion_ground_iff (known : Fin M → Fin K → Bool) (δ : ℝ)
    (hδ : (M : ℝ) ^ 2 < δ - 8) (x : Configuration M U) :
    IsGround (fun y => quadraticEval y (completionQuadratic δ known)) x ↔
      Valid x ∧ IsGround (completionEnergy known) (main x) := by
  have hlower (y : Configuration M U) :
      completionEnergy known (main y) ≤ quadraticEval y (completionQuadratic δ known) := by
    rw [completionEnergy, completion_quadratic_eval, paperEnergy_eq_squareEnergy]
    exact add_le_add_left (add_le_add_left (energy_le_squareEnergy _ hδ y) _) _
  have hcomplete (q : Fin M → Fin U → Bool) :
      quadraticEval (complete q) (completionQuadratic δ known) = completionEnergy known q :=
    completion_valid_eval δ known _ (complete_pair_valid q)
  constructor
  · intro h
    have hv : Valid x := by
      by_contra hn
      have hs := h (complete (main x))
      change quadraticEval x (completionQuadratic δ known) ≤
        quadraticEval (complete (main x)) (completionQuadratic δ known) at hs
      rw [completion_quadratic_eval, paperEnergy_eq_squareEnergy, hcomplete] at hs
      have hlt := energy_lt_squareEnergy _ hδ x hn
      unfold completionEnergy at hs
      linarith
    refine ⟨hv, fun q => ?_⟩
    have hy := h (complete q)
    change quadraticEval x (completionQuadratic δ known) ≤
      quadraticEval (complete q) (completionQuadratic δ known) at hy
    rw [completion_valid_eval δ known x hv, hcomplete] at hy
    exact hy
  · rintro ⟨hv, hg⟩ y
    change quadraticEval x (completionQuadratic δ known) ≤
      quadraticEval y (completionQuadratic δ known)
    rw [completion_valid_eval δ known x hv]
    exact (hg (main y)).trans (hlower y)

/-- Zero completion energy exactly requires two orthogonal column frames with all mixed
inner products zero. The equivalence also detects inconsistent fixed columns. -/
theorem completion_zero_iff (known : Fin M → Fin K → Bool) (missing : Fin M → Fin U → Bool) :
    completionEnergy known missing = 0 ↔
      IsOrthogonalFrame known ∧ IsOrthogonalFrame missing ∧ ∀ p, crossDot known missing p = 0 := by
  constructor
  · intro h
    have hk := energy_nonneg known
    have hu := energy_nonneg missing
    have hc : 0 ≤ crossEnergy known missing := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    unfold completionEnergy at h
    refine ⟨(energy_zero_iff known).1 (by linarith), (energy_zero_iff missing).1 (by linarith),
      fun p => ?_⟩
    have hp : crossDot known missing p ^ 2 ≤ crossEnergy known missing :=
      Finset.single_le_sum (f := fun q => crossDot known missing q ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
    have hz : crossDot known missing p ^ 2 = 0 := by linarith [sq_nonneg (crossDot known missing p)]
    rw [pow_two, mul_eq_zero] at hz
    exact hz.elim id id
  · rintro ⟨hk, hu, hc⟩
    rw [completionEnergy, (energy_zero_iff known).2 hk, (energy_zero_iff missing).2 hu]
    simp [crossEnergy, hc]

/-- The completion Hamiltonian has `M * U` main variables and one rowwise AND variable per
pair of missing columns, with zero additional variables for known columns. -/
theorem completion_variable_count (M U : ℕ) :
    Fintype.card (Variable M U) = M * U + M * (U * (U - 1) / 2) :=
  card_variable M U

/-- The classical completion characterization is also the basis-state quantum ground
criterion for the compiled diagonal Hamiltonian. -/
theorem completion_quantum_ground_iff (known : Fin M → Fin K → Bool) (δ : ℝ)
    (hδ : (M : ℝ) ^ 2 < δ - 8) (x : Configuration M U) :
    (∀ ψ : Configuration M U → ℂ, Normalized ψ →
      expectation (hamiltonian (completionQuadratic δ known)) (basisState x) ≤
        expectation (hamiltonian (completionQuadratic δ known)) ψ) ↔
      Valid x ∧ IsGround (completionEnergy known) (main x) :=
  (basis_quantum_ground_iff (completionQuadratic δ known) x).trans
    (completion_ground_iff known δ hδ x)

end Qatlib.Papers.HadamardAnn19.MainResults.FixedColumnCompletion
