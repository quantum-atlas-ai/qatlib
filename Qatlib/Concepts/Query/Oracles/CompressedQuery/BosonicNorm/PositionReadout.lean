/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Oracles.CompressedQuery.BosonicNorm
public import Qatlib.Concepts.ManyBody.Particles.BosonFock.BosonOperators.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.Order.Antidiag.Pi

/-!
# Position readout on quasi-even condensates

For [BostanciHaferkampNirkheZhandry2026], equation (63), the occupation product is
diagonal in the position basis. The cutoff is instead diagonal in the momentum basis.
The second quantization of the Walsh–Hadamard transform connects the two bases.
This module proves the passage from a uniform bound on the distinct-guess blocks
to the controlled operator. The distance-shell estimates of Lemma 10.3 are separate.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace Qatlib.Concepts.CompressedQuery.BosonicNorm

open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.BosonFock.BosonOperators (Occupation gamma second_quantization_permanent_bridge)
open Qatlib.Concepts.CompressedQuery.BosonicNorm (fibreGate fibreGate_norm_le)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate)

/-- Fock occupations for the modes indexed by bit strings. -/
abbrev WalshFock (n ℓ : ℕ) := Occupation (2 ^ n) ℓ

/-- The multinomial mass of a position occupation profile. -/
def positionSourceMass {N ℓ : ℕ} (p : Occupation N ℓ) : ℝ :=
  (Nat.multinomial Finset.univ fun x => (p.val x : ℕ)) / (N : ℝ) ^ ℓ

/-- The position Fock state for `ℓ` independently uniform draws among `N` modes. -/
def positionSourceState (N ℓ : ℕ) : QState (Occupation N ℓ) :=
  fun p => (Real.sqrt (positionSourceMass p) : ℂ)

/-- The Born weights are exactly the multinomial probabilities of the source occupations. -/
theorem positionSourceState_born (N ℓ : ℕ) (p : Occupation N ℓ) :
    BornProb (positionSourceState N ℓ) p = positionSourceMass p := by
  have hp : 0 ≤ positionSourceMass p := by unfold positionSourceMass; positivity
  simp only [BornProb, positionSourceState, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp]

/-- A nonempty mode set gives a normalized source state in every fixed particle sector. -/
theorem positionSourceState_normalized {N : ℕ} (hN : 0 < N) (ℓ : ℕ) :
    Normalized (positionSourceState N ℓ) := by
  change (∑ p, BornProb (positionSourceState N ℓ) p) = 1
  simp only [positionSourceState_born, positionSourceMass, ← Finset.sum_div]
  have h : (∑ p : Occupation N ℓ, (Nat.multinomial Finset.univ
      (fun x => (p.val x : ℕ)) : ℝ)) = (N : ℝ) ^ ℓ := by
    classical
    calc
      _ = ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) ℓ,
          (Nat.multinomial Finset.univ k : ℝ) := by
        refine Finset.sum_bij (fun p _ x => (p.val x : ℕ)) ?_ ?_ ?_ ?_
        · intro p _
          exact Finset.mem_piAntidiag.mpr ⟨p.property, fun _ _ => Finset.mem_univ _⟩
        · intro p _ q _ hpq
          exact Subtype.ext (funext fun x => Fin.ext (congrFun hpq x))
        · intro k hk
          have hsum := (Finset.mem_piAntidiag.mp hk).1
          have hle (x : Fin N) : k x ≤ ℓ := by
            rw [← hsum]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
          exact ⟨⟨fun x => ⟨k x, Nat.lt_succ_of_le (hle x)⟩, hsum⟩, Finset.mem_univ _, rfl⟩
        · intros
          rfl
      _ = _ := by
        simpa using (Finset.sum_pow_eq_sum_piAntidiag
          (s := (Finset.univ : Finset (Fin N))) (f := fun _ => (1 : ℝ)) ℓ).symm
  rw [h, div_self (by positivity)]

/-- Measuring the occupied-position event in the source gives its exact multinomial
coverage probability for any fixed guesses. -/
theorem positionSourceState_occupied {N ℓ v : ℕ} (z : Fin v → Fin N) :
    MeasureProb (positionSourceState N ℓ)
      (Finset.univ.filter fun p : Occupation N ℓ => ∀ i, (p.val (z i) : ℕ) ≠ 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Occupation N ℓ => ∀ i, (p.val (z i) : ℕ) ≠ 0),
        positionSourceMass p := by
  simp only [MeasureProb, positionSourceState_born]

/-- The all-zero momentum mode in the numbered basis. -/
def zeroMomentum (n : ℕ) : Fin (2 ^ n) := bitVecEquiv n (fun _ => false)

/-- The number of odd occupations away from the zero momentum mode. -/
def oddMomentumModes {n ℓ : ℕ} (p : WalshFock n ℓ) : ℕ :=
  (Finset.univ.filter fun x =>
    x ≠ zeroMomentum n ∧ (p.val x : ℕ) % 2 = 1).card

/-- The quasi-even condensate projector with independent particle and odd-mode cutoffs. -/
def momentumCutoff (n ℓ r o : ℕ) : Matrix (WalshFock n ℓ) (WalshFock n ℓ) ℂ :=
  Matrix.diagonal fun p => if
    ℓ ≤ (p.val (zeroMomentum n) : ℕ) + r ∧
      oddMomentumModes p ≤ o then 1 else 0

/-- The quasi-even condensate projector is an operator-norm contraction. -/
theorem momentumCutoff_norm_le (n ℓ r o : ℕ) : ‖momentumCutoff n ℓ r o‖ ≤ 1 := by
  rw [momentumCutoff, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro x
  split <;> simp

/-- The Walsh–Hadamard transform on the numbered one-particle modes. -/
def positionHadamard (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  relabelGate (bitVecEquiv n) (HadamardN n)

/-- Relabeling the unitary Walsh matrix gives a unitary on the numbered mode basis. -/
private theorem positionHadamard_unitary (n : ℕ) :
    positionHadamard n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  let e := bitVecEquiv n
  let H := HadamardN n
  have h : H.conjTranspose * H = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp (hadamardN_unitary n)
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  change (relabelGate e H).conjTranspose * relabelGate e H = 1
  ext i j
  simp only [Matrix.mul_apply, relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.conjTranspose_apply]
  rw [Equiv.sum_comp e.symm (fun y => star (H y (e.symm i)) * H y (e.symm j))]
  change (H.conjTranspose * H) (e.symm i) (e.symm j) = _
  simp [h, Matrix.one_apply]

/-- The unitary mapping the momentum Fock basis to position amplitudes. -/
def momentumToPosition (n ℓ : ℕ) : Matrix (WalshFock n ℓ) (WalshFock n ℓ) ℂ :=
  gamma (2 ^ n) ℓ (positionHadamard n)

/-- The Fock transform is an isometry in the Euclidean matrix norm. -/
theorem momentumToPosition_isometry (n ℓ : ℕ) :
    (momentumToPosition n ℓ).conjTranspose * momentumToPosition n ℓ = 1 :=
  (second_quantization_permanent_bridge.1 (2 ^ n) ℓ
    ⟨positionHadamard n, positionHadamard_unitary n⟩ 1).1

/-- The product of the position number operators is diagonal in the position basis. -/
def positionNumberProduct {N ℓ v : ℕ} (z : Fin v → Fin N) :
    Matrix (Occupation N ℓ) (Occupation N ℓ) ℂ :=
  Matrix.diagonal fun p => ∏ i, ((p.val (z i) : ℕ) : ℂ)

/-- Each guessed occupation is at most the total particle number. -/
theorem positionNumberProduct_norm_le {N ℓ v : ℕ} (z : Fin v → Fin N) :
    ‖positionNumberProduct (ℓ := ℓ) z‖ ≤ (ℓ : ℝ) ^ v := by
  rw [positionNumberProduct, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
  intro p
  rw [norm_prod]
  simp only [Complex.norm_natCast]
  calc
    _ ≤ ∏ _ : Fin v, (ℓ : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro i _
      norm_cast
      have hi : (p.val (z i) : ℕ) ≤ ∑ x, (p.val x : ℕ) :=
        Finset.single_le_sum (f := fun x => (p.val x : ℕ))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (z i))
      exact hi.trans_eq p.property
    _ = _ := by simp

/-- The source occupation product in momentum coordinates, restricted on both sides to the
quasi-even condensate. The guesses index position modes. -/
def positionNumberSandwich {n ℓ v : ℕ} (r o : ℕ) (z : Fin v → Fin (2 ^ n)) :
    Matrix (WalshFock n ℓ) (WalshFock n ℓ) ℂ :=
  momentumCutoff n ℓ r o * (momentumToPosition n ℓ).conjTranspose *
    positionNumberProduct (ℓ := ℓ) z * momentumToPosition n ℓ * momentumCutoff n ℓ r o

/-- The source sandwich controlled by the output register, with zero blocks on repeated guesses. -/
def controlledNumberSandwich (n ℓ v r o : ℕ) :
    Matrix ((Fin v → Fin (2 ^ n)) × WalshFock n ℓ)
      ((Fin v → Fin (2 ^ n)) × WalshFock n ℓ) ℂ :=
  fibreGate fun z => if Function.Injective z then positionNumberSandwich r o z else 0

/-- A uniform per-guess estimate propagates to coherent outputs, including superpositions of
different guesses. Repeated guesses are rejected by the success event. -/
theorem controlledNumberSandwich_norm_le {n ℓ v r o : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hguess : ∀ z : Fin v → Fin (2 ^ n), Function.Injective z →
      ‖positionNumberSandwich (ℓ := ℓ) r o z‖ ≤ C) :
    ‖controlledNumberSandwich n ℓ v r o‖ ≤ C := by
  apply fibreGate_norm_le _ C hC
  intro z
  by_cases hz : Function.Injective z
  · simpa [hz] using hguess z hz
  · simpa [hz] using hC

/-- The explicit occupation-product constant from equation (63), with the cutoff on odd modes
set to a quarter of the number of guesses. -/
def quasiEvenReadoutBound (n ℓ v r : ℕ) : ℝ :=
  2 * (4 * v * ((r : ℝ) ^ 3 + v * (r : ℝ) ^ 2) * Real.sqrt ℓ /
    (2 : ℝ) ^ ((n : ℝ) / 4)) ^ v

/-- The controlled equation (63) estimate follows from the same numerical estimate on every
distinct-guess block, as required by Lemma 10.3. -/
theorem quasiEven_readout_of_uniform_block {n ℓ v r : ℕ}
    (hguess : ∀ z : Fin v → Fin (2 ^ n), Function.Injective z →
      ‖positionNumberSandwich (ℓ := ℓ) r (v / 4) z‖ ≤ quasiEvenReadoutBound n ℓ v r) :
    ‖controlledNumberSandwich n ℓ v r (v / 4)‖ ≤ quasiEvenReadoutBound n ℓ v r :=
  controlledNumberSandwich_norm_le (by unfold quasiEvenReadoutBound; positivity) hguess

/-- A coarse unconditional norm estimate for the same position-space observable, valid for
every particle count and every cutoff. -/
theorem controlledNumberSandwich_norm_le_particles (n ℓ v r o : ℕ) :
    ‖controlledNumberSandwich n ℓ v r o‖ ≤ (ℓ : ℝ) ^ v := by
  apply controlledNumberSandwich_norm_le (by positivity)
  intro z _
  have hF : ‖momentumToPosition n ℓ‖ ≤ 1 := by
    have h := (Matrix.l2_opNorm_conjTranspose_mul_self (momentumToPosition n ℓ)).symm
    rw [momentumToPosition_isometry] at h
    have h1 : ‖(1 : Matrix (WalshFock n ℓ) (WalshFock n ℓ) ℂ)‖ ≤ 1 :=
      Qatlib.Foundations.OperatorErrors.OperatorError.l2_norm_one_le
    apply (mul_self_le_mul_self_iff (norm_nonneg _) zero_le_one).mpr
    simpa only [h, one_mul] using h1
  have hFt : ‖(momentumToPosition n ℓ).conjTranspose‖ ≤ 1 := by
    rwa [Matrix.l2_opNorm_conjTranspose]
  have hQ := momentumCutoff_norm_le n ℓ r o
  have hL : ‖momentumCutoff n ℓ r o * (momentumToPosition n ℓ).conjTranspose‖ ≤ 1 :=
    (norm_mul_le _ _).trans (by simpa using mul_le_mul hQ hFt (norm_nonneg _) zero_le_one)
  have hR : ‖momentumToPosition n ℓ * momentumCutoff n ℓ r o‖ ≤ 1 :=
    (norm_mul_le _ _).trans (by simpa using mul_le_mul hF hQ (norm_nonneg _) zero_le_one)
  unfold positionNumberSandwich
  rw [Matrix.mul_assoc (_ * _ * _)]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hR).trans
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans
      (positionNumberProduct_norm_le z))))

end Qatlib.Concepts.CompressedQuery.BosonicNorm
