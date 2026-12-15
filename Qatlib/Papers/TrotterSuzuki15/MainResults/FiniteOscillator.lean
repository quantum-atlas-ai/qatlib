/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.SourceMainTheorem
public import Qatlib.Concepts.ManyBody.Particles.BosonFock.BosonOperators.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section

/-!
# A counted Suzuki word for the finite harmonic oscillator

In the harmonic-oscillator example of [Somma2016], the two Hamiltonian terms
are half the squares of the position and momentum operators, with ℏ = 1.
Use the source ladder coefficients on a finite number basis, and identify the
diagonal of the resulting Hamiltonian exactly. Interior levels have energy
j+1/2. The highest level records the missing raising transition. The same
generators define the recursively counted exponential word.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
open Qatlib.Concepts.BosonFock.BosonOperators
open Qatlib.Papers.TrotterSuzuki15.MainResults.SourceMainTheorem
open scoped BigOperators Matrix.Norms.L2Operator

namespace Qatlib.Papers.TrotterSuzuki15.MainResults

/-- Number-basis lowering with the source amplitude √j. -/
noncomputable def oscillatorLowering (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  fun i j => if j.val = i.val + 1 then (Real.sqrt (j.val : ℝ) : ℂ) else 0

/-- The number basis is the cut occupation basis of one mode. -/
def oscillatorNumberBasis (Q : ℕ) : Fin (Q+1) ≃ CutBasis 1 Q where
  toFun i := ⟨i, ⟨fun _ => Fin.last i.val, by simp⟩⟩
  invFun s := s.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨i, s⟩
    apply congrArg (Sigma.mk i)
    apply Subtype.ext
    funext j
    have hs := s.property
    fin_cases j
    apply Fin.ext
    simpa using hs.symm

/-- The oscillator lowering matrix is the existing cutoff creation adjoint in number coordinates. -/
theorem oscillator_lowering_cut_create (Q : ℕ) (i j : Fin (Q+1)) :
    oscillatorLowering (Q+1) i j =
      (cutCreate 1 Q 0)ᴴ (oscillatorNumberBasis Q i) (oscillatorNumberBasis Q j) := by
  by_cases h : j.val = i.val+1
  · simp [oscillatorLowering, Matrix.conjTranspose_apply, cutCreate, oscillatorNumberBasis, h]
  · simp [oscillatorLowering, Matrix.conjTranspose_apply, cutCreate, oscillatorNumberBasis, h]

/-- Weight of the raising-then-lowering transition, zero at the cutoff. -/
def raisingWeight {D : ℕ} (i : Fin D) : ℂ :=
  if i.val + 1 < D then (i.val + 1 : ℕ) else 0

/-- The raising-then-lowering product has exactly the indicated boundary diagonal. -/
theorem oscillator_lower_raise (D : ℕ) :
    oscillatorLowering D * (oscillatorLowering D)ᴴ = diagonal (raisingWeight (D := D)) := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.val + 1 < D
  · let z : Fin D := ⟨i.val + 1, hi⟩
    rw [Finset.sum_eq_single z]
    · by_cases hj : i = j
      · subst j
        simp [z, oscillatorLowering, raisingWeight, hi, Matrix.conjTranspose_apply,
          ← Complex.ofReal_mul]
        rw [Real.mul_self_sqrt (by positivity)]
        norm_cast
      · have h : i.val ≠ j.val := fun he => hj (Fin.ext he)
        simp [z, oscillatorLowering, Matrix.conjTranspose_apply, h, Matrix.diagonal_apply_ne _ hj]
    · intro x _ hx
      have h : x.val ≠ i.val + 1 := fun he => hx (Fin.ext he)
      simp [oscillatorLowering, h]
    · simp
  · have hzero : ∀ x : Fin D, oscillatorLowering D i x = 0 := by
      intro x
      have h : x.val ≠ i.val+1 := by have := x.isLt; omega
      simp [oscillatorLowering, h]
    simp [hzero, Matrix.diagonal_apply, raisingWeight, hi]

/-- The lowering-then-raising product is the exact truncated number operator. -/
theorem oscillator_raise_lower (D : ℕ) :
    (oscillatorLowering D)ᴴ * oscillatorLowering D = diagonal (fun i : Fin D => (i.val : ℂ)) := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : 0 < i.val
  · let z : Fin D := ⟨i.val-1, (Nat.sub_le _ _).trans_lt i.isLt⟩
    have hz : i.val = z.val+1 := by dsimp [z]; omega
    rw [Finset.sum_eq_single z]
    · by_cases hj : i = j
      · subst j
        simp [oscillatorLowering, Matrix.conjTranspose_apply, hz,
          ← Complex.ofReal_mul]
        rw [Real.mul_self_sqrt (by positivity)]
        norm_cast
      · have h : j.val ≠ z.val+1 := fun he => hj (Fin.ext (hz.trans he.symm))
        simp [oscillatorLowering, Matrix.conjTranspose_apply, h, Matrix.diagonal_apply_ne _ hj]
    · intro x _ hx
      have h : i.val ≠ x.val+1 := fun he => hx (Fin.ext (by omega))
      simp [oscillatorLowering, Matrix.conjTranspose_apply, h]
    · simp
  · have hz : i.val = 0 := by omega
    simp [Matrix.diagonal_apply, Matrix.conjTranspose_apply, oscillatorLowering, hz]

/-- The skew generators -i x²/2 and -i p²/2, written in terms of the ladder
matrices with the source position and momentum normalization. -/
noncomputable def oscillatorGenerators (D : ℕ) : List (Matrix (Fin D) (Fin D) ℂ) :=
  let a := oscillatorLowering D
  let position := (-Complex.I / 4) • (a + aᴴ)^2
  let momentum := (Complex.I / 4) • (aᴴ - a)^2
  position :: momentum :: []

/-- The exact energy on each level of the truncated generator sum. -/
noncomputable def oscillatorEnergy {D : ℕ} (i : Fin D) : ℂ := ((i.val : ℂ) + raisingWeight i) / 2

/-- Below the top level, the truncation preserves the source j+1/2 energy. -/
theorem oscillator_energy_interior {D : ℕ} (i : Fin D) (h : i.val+1 < D) :
    oscillatorEnergy i = (i.val : ℂ) + 1/2 := by
  simp [oscillatorEnergy, raisingWeight, h]
  ring

/-- Each oscillator term is skew-Hermitian. -/
theorem oscillator_generators_skew (D : ℕ) (X : Matrix (Fin D) (Fin D) ℂ)
    (hX : X ∈ oscillatorGenerators D) : Xᴴ = -X := by
  have hs : ((oscillatorLowering D)ᴴ - oscillatorLowering D)ᴴ =
      -((oscillatorLowering D)ᴴ - oscillatorLowering D) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, neg_sub]
  unfold oscillatorGenerators at hX
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hX
  rcases hX with rfl | rfl
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_pow, ← neg_smul]
    simp [Matrix.conjTranspose_add, add_comm, neg_div]
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_pow, hs, neg_sq, ← neg_smul]
    simp [neg_div]

/-- The sum of the two concrete skew generators is diagonal in the number basis. -/
theorem oscillator_generators_sum (D : ℕ) :
    (oscillatorGenerators D).sum = diagonal (fun i : Fin D => -Complex.I * oscillatorEnergy i) := by
  let a := oscillatorLowering D
  let C := a*aᴴ + aᴴ*a
  have h : (a+aᴴ)^2 - (aᴴ-a)^2 = C+C := by dsimp [C]; noncomm_ring
  calc
    (oscillatorGenerators D).sum = (-Complex.I/4) • ((a+aᴴ)^2 - (aᴴ-a)^2) := by
      simp [oscillatorGenerators, a, sub_eq_add_neg, ← neg_smul, neg_div]
    _ = (-Complex.I/2) • C := by rw [h, smul_add, ← add_smul]; congr 1; ring
    _ = _ := by
      dsimp [C, a]
      rw [oscillator_lower_raise, oscillator_raise_lower, Matrix.diagonal_add, ← Matrix.diagonal_smul]
      congr 1
      funext i
      simp [oscillatorEnergy, Pi.smul_apply, smul_eq_mul]
      ring

/-- Exact number-basis propagator of the finite generator sum. -/
noncomputable def finiteOscillatorEvolution (D : ℕ) (t : ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  diagonal (fun i => NormedSpace.exp ((t : ℂ) * (-Complex.I * oscillatorEnergy i)))

/-- For the finite oscillator, the explicit segment count produces a unitary word of
exact length r * (4 * 5^k) and operator-norm error at most ε. The target diagonal
on every interior level is the phase of the harmonic oscillator. -/
theorem finite_oscillator_suzuki_word (D k : ℕ) (t ε : ℝ) (hε : 0 < ε) :
    let hs := oscillatorGenerators D
    let r := sourceRecursiveSegments hs k t ε
    let W := recursiveSuzukiWord hs k t r
    1 ≤ r ∧ W.prod ∈ Matrix.unitaryGroup (Fin D) ℂ ∧
    W.length = r * (4 * 5^k) ∧ ‖W.prod - finiteOscillatorEvolution D t‖ ≤ ε ∧
    ∀ i : Fin D, i.val+1 < D → finiteOscillatorEvolution D t i i =
      NormedSpace.exp ((t : ℂ) * (-Complex.I * ((i.val : ℂ) + 1/2))) := by
  dsimp only
  let hs := oscillatorGenerators D
  let r := sourceRecursiveSegments hs k t ε
  have hr : 0 < r := by dsimp [r, sourceRecursiveSegments]; omega
  have hskew := oscillator_generators_skew D
  have hs' := (clause17 (Fin D)).1 hs k r t (fun _ => 0) hskew hr
  have hlen : hs.length = 2 := rfl
  have hE : NormedSpace.exp (t • hs.sum) = finiteOscillatorEvolution D t := by
    change NormedSpace.exp (t • (oscillatorGenerators D).sum) = _
    rw [oscillator_generators_sum, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    unfold finiteOscillatorEvolution
    congr 1
    funext i
    simp [Pi.smul_apply, Complex.real_smul]
  refine ⟨hr, hs'.1, ?_, ?_, ?_⟩
  · simpa only [hlen] using hs'.2.1
  · rw [← hE]
    exact sourceSegments_error hs k t ε hskew hε
  · intro i hi
    simp [finiteOscillatorEvolution, oscillator_energy_interior i hi]

end Qatlib.Papers.TrotterSuzuki15.MainResults
