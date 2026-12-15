/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Qatlib.Concepts.Algebraic.HiddenStructure.SemidirectHSP.CosetStates.BicharacterPairing

/-!
# Pretty-good measurement effects on the support

Given a generalized inverse square root, the effects sum to a support projection.
The folded fiber model admits an explicit diagonal inverse square root.
-/

@[expose] public section

set_option autoImplicit false


open Matrix Complex

noncomputable section

namespace Qatlib.Concepts.SemidirectHSP.PgmSupport

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- An inverse square root specified by Hermitian symmetry and two generalized-inverse equations. -/
structure PGMRoot (S : Matrix n n ℂ) where

  root : Matrix n n ℂ
  /-- The inverse root is Hermitian. -/
  herm : rootᴴ = root

  ginv_left : S * (root * root) * S = S

  ginv_right : (root * root) * S * (root * root) = root * root

variable {S : Matrix n n ℂ}

/-- Conjugate an ensemble term by the inverse square root of its sum. -/
def pgmEffect (R : PGMRoot S) (σ : ι → Matrix n n ℂ) (d : ι) : Matrix n n ℂ :=
  R.root * σ d * R.root

/-- The support projector obtained by conjugating the ensemble sum. -/
def pgmProj (R : PGMRoot S) : Matrix n n ℂ :=
  R.root * S * R.root

omit [DecidableEq n] [Fintype ι] [DecidableEq ι] in
/-- An effect constructed from a Hermitian state and Hermitian root is Hermitian. -/
theorem pgmEffect_conjTranspose (R : PGMRoot S) (σ : ι → Matrix n n ℂ)
    (hσ : ∀ d, (σ d)ᴴ = σ d) (d : ι) :
    (pgmEffect (S := S) R σ d)ᴴ = pgmEffect (S := S) R σ d := by
  simp only [pgmEffect, Matrix.conjTranspose_mul, R.herm, hσ d, Matrix.mul_assoc]

omit [DecidableEq n] [DecidableEq ι] in
/-- The effects sum to the support projector. -/
theorem pgmEffect_sum (R : PGMRoot S) (σ : ι → Matrix n n ℂ)
    (hS : ∑ d, σ d = S) :
    ∑ d, pgmEffect (S := S) R σ d = pgmProj (S := S) R := by
  simp only [pgmEffect, pgmProj, ← hS, Finset.mul_sum, Finset.sum_mul]

omit [DecidableEq n] in
/-- The support projector is idempotent. -/
theorem pgmProj_idem (R : PGMRoot S) :
    pgmProj (S := S) R * pgmProj (S := S) R = pgmProj (S := S) R := by
  simp only [pgmProj]
  calc (R.root * S * R.root) * (R.root * S * R.root)
      = R.root * (S * (R.root * R.root) * S) * R.root := by noncomm_ring
    _ = R.root * S * R.root := by rw [R.ginv_left]

omit [DecidableEq n] in
/-- The support projector is Hermitian. -/
theorem pgmProj_herm (R : PGMRoot S) (hS : Sᴴ = S) :
    (pgmProj (S := S) R)ᴴ = pgmProj (S := S) R := by
  simp only [pgmProj, Matrix.conjTranspose_mul, R.herm, hS, Matrix.mul_assoc]

omit [DecidableEq n] [Fintype ι] [DecidableEq ι] in
/-- Cyclically moving the two root factors gives the trace against the generalized inverse. -/
theorem pgmEffect_trace (R : PGMRoot S) (σ : ι → Matrix n n ℂ) (d : ι) :
    (pgmEffect (S := S) R σ d).trace = (σ d * (R.root * R.root)).trace := by
  simp only [pgmEffect]
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]

/-- Average the real trace pairings of states and their corresponding effects. -/
def succProbOf (E σ : ι → Matrix n n ℂ) : ℝ :=
  (((Fintype.card ι : ℕ) : ℝ))⁻¹ * ∑ d, ((E d * σ d).trace).re

/-- The average success expression obtained from the pretty-good measurement effects. -/
def pgmSucc (R : PGMRoot S) (σ : ι → Matrix n n ℂ) : ℝ :=
  succProbOf (pgmEffect (S := S) R σ) σ

omit [DecidableEq n] [DecidableEq ι] in
/-- Expand the average pretty-good measurement success as the indicated trace sum. -/
theorem pgmSucc_eq (R : PGMRoot S) (σ : ι → Matrix n n ℂ) :
    pgmSucc (S := S) R σ
      = (((Fintype.card ι : ℕ) : ℝ))⁻¹ *
        ∑ d, ((R.root * σ d * R.root * σ d).trace).re := by
  simp only [pgmSucc, succProbOf, pgmEffect, Matrix.mul_assoc]

omit [DecidableEq n] [DecidableEq ι] in
/-- The sum of effect traces is the trace of their support projector. -/
theorem pgmEffect_trace_sum (R : PGMRoot S) (σ : ι → Matrix n n ℂ)
    (hS : ∑ d, σ d = S) :
    (∑ d, pgmEffect (S := S) R σ d).trace = (pgmProj (S := S) R).trace := by
  rw [pgmEffect_sum R σ hS]

section Folded

variable {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
variable [Nonempty ι]

/-- The number of possible measurement labels, interpreted as a real scalar. -/
def cardR : ℝ := ((Fintype.card ι : ℕ) : ℝ)

/-- The matrix of one hidden label in the basis indexed by fibers. -/
def foldState (c : ℝ) (κ : ι → W → W → ℂ) (η : X → W → ℝ) (d : ι) :
    Matrix (X × W) (X × W) ℂ :=
  fun i j => if i.1 = j.1 then (c : ℂ) * κ d i.2 j.2 *
    ((Real.sqrt (η i.1 i.2 * η j.1 j.2) : ℝ) : ℂ) else 0

/-- The diagonal inverse square root in the folded model. -/
def foldInv2 (c : ℝ) (η : X → W → ℝ) : Matrix (X × W) (X × W) ℂ :=
  diagonal (fun i => (((Real.sqrt (c * cardR (ι := ι) * η i.1 i.2))⁻¹ : ℝ) : ℂ))

variable {c : ℝ} {κ : ι → W → W → ℂ} {η : X → W → ℝ}

/-- For a positive scalar, squaring the reciprocal square root gives the reciprocal. -/
theorem inv_sqrt_sq_real {a : ℝ} (ha : 0 < a) :
    (Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹ = a⁻¹ := by
  rw [← mul_inv, ← pow_two, Real.sq_sqrt (le_of_lt ha)]

/-- The reciprocal square-root identity transported from real to complex scalars. -/
theorem inv_sqrt_sq_c {a : ℝ} (ha : 0 < a) :
    (((Real.sqrt a)⁻¹ : ℝ) : ℂ) * (((Real.sqrt a)⁻¹ : ℝ) : ℂ) = ((a : ℂ))⁻¹ := by
  rw [← Complex.ofReal_mul, inv_sqrt_sq_real ha, Complex.ofReal_inv]

omit [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] in
/-- The diagonal normalization factor is positive when the scaling and each fiber weight are positive. -/
theorem keypos (hc : 0 < c) (hη : ∀ x w, 0 < η x w) (x : X) (w : W) :
    0 < c * cardR (ι := ι) * η x w := by
  have h1 : (0:ℝ) < cardR (ι := ι) := by
    rw [cardR]; exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
  exact mul_pos (mul_pos hc h1) (hη x w)

omit [DecidableEq ι] [Fintype X] [Fintype W] [Nonempty ι] in
/-- Character orthogonality makes the sum of folded states diagonal. -/
theorem foldAvg_eq_diagonal (_hc : 0 ≤ c) (hη : ∀ x w, 0 < η x w)
    (hκ : ∀ w v, ∑ d, κ d w v = if w = v then ((Fintype.card ι : ℕ) : ℂ) else 0) :
    (∑ d, foldState (ι := ι) c κ η d)
      = diagonal (fun i : X × W =>
          (c : ℂ) * ((Fintype.card ι : ℕ) : ℂ) * ((η i.1 i.2 : ℝ) : ℂ)) := by
  ext i j
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    have hterm : ∀ d : ι, foldState (ι := ι) c κ η d i i
        = (c : ℂ) * ((η i.1 i.2 : ℝ) : ℂ) * κ d i.2 i.2 := by
      intro d
      simp only [foldState, ite_eq_left trivial,
        Real.sqrt_mul_self (le_of_lt (hη i.1 i.2))]
      ring
    rw [Finset.sum_congr rfl (fun d (_ : d ∈ Finset.univ) => hterm d), ← Finset.mul_sum,
      hκ i.2 i.2, ite_eq_left rfl]
    simp only [ite_eq_left trivial]
    ring
  · rw [ite_eq_right hij]
    by_cases hx : i.1 = j.1
    · have hw : i.2 ≠ j.2 := fun h => hij (Prod.ext hx h)
      have hterm : ∀ d : ι, foldState (ι := ι) c κ η d i j
          = (c : ℂ) * ((Real.sqrt (η i.1 i.2 * η j.1 j.2) : ℝ) : ℂ) * κ d i.2 j.2 := by
        intro d
        simp only [foldState, ite_eq_left hx]
        ring
      rw [Finset.sum_congr rfl (fun d (_ : d ∈ Finset.univ) => hterm d), ← Finset.mul_sum,
        hκ i.2 j.2, ite_eq_right hw, mul_zero]
    · have hterm : ∀ d : ι, foldState (ι := ι) c κ η d i j = 0 := by
        intro d
        simp only [foldState, ite_eq_right hx]
      rw [Finset.sum_congr rfl (fun d (_ : d ∈ Finset.univ) => hterm d)]
      simp

omit [DecidableEq ι] in
/-- The square of the diagonal inverse root has entrywise reciprocal diagonal. -/
theorem foldInv2_sq (hc : 0 < c) (hη : ∀ x w, 0 < η x w) :
    foldInv2 (ι := ι) c η * foldInv2 (ι := ι) c η
      = diagonal (fun i : X × W => (((c * cardR (ι := ι) * η i.1 i.2 : ℝ))⁻¹ : ℂ)) := by
  rw [foldInv2, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact inv_sqrt_sq_c (keypos hc hη i.1 i.2)

omit [DecidableEq ι] in
/-- The positive fiber weights and the common scale cancel in the normalized effect entry. -/
theorem sqrt_inv_key (hc : 0 < c) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (c : ℂ) * ((Real.sqrt (u * v) : ℝ) : ℂ) *
      (((Real.sqrt (c * cardR (ι := ι) * u))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (c * cardR (ι := ι) * v))⁻¹ : ℝ) : ℂ)
      = ((cardR (ι := ι) : ℂ))⁻¹ := by
  have hcu : 0 < c * cardR (ι := ι) * u := by
    have h1 : (0:ℝ) < cardR (ι := ι) := by
      rw [cardR]; exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
    positivity
  have hcv : 0 < c * cardR (ι := ι) * v := by
    have h1 : (0:ℝ) < cardR (ι := ι) := by
      rw [cardR]; exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
    positivity
  have hcD : 0 < c * cardR (ι := ι) := by
    have h1 : (0:ℝ) < cardR (ι := ι) := by
      rw [cardR]; exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
    positivity
  -- √(cDu)·√(cDv) = cD·√(uv)
  have hsqrt : Real.sqrt (c * cardR (ι := ι) * u) * Real.sqrt (c * cardR (ι := ι) * v)
      = c * cardR (ι := ι) * Real.sqrt (u * v) := by
    rw [← Real.sqrt_mul (le_of_lt hcu)]
    have heq : c * cardR (ι := ι) * u * (c * cardR (ι := ι) * v)
        = (c * cardR (ι := ι)) * (c * cardR (ι := ι)) * (u * v) := by ring
    rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (le_of_lt hcD)]
  have hAB : (Real.sqrt (c * cardR (ι := ι) * u))⁻¹ *
      (Real.sqrt (c * cardR (ι := ι) * v))⁻¹
      = (c * cardR (ι := ι) * Real.sqrt (u * v))⁻¹ := by
    rw [← mul_inv, hsqrt]
  have hsuv : 0 < Real.sqrt (u * v) := Real.sqrt_pos.mpr (by positivity)
  have hreal : c * Real.sqrt (u * v) *
      (Real.sqrt (c * cardR (ι := ι) * u))⁻¹ *
      (Real.sqrt (c * cardR (ι := ι) * v))⁻¹ = (cardR (ι := ι))⁻¹ := by
    rw [show c * Real.sqrt (u * v) *
        (Real.sqrt (c * cardR (ι := ι) * u))⁻¹ *
        (Real.sqrt (c * cardR (ι := ι) * v))⁻¹
        = c * Real.sqrt (u * v) *
          ((Real.sqrt (c * cardR (ι := ι) * u))⁻¹ *
           (Real.sqrt (c * cardR (ι := ι) * v))⁻¹) from by ring, hAB]
    field_simp
  calc (c : ℂ) * ((Real.sqrt (u * v) : ℝ) : ℂ) *
      (((Real.sqrt (c * cardR (ι := ι) * u))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (c * cardR (ι := ι) * v))⁻¹ : ℝ) : ℂ)
      = ((c * Real.sqrt (u * v) * (Real.sqrt (c * cardR (ι := ι) * u))⁻¹ *
          (Real.sqrt (c * cardR (ι := ι) * v))⁻¹ : ℝ) : ℂ) := by push_cast; ring
    _ = (((cardR (ι := ι))⁻¹ : ℝ) : ℂ) := by rw [hreal]
    _ = ((cardR (ι := ι) : ℂ))⁻¹ := by
        rw [cardR]; push_cast; ring

/-- The generalized inverse square root of the diagonal folded ensemble. -/
def foldRoot (hc : 0 < c) (hη : ∀ x w, 0 < η x w)
    (hκ : ∀ w v, ∑ d, κ d w v = if w = v then ((Fintype.card ι : ℕ) : ℂ) else 0) :
    PGMRoot (∑ d, foldState (ι := ι) c κ η d) where
  root := foldInv2 (ι := ι) c η
  herm := by
    simp only [foldInv2, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    exact Complex.conj_ofReal _
  ginv_left := by
    have hS := foldAvg_eq_diagonal (le_of_lt hc) hη hκ
    have hr := foldInv2_sq (ι := ι) (c := c) hc hη
    rw [hS, hr, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    have hcast : ((c * cardR (ι := ι) * η i.1 i.2 : ℝ) : ℂ)
        = (c : ℂ) * ((Fintype.card ι : ℕ) : ℂ) * ((η i.1 i.2 : ℝ) : ℂ) := by
      rw [cardR]; push_cast; ring
    have hne : (c : ℂ) * ((Fintype.card ι : ℕ) : ℂ) * ((η i.1 i.2 : ℝ) : ℂ) ≠ 0 := by
      have h1 : (0:ℝ) < cardR (ι := ι) := by
        rw [cardR]; exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · exact Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
      · exact Complex.ofReal_ne_zero.mpr (ne_of_gt h1)
      · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hη i.1 i.2))
    rw [hcast]
    field_simp
  ginv_right := by
    have hS := foldAvg_eq_diagonal (le_of_lt hc) hη hκ
    have hr := foldInv2_sq (ι := ι) (c := c) hc hη
    rw [hS, hr, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    have hcast : ((c * cardR (ι := ι) * η i.1 i.2 : ℝ) : ℂ)
        = (c : ℂ) * ((Fintype.card ι : ℕ) : ℂ) * ((η i.1 i.2 : ℝ) : ℂ) := by
      rw [cardR]; push_cast; ring
    have hne : (c : ℂ) * ((Fintype.card ι : ℕ) : ℂ) * ((η i.1 i.2 : ℝ) : ℂ) ≠ 0 := by
      have h1 : (0:ℝ) < cardR (ι := ι) := by
        rw [cardR]; exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · exact Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
      · exact Complex.ofReal_ne_zero.mpr (ne_of_gt h1)
      · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hη i.1 i.2))
    rw [hcast]
    field_simp
omit [DecidableEq ι] in
/-- The folded measurement effect has the normalized kernel entry on a common outer index. -/
theorem foldEffect_apply (hc : 0 < c) (hη : ∀ x w, 0 < η x w)
    (hκ : ∀ w v, ∑ d, κ d w v = if w = v then ((Fintype.card ι : ℕ) : ℂ) else 0)
    (d : ι) (i j : X × W) :
    pgmEffect (S := ∑ d, foldState (ι := ι) c κ η d) (foldRoot hc hη hκ)
        (foldState (ι := ι) c κ η) d i j
      = if i.1 = j.1 then κ d i.2 j.2 * ((cardR (ι := ι) : ℂ))⁻¹ else 0 := by
  have hroot : (foldRoot hc hη hκ).root = foldInv2 (ι := ι) c η := rfl
  by_cases hx : i.1 = j.1
  · rw [ite_eq_left hx]
    simp only [pgmEffect, hroot, foldInv2, foldState, ite_eq_left hx,
      Matrix.diagonal_mul, Matrix.mul_diagonal]

    have key := sqrt_inv_key (ι := ι) (c := c) hc (hη i.1 i.2) (hη j.1 j.2)
    calc (((Real.sqrt (c * cardR (ι := ι) * η i.1 i.2))⁻¹ : ℝ) : ℂ) *
          ((c : ℂ) * κ d i.2 j.2 * ((Real.sqrt (η i.1 i.2 * η j.1 j.2) : ℝ) : ℂ)) *
          (((Real.sqrt (c * cardR (ι := ι) * η j.1 j.2))⁻¹ : ℝ) : ℂ)
        = κ d i.2 j.2 * ((c : ℂ) * ((Real.sqrt (η i.1 i.2 * η j.1 j.2) : ℝ) : ℂ) *
            (((Real.sqrt (c * cardR (ι := ι) * η i.1 i.2))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (c * cardR (ι := ι) * η j.1 j.2))⁻¹ : ℝ) : ℂ)) := by ring
      _ = κ d i.2 j.2 * ((cardR (ι := ι) : ℂ))⁻¹ := by rw [key]
  · rw [ite_eq_right hx]
    simp only [pgmEffect, hroot, foldInv2, foldState, ite_eq_right hx, Matrix.diagonal_mul,
      Matrix.mul_diagonal, mul_zero, zero_mul]

omit [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] [Nonempty ι] in
/-- Write the contribution to folded success as the stated matrix trace. -/
theorem foldTerm_eq (_hc : 0 < c) (hη : ∀ x w, 0 < η x w) (d : ι)
    (hκ1 : ∀ w v, κ d w v * κ d v w = 1) (x : X) (w v : W) :
    (κ d w v * ((cardR (ι := ι) : ℂ))⁻¹) *
        ((c : ℂ) * κ d v w * ((Real.sqrt (η x w * η x v) : ℝ) : ℂ))
      = ((c / cardR (ι := ι) : ℝ) : ℂ) *
        (((Real.sqrt (η x w) * Real.sqrt (η x v) : ℝ)) : ℂ) := by
  have hsq : ((Real.sqrt (η x w * η x v) : ℝ) : ℂ)
      = ((Real.sqrt (η x w) : ℝ) : ℂ) * ((Real.sqrt (η x v) : ℝ) : ℂ) := by
    rw [Real.sqrt_mul (le_of_lt (hη x w))]
    push_cast
    ring
  rw [hsq]
  calc (κ d w v * ((cardR (ι := ι) : ℂ))⁻¹) *
        ((c : ℂ) * κ d v w * (((Real.sqrt (η x w) : ℝ) : ℂ) * ((Real.sqrt (η x v) : ℝ) : ℂ)))
      = ((c : ℂ) * ((cardR (ι := ι) : ℂ))⁻¹) * (κ d w v * κ d v w) *
        (((Real.sqrt (η x w) : ℝ) : ℂ) * ((Real.sqrt (η x v) : ℝ) : ℂ)) := by ring
    _ = ((c : ℂ) * ((cardR (ι := ι) : ℂ))⁻¹) * 1 *
        (((Real.sqrt (η x w) : ℝ) : ℂ) * ((Real.sqrt (η x v) : ℝ) : ℂ)) := by rw [hκ1]
    _ = ((c / cardR (ι := ι) : ℝ) : ℂ) *
        (((Real.sqrt (η x w) * Real.sqrt (η x v) : ℝ)) : ℂ) := by
        rw [div_eq_mul_inv]
        push_cast
        ring

end Folded

end Qatlib.Concepts.SemidirectHSP.PgmSupport
