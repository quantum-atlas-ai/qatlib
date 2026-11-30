/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpinFreeSim13.GroupFourier.CyclicReadout
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prescribed-ray completion for the phase-deformed Fourier anchor

[Sun, *Mutually unbiased bases: common states, completion, and extension
obstructions*, arXiv:2610.12180v1, Theorem 6.1](https://arxiv.org/html/2610.12180v1#S6).
We index the two-coordinate blocks by `ZMod m` and use the primitive additive
character with the positive Fourier exponent. The two orbit families are
assembled in the interleaved column order of Eq. (6.2).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Matrix
open Qatlib.Papers.SpinFreeSim13.GroupFourier

namespace Qatlib.Papers.MUBCompletion26.Completion

noncomputable section

/-- Interleaved cyclic-block and binary coordinates. -/
abbrev BlockCoordinate (m : ℕ) := ZMod m × Bool

variable {m : ℕ} [NeZero m]

/-- The Euclidean overlap of two amplitude functions. -/
def blockOverlap (x y : BlockCoordinate m → ℂ) : ℂ :=
  ∑ p, star (x p) * y p

/-- Squared modulus of each entry of a flat unit vector. -/
def flatMass (m : ℕ) : ℝ := (2 * (m : ℝ))⁻¹

/-- The real normalization in Eq. (6.1), embedded into the complex numbers. -/
def phaseScale (m : ℕ) : ℂ := ((Real.sqrt (2 * (m : ℝ)) : ℂ))⁻¹

/-- A column of the paper's phase-deformed Fourier matrix. -/
def phaseColumn (η : ZMod m → ℂ) (q p : BlockCoordinate m) : ℂ :=
  phaseScale m * char q.1 p.1 * (if p.2 && q.2 then -1 else 1) *
    (if q.2 then star (η p.1) else 1)

/-- The anchor matrix `K_η` in Eq. (6.1). -/
def phaseAnchor (η : ZMod m → ℂ) : Matrix (BlockCoordinate m) (BlockCoordinate m) ℂ :=
  fun p q => phaseColumn η q p

/-- The clock power `D^r` on the two-coordinate blocks. -/
def clockPower (r : ZMod m) (x : BlockCoordinate m → ℂ) (p : BlockCoordinate m) : ℂ :=
  char r p.1 * x p

/-- The blockwise skew antiunitary `J_η` in Eq. (6.1). -/
def skewPhase (η : ZMod m → ℂ) (x : BlockCoordinate m → ℂ) :
    BlockCoordinate m → ℂ
  | (j, false) => star (η j) * star (x (j, true))
  | (j, true) => -(star (η j) * star (x (j, false)))

/-- The completion matrix containing the clock orbits of `g` and `J_η g`. -/
def phaseCompletion (η : ZMod m → ℂ) (g : BlockCoordinate m → ℂ) :
    Matrix (BlockCoordinate m) (BlockCoordinate m) ℂ :=
  fun p q => clockPower q.1 (if q.2 then skewPhase η g else g) p

private def pairOverlap (x y : BlockCoordinate m → ℂ) (j : ZMod m) : ℂ :=
  star (x (j, true)) * y (j, true) + star (x (j, false)) * y (j, false)

private theorem overlap_blocks (x y : BlockCoordinate m → ℂ) :
    blockOverlap x y = ∑ j : ZMod m, pairOverlap x y j := by
  simp only [blockOverlap, Fintype.sum_prod_type, Fintype.sum_bool, pairOverlap]

private theorem phase_mul_star (z : ℂ) : z * star z = (Complex.normSq z : ℂ) :=
  Complex.mul_conj z

private theorem star_mul_phase (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, phase_mul_star]

private theorem normSq_star (z : ℂ) : Complex.normSq (star z) = Complex.normSq z :=
  Complex.normSq_conj z

private theorem char_normSq (r j : ZMod m) : Complex.normSq (char r j) = 1 := by
  simp [Complex.normSq_eq_norm_sq, norm_char]

private theorem char_zero_left (j : ZMod m) : char 0 j = 1 := by
  simp [char]

private theorem char_add_left (r s j : ZMod m) :
    char (r + s) j = char r j * char s j := by
  unfold char
  rw [add_mul, AddChar.map_add_eq_mul]

private theorem star_char_left (r j : ZMod m) : star (char r j) = char (-r) j := by
  rw [star_char]
  simp [char, mul_neg, neg_mul]

/-- The normalization produces the squared moduli of all flat entries. -/
theorem phaseScale_normSq (m : ℕ) : Complex.normSq (phaseScale m) = flatMass m := by
  rw [phaseScale, Complex.normSq_inv, Complex.normSq_ofReal,
    Real.mul_self_sqrt (by positivity)]
  rfl

/-- This normalization is real. -/
theorem phaseScale_star (m : ℕ) : star (phaseScale m) = phaseScale m := by
  simp [phaseScale]

private theorem phaseColumn_flat (η : ZMod m → ℂ)
    (hη : ∀ j, Complex.normSq (η j) = 1) (q p : BlockCoordinate m) :
    Complex.normSq (phaseColumn η q p) = flatMass m := by
  obtain ⟨j, b⟩ := p
  obtain ⟨r, a⟩ := q
  cases a <;> cases b <;>
    simp [phaseColumn, Complex.normSq_mul, phaseScale_normSq, char_normSq, hη]

omit [NeZero m] in
private theorem skew_flat (η : ZMod m → ℂ) (hη : ∀ j, Complex.normSq (η j) = 1)
    {x : BlockCoordinate m → ℂ} (hx : ∀ p, Complex.normSq (x p) = flatMass m)
    (p : BlockCoordinate m) : Complex.normSq (skewPhase η x p) = flatMass m := by
  obtain ⟨j, a⟩ := p
  cases a <;> simp [skewPhase, Complex.normSq_mul, hη, hx]

private theorem clock_flat (r : ZMod m) {x : BlockCoordinate m → ℂ}
    (hx : ∀ p, Complex.normSq (x p) = flatMass m) (p : BlockCoordinate m) :
    Complex.normSq (clockPower r x p) = flatMass m := by
  simp [clockPower, Complex.normSq_mul, char_normSq, hx]

private theorem overlap_clock (r s : ZMod m) (x y : BlockCoordinate m → ℂ) :
    blockOverlap (clockPower r x) (clockPower s y) =
      ∑ j : ZMod m, char (s - r) j * pairOverlap x y j := by
  rw [overlap_blocks]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = (star (char r j) * char s j) * pairOverlap x y j := by
      simp only [pairOverlap, clockPower, star_mul]
      ring
    _ = _ := by rw [star_char, char_mul_char_neg]

private theorem overlap_clock_same (r : ZMod m) (x y : BlockCoordinate m → ℂ) :
    blockOverlap (clockPower r x) (clockPower r y) = blockOverlap x y := by
  rw [overlap_clock, overlap_blocks, sub_self]
  simp only [char_zero_left, one_mul]

private theorem overlap_skew (η : ZMod m → ℂ) (hη : ∀ j, Complex.normSq (η j) = 1)
    (x y : BlockCoordinate m → ℂ) :
    blockOverlap (skewPhase η x) (skewPhase η y) = star (blockOverlap x y) := by
  rw [overlap_blocks, overlap_blocks, star_sum]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = (η j * star (η j)) * star (pairOverlap x y j) := by
      simp only [pairOverlap, skewPhase, star_add, star_mul, star_neg, star_star]
      ring
    _ = _ := by rw [phase_mul_star, hη, Complex.ofReal_one, one_mul]

private theorem overlap_neg_left (x y : BlockCoordinate m → ℂ) :
    blockOverlap (-x) y = -blockOverlap x y := by
  unfold blockOverlap
  simp only [Pi.neg_apply, star_neg, neg_mul, Finset.sum_neg_distrib]

private theorem pairOverlap_flat (x : BlockCoordinate m → ℂ)
    (hx : ∀ p, Complex.normSq (x p) = flatMass m) (j : ZMod m) :
    pairOverlap x x j = (m : ℂ)⁻¹ := by
  simp only [pairOverlap, star_mul_phase, hx, flatMass]
  push_cast
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  field_simp
  ring

omit [NeZero m] in
private theorem pairOverlap_skew_left (η : ZMod m → ℂ)
    (x : BlockCoordinate m → ℂ) (j : ZMod m) :
    pairOverlap (skewPhase η x) x j = 0 := by
  simp only [pairOverlap, skewPhase, star_mul, star_neg, star_star]
  ring

omit [NeZero m] in
private theorem pairOverlap_skew_right (η : ZMod m → ℂ)
    (x : BlockCoordinate m → ℂ) (j : ZMod m) :
    pairOverlap x (skewPhase η x) j = 0 := by
  simp only [pairOverlap, skewPhase]
  ring

private theorem overlap_clock_flat (x : BlockCoordinate m → ℂ)
    (hx : ∀ p, Complex.normSq (x p) = flatMass m) (r s : ZMod m) :
    blockOverlap (clockPower r x) (clockPower s x) = if r = s then 1 else 0 := by
  rw [overlap_clock]
  simp_rw [pairOverlap_flat x hx, ← Finset.sum_mul, sum_char, sub_eq_zero]
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  by_cases h : r = s <;> simp [h, eq_comm, hm]

/-- Native flatness makes the two clock orbits an orthonormal set of `2m`
columns. The mixed Gram entries vanish separately in each block. -/
theorem phaseCompletion_gram (η : ZMod m → ℂ) (hη : ∀ j, Complex.normSq (η j) = 1)
    (g : BlockCoordinate m → ℂ) (hg : ∀ p, Complex.normSq (g p) = flatMass m) :
    (phaseCompletion η g)ᴴ * phaseCompletion η g = 1 := by
  ext ⟨r, a⟩ ⟨s, b⟩
  change blockOverlap (clockPower r (if a then skewPhase η g else g))
    (clockPower s (if b then skewPhase η g else g)) = _
  rw [Matrix.one_apply]
  cases a <;> cases b
  · simpa using overlap_clock_flat g hg r s
  · simp [overlap_clock, pairOverlap_skew_right]
  · simp [overlap_clock, pairOverlap_skew_left]
  · simpa using overlap_clock_flat (skewPhase η g) (skew_flat η hη hg) r s

private theorem clock_phaseColumn (η : ZMod m → ℂ) (r l : ZMod m) (b : Bool) :
    clockPower r (phaseColumn η (l, b)) = phaseColumn η (r + l, b) := by
  funext ⟨j, a⟩
  simp only [clockPower, phaseColumn, char_add_left]
  ring

private theorem skew_phaseColumn_false (η : ZMod m → ℂ) (l : ZMod m) :
    skewPhase η (phaseColumn η (l, false)) = phaseColumn η (-l, true) := by
  funext ⟨j, a⟩
  cases a <;>
    simp [skewPhase, phaseColumn, star_mul, phaseScale_star, star_char_left] <;>
    ring

private theorem skew_phaseColumn_true (η : ZMod m → ℂ)
    (hη : ∀ j, Complex.normSq (η j) = 1) (l : ZMod m) :
    skewPhase η (phaseColumn η (l, true)) = -phaseColumn η (-l, false) := by
  funext ⟨j, a⟩
  have hphase : star (η j) * η j = 1 := by rw [star_mul_phase, hη, Complex.ofReal_one]
  cases a <;>
    simp [skewPhase, phaseColumn, star_mul, phaseScale_star, star_char_left] <;>
    calc
      _ = (phaseScale m * char (-l) j) * (star (η j) * η j) := by
        simp only [starRingEnd_apply]
        ring
      _ = _ := by rw [hphase, mul_one]

private theorem clock_preserves_anchor (η : ZMod m → ℂ) {x : BlockCoordinate m → ℂ}
    (hx : ∀ q, Complex.normSq (blockOverlap (phaseColumn η q) x) = flatMass m)
    (r : ZMod m) (q : BlockCoordinate m) :
    Complex.normSq (blockOverlap (phaseColumn η q) (clockPower r x)) = flatMass m := by
  obtain ⟨l, b⟩ := q
  have hcol : clockPower r (phaseColumn η (l - r, b)) = phaseColumn η (l, b) := by
    rw [clock_phaseColumn, add_comm r, sub_add_cancel]
  rw [← hcol, overlap_clock_same]
  exact hx _

private theorem skew_preserves_anchor (η : ZMod m → ℂ) (hη : ∀ j, Complex.normSq (η j) = 1)
    {x : BlockCoordinate m → ℂ}
    (hx : ∀ q, Complex.normSq (blockOverlap (phaseColumn η q) x) = flatMass m)
    (q : BlockCoordinate m) :
    Complex.normSq (blockOverlap (phaseColumn η q) (skewPhase η x)) = flatMass m := by
  obtain ⟨l, b⟩ := q
  cases b
  · have hcol : phaseColumn η (l, false) = -skewPhase η (phaseColumn η (-l, true)) := by
      rw [skew_phaseColumn_true η hη, neg_neg, neg_neg]
    rw [hcol, overlap_neg_left, Complex.normSq_neg, overlap_skew η hη, normSq_star]
    exact hx _
  · have hcol : phaseColumn η (l, true) = skewPhase η (phaseColumn η (-l, false)) := by
      rw [skew_phaseColumn_false, neg_neg]
    rw [hcol, overlap_skew η hη, normSq_star]
    exact hx _

private theorem phaseAnchor_gram (η : ZMod m → ℂ) (hη : ∀ j, Complex.normSq (η j) = 1) :
    (phaseAnchor η)ᴴ * phaseAnchor η = 1 := by
  have heq : phaseAnchor η = phaseCompletion η (phaseColumn η (0, false)) := by
    ext p ⟨r, a⟩
    change phaseColumn η (r, a) p =
      clockPower r (if a then skewPhase η (phaseColumn η (0, false))
        else phaseColumn η (0, false)) p
    cases a <;>
      simp [skew_phaseColumn_false, clock_phaseColumn]
  rw [heq]
  exact phaseCompletion_gram η hη _ (phaseColumn_flat η hη _)

/-- Theorem 6.1. The explicit orbit construction includes the prescribed column
and gives a common-unbiased orthonormal basis for every positive block count
and every choice of unit phases. -/
theorem theorem6_1_prescribed_completion (η : ZMod m → ℂ)
    (hη : ∀ j, Complex.normSq (η j) = 1) (g : BlockCoordinate m → ℂ)
    (hflat : ∀ p, Complex.normSq (g p) = flatMass m)
    (hanchor : ∀ q, Complex.normSq (blockOverlap (phaseColumn η q) g) = flatMass m) :
    (phaseAnchor η)ᴴ * phaseAnchor η = 1 ∧
      (∀ p q, Complex.normSq (phaseAnchor η p q) = flatMass m) ∧
      (phaseCompletion η g)ᴴ * phaseCompletion η g = 1 ∧
      (∀ p, phaseCompletion η g p (0, false) = g p) ∧
      (∀ p q, Complex.normSq (phaseCompletion η g p q) = flatMass m) ∧
      (∀ q t, Complex.normSq (blockOverlap (phaseColumn η q)
        (fun p => phaseCompletion η g p t)) = flatMass m) := by
  refine ⟨phaseAnchor_gram η hη, fun p q => phaseColumn_flat η hη q p,
    phaseCompletion_gram η hη g hflat, ?_, ?_, ?_⟩
  · intro p
    simp [phaseCompletion, clockPower, char_zero_left]
  · intro p q
    apply clock_flat
    cases q.2
    · exact hflat
    · exact skew_flat η hη hflat
  · intro q t
    apply clock_preserves_anchor
    cases t.2
    · exact hanchor
    · exact skew_preserves_anchor η hη hanchor

end
end Qatlib.Papers.MUBCompletion26.Completion
