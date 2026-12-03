/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.GenHidShift05.ShiftPgm.FourierDensity

@[expose] public section

/-!
# Matrix-sum solution blocks for the generalized hidden shift

The matrix-sum ket is supported at one frequency vector and one dot-product
value. The square-root weights in [ChildsVanDam2007HiddenShift], Eq. (9),
cancel the normalization of the nonempty solution fibres.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace Qatlib.Papers.GenHidShift05.ShiftPgm.SolutionBlocks

open OraclePreparation (Address)
open FourierDensity (fourierCopies fourierCopies_apply)
open Qatlib.Foundations.PureStateMath (QState Normalized)
open Qatlib.Papers.GenHidShift05.MainResults (boxDot solCount card_fiber_eq_sum_indicator)

variable {M N k : ℕ} [NeZero N]

/-- Equation (7) on the Fourier basis, with the zero ket on empty solution sets. -/
def solutionKet (x : Fin k → ZMod N) (w : ZMod N) : QState (Fin k → Address M N) :=
  fun p => if (fun i => (p i).2) = x ∧ boxDot N M k x (fun i => (p i).1) = w then
    (Real.sqrt (solCount N M k x w : ℝ) : ℂ)⁻¹ else 0

/-- The sqrt count is the exact weight carried by this solution ket in Eq. (9). -/
def weightedSolution (x : Fin k → ZMod N) (w : ZMod N) :
    QState (Fin k → Address M N) :=
  fun p => (Real.sqrt (solCount N M k x w : ℝ) : ℂ) * solutionKet x w p

omit [NeZero N] in
/-- Supporting an address exhibits a solution and therefore a positive count. -/
theorem solCount_pos_of_point (x : Fin k → ZMod N) (w : ZMod N)
    (b : Fin k → Fin M) (hb : boxDot N M k x b = w) : 0 < solCount N M k x w := by
  exact Nat.card_pos_iff.mpr ⟨⟨⟨b, hb⟩⟩, inferInstance⟩

/-- The box-register ket appearing in Eq. (7), before embedding it at frequency `x`. -/
def solutionVector (x : Fin k → ZMod N) (w : ZMod N) : QState (Fin k → Fin M) :=
  fun b => if boxDot N M k x b = w then
    (Real.sqrt (solCount N M k x w : ℝ) : ℂ)⁻¹ else 0

omit [NeZero N] in
/-- The vector within a nonempty solution fibre has unit norm. -/
theorem solutionVector_normalized (x : Fin k → ZMod N) (w : ZMod N)
    (h : 0 < solCount N M k x w) : Normalized (solutionVector (M := M) x w) := by
  have hcount : (∑ b : Fin k → Fin M, if boxDot N M k x b = w then (1 : ℝ) else 0) =
      (solCount N M k x w : ℝ) := by
    exact_mod_cast (card_fiber_eq_sum_indicator (boxDot N M k x) w).symm
  let a : ℂ := (Real.sqrt (solCount N M k x w : ℝ) : ℂ)⁻¹
  have ha : ‖a‖ ^ 2 = (solCount N M k x w : ℝ)⁻¹ := by
    simp only [a, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  unfold Normalized
  calc
    _ = (∑ b : Fin k → Fin M, if boxDot N M k x b = w then (1 : ℝ) else 0) * ‖a‖ ^ 2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : boxDot N M k x b = w <;> simp [solutionVector, hb, a]
    _ = 1 := by
      rw [hcount, ha, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt h))]

omit [NeZero N] in
/-- An empty solution fibre has exactly the zero vector, as specified in the preprint. -/
theorem solutionVector_eq_zero (x : Fin k → ZMod N) (w : ZMod N)
    (h : solCount N M k x w = 0) : solutionVector (M := M) x w = 0 := by
  funext b
  have hb : boxDot N M k x b ≠ w := fun he => by
    have hpos := solCount_pos_of_point x w b he
    omega
  simp [solutionVector, hb]

omit [NeZero N] in
/-- The solution ket at the right frequency uses the box-register vector unchanged. -/
theorem solutionKet_same_frequency (x : Fin k → ZMod N) (w : ZMod N) (b : Fin k → Fin M) :
    solutionKet x w (fun i => (b i, x i)) = solutionVector x w b := by
  simp [solutionKet, solutionVector]

omit [NeZero N] in
/-- The weighted state evaluates to one precisely on its joint frequency and solution fibre. -/
theorem weightedSolution_apply (x : Fin k → ZMod N) (w : ZMod N) (p : Fin k → Address M N) :
    weightedSolution x w p =
      if (fun i => (p i).2) = x ∧ boxDot N M k x (fun i => (p i).1) = w then 1 else 0 := by
  unfold weightedSolution solutionKet
  by_cases h : (fun i => (p i).2) = x ∧ boxDot N M k x (fun i => (p i).1) = w
  · simp only [ite_eq_left h]
    have hpos := solCount_pos_of_point x w (fun i => (p i).1) h.2
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hpos)))
  · simp only [ite_eq_right h, mul_zero]

/-- The matrix in Eq. (9). Each pair of solution kets is weighted by the corresponding
square-root counts, with the phase of the difference of the fibre values. -/
def solutionExpansion (s : ZMod N) : Matrix (Fin k → Address M N) (Fin k → Address M N) ℂ :=
  (((M : ℂ) * N) ^ k)⁻¹ • ∑ x : Fin k → ZMod N, ∑ w : ZMod N, ∑ v : ZMod N,
    ZMod.stdAddChar (s * (w - v)) •
      Matrix.vecMulVec (weightedSolution x w) (fun q => (starRingEnd ℂ) (weightedSolution x v q))

/-- Eq. (9) evaluated at two addresses keeps only their common frequency and the two
dot-product labels occurring at those addresses. -/
theorem solutionExpansion_apply (s : ZMod N) (p q : Fin k → Address M N) :
    solutionExpansion s p q =
      if (fun i => (p i).2) = (fun i => (q i).2) then
        (((M : ℂ) * N) ^ k)⁻¹ *
          ZMod.stdAddChar (s * (boxDot N M k (fun i => (p i).2) (fun i => (p i).1) -
            boxDot N M k (fun i => (q i).2) (fun i => (q i).1))) else 0 := by
  let xp := fun i => (p i).2
  let xq := fun i => (q i).2
  let bp := fun i => (p i).1
  let bq := fun i => (q i).1
  simp only [solutionExpansion, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Matrix.vecMulVec_apply]
  change (((M : ℂ) * N) ^ k)⁻¹ * (∑ x, ∑ w, ∑ v, _ *
    (weightedSolution x w p * (starRingEnd ℂ) (weightedSolution x v q))) = _
  have hnon (x : Fin k → ZMod N) (w v : ZMod N) (hx : ¬ (xp = x ∧ xq = x)) :
      weightedSolution x w p * (starRingEnd ℂ) (weightedSolution x v q) = 0 := by
    by_cases hp : xp = x
    · have hq : xq ≠ x := fun eq => hx ⟨hp, eq⟩
      rw [weightedSolution_apply (p := q), ite_eq_right (fun h => hq h.1), map_zero, mul_zero]
    · rw [weightedSolution_apply (p := p), ite_eq_right (fun h => hp h.1), zero_mul]
  by_cases hx : xp = xq
  · rw [ite_eq_left hx, Finset.sum_eq_single xp]
    · have hterm (w v : ZMod N) :
          weightedSolution xp w p * (starRingEnd ℂ) (weightedSolution xp v q) =
            if boxDot N M k xp bp = w ∧ boxDot N M k xp bq = v then 1 else 0 := by
        rw [weightedSolution_apply, weightedSolution_apply]
        change (if xp = xp ∧ boxDot N M k xp bp = w then 1 else 0) *
          (starRingEnd ℂ) (if xq = xp ∧ boxDot N M k xp bq = v then 1 else 0) = _
        by_cases hw : boxDot N M k xp bp = w <;> by_cases hv : boxDot N M k xp bq = v <;>
          simp [hx.symm, hw, hv]
      simp_rw [hterm]
      simp only [ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, Finset.sum_const_zero]
      change (((M : ℂ) * N) ^ k)⁻¹ *
          ZMod.stdAddChar (s * (boxDot N M k xp bp - boxDot N M k xp bq)) =
        (((M : ℂ) * N) ^ k)⁻¹ * ZMod.stdAddChar (s * (boxDot N M k xp bp - boxDot N M k xq bq))
      rw [hx]
    · intro x _ hx'
      simp only [hnon x _ _ (fun h => hx' h.1.symm), mul_zero, Finset.sum_const_zero]
    · simp
  · rw [ite_eq_right hx]
    have hzero (x : Fin k → ZMod N) (w v : ZMod N) :
        weightedSolution x w p * (starRingEnd ℂ) (weightedSolution x v q) = 0 :=
      hnon x w v (fun h => hx (h.1.trans h.2.symm))
    simp only [hzero, mul_zero, Finset.sum_const_zero]

/-- Equation (9) is the actual Fourier-conjugated density operator of the queried copies. -/
theorem fourierCopies_eq_solutionExpansion {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A]
    [NeZero M] (s : ZMod N) (f : Address M N → A)
    (step : ∀ (b : ℕ) (hb : b + 1 < M) (x : ZMod N),
      f (⟨b, by omega⟩, x) = f (⟨b + 1, hb⟩, x + s))
    (inj : Function.Injective (fun x => f (⟨0, NeZero.pos M⟩, x))) :
    fourierCopies f k = solutionExpansion s := by
  ext p q
  rw [fourierCopies_apply s f step inj, solutionExpansion_apply]

end Qatlib.Papers.GenHidShift05.ShiftPgm.SolutionBlocks
