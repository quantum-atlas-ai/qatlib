/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.EntropyDefect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Absolute free energy at finite size

Equations (29) and (38) of arXiv:quant-ph/0201031v1 fix the unnormalized
weights. This determines the additive constant in the free energy.
We keep both the integer cost correction and the logarithmic layer error.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Multiplicity

open Real
variable {n w : ℕ} {a τ : ℝ}

/-- The absolute free energy at a layer of energy h. -/
def level (n w : ℕ) (τ h : ℝ) := h - τ * log (Nat.choose n w)

/-- The original multiplicity and Boltzmann factor determine this
normalization for every physical layer. -/
theorem level_eq (hw : w ≤ n) (hτ : 0 < τ) (h : ℝ) :
    exp (-(level n w τ h)/τ) = (Nat.choose n w : ℝ) * exp (-h/τ) := by
  have hc := Nat.choose_pos hw
  have he : -(level n w τ h)/τ = log (Nat.choose n w) + (-h/τ) := by
    unfold level
    field_simp
    ring
  rw [he,exp_add,exp_log (by positivity)]

/-- The exact lower-order terms discarded by the cubic leading cost. -/
def correction (q n w : ℕ) : ℝ :=
  ((q:ℝ)+1)/2 * w * ((n:ℝ)-w) + (w:ℝ)^2/2 - (w:ℝ)/3

/-- Finite version of Eq. (14) for the original polynomial. -/
theorem scaled_identity (q : ℕ) (hn : 0 < n) (w : ℕ) :
    cost13 q n w = scaledCost (gSym q) n w - correction q n w := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  unfold cost13 scaledCost gSym correction
  field_simp
  ring

/-- The cubic energy approximation does have a uniform quadratic
remainder, with an explicit coefficient. -/
theorem correction_bounds (q : ℕ) (hw : w ≤ n) :
    correction q n w ∈ Set.Icc (0:ℝ) (((q:ℝ)+2)/2 * (n:ℝ)^2) := by
  have hh : (w:ℝ) ≤ n := by exact_mod_cast hw
  have hd : 0 ≤ (n:ℝ)-w := sub_nonneg.mpr hh
  have hs : (w:ℝ)^2 ≤ (n:ℝ)^2 := by gcongr
  unfold correction
  constructor
  · rcases Nat.eq_zero_or_pos w with e|h
    · simp [e]
    have h₁ : (1:ℝ) ≤ w := by exact_mod_cast Nat.succ_le_of_lt h
    have hp : 0 ≤ ((q:ℝ)+1)/2 * w * ((n:ℝ)-w) := by positivity
    nlinarith [sq_nonneg ((w:ℝ)-1)]
  · have hp : (w:ℝ) * ((n:ℝ)-w) ≤ (n:ℝ)^2 := by
      rw [sq]
      exact mul_le_mul hh (sub_le_self _ (by positivity)) hd (by positivity)
    linarith [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ ((q:ℝ)+1)/2),
      Nat.cast_nonneg (α := ℝ) w]

/-- Difference between the absolute finite-size energy of Eq. (29)
and the scaled expression in Eq. (30). -/
def symmetricError (q n w : ℕ) (a : ℝ) :=
  level n w (a*n^2/8) (cost13 q n w) -
    ((n:ℝ)/2)^3 * freeEnergySym q a ((w:ℝ)/n)

/-- Both sources of the finite-size difference in Eq. (30). -/
theorem symmetric_exact (q : ℕ) (hn : 0 < n) (w : ℕ) (a : ℝ) :
    symmetricError q n w a =
      a * (n:ℝ)^2 / 8 * defect n w - correction q n w := by
  rw [symmetricError,level,scaled_identity q hn,freeEnergySym_eq,defect,scaledCost]
  ring

/-- Difference between the exact layer energy of Eq. (38) and
the printed leading term in Eq. (39) for either value of the root. -/
def bushError (n w : ℕ) (τ : ℝ) (b : Bool) :=
  let u := (w:ℝ)/n
  level n w τ (bushCost n b w) -
    n * (if b then bushFreeEnergy1 τ u else bushFreeEnergy0 τ u)

/-- In the off branch the unit energy penalty must be added to the
logarithmic error. In the on branch only the latter remains. -/
theorem bush_exact (hn : 0 < n) (w : ℕ) (τ : ℝ) (b : Bool) :
    bushError n w τ b = (if b then 0 else 1) + τ * defect n w := by
  have he (u : ℝ) : bushFreeEnergy0 τ u = -(τ * binEntropy u) := by
    change τ * entropyTerm u = _
    rw [entropyTerm_eq_neg_binEntropy,mul_neg]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  cases b <;> simp only [bushError,level,bushCost_true,bushCost_false,bushFreeEnergy1,
    he,defect,Bool.false_eq_true,ite_false,ite_true] <;> field_simp <;> ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Multiplicity
