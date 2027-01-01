/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ReturnMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The normalized walk symbol and its even moments

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

open MeasureTheory

/-- The mean cosine X, so the kinetic dispersion is 2d(1−X). -/
def walkSymbol (z : Torus d) : ℝ := axisSum univ z / (2*d)

/-- The square of the normalized characteristic function. -/
def walkSquare (z : Torus d) : ℝ := walkSymbol z ^ 2

/-- The kth moment of the squared symbol. -/
def returnMoment (d k : ℕ) : ℝ := ∫ z : Torus d, walkSquare z ^ k ∂angular d

/-- Continuity of the normalized characteristic function. -/
theorem walkSymbol_continuous (d : ℕ) : Continuous (walkSymbol (d:=d)) :=
  (axisSum_continuous _).div_const _

/-- Continuity of its square. -/
theorem walkSquare_continuous (d : ℕ) : Continuous (walkSquare (d:=d)) :=
  (walkSymbol_continuous d).pow 2

/-- The 2k-step return probability is the angular mean of X^(2k). -/
theorem returnMoment_exact (d k : ℕ) :
    returnMoment d k = returnWays d k / ((2:ℝ)*d)^(2*k) := by
  have he := returnWays_integral (d:=d) univ k
  rw [card_univ,Fintype.card_fin] at he
  simp only [returnMoment,walkSquare,walkSymbol,← pow_mul,div_pow,integral_div,he]

/-- Every even moment is nonnegative. -/
theorem returnMoment_nonneg (d k : ℕ) : 0 ≤ returnMoment d k := by
  rw [returnMoment_exact]
  positivity

/-- A simultaneous half turn reverses the symbol. -/
theorem walkSymbol_flip (z : Torus d) : walkSymbol ((-1 : Torus d) * z) = -walkSymbol z := by
  simp [walkSymbol,axisSum,cosinePair,Finset.sum_neg_distrib,neg_div]

variable [NeZero d]

/-- Physical dispersion in terms of the normalized walk symbol. -/
theorem walk_dispersion (z : Torus d) : band z = 2*d * (1-walkSymbol z) := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  rw [walkSymbol,mul_sub,mul_div_cancel₀ _ (by positivity),mul_one]
  unfold band axisSum cosinePair
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  ring

/-- The normalized symbol belongs to the interval from minus one to one. -/
theorem walkSymbol_range (z : Torus d) : |walkSymbol z| ≤ 1 := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  obtain ⟨hl,hu⟩ := band_range z
  rw [walk_dispersion] at hl hu
  rw [abs_le]
  constructor <;> nlinarith

/-- The squared symbol belongs to the unit interval. -/
theorem walkSquare_range (z : Torus d) : 0 ≤ walkSquare z ∧ walkSquare z ≤ 1 :=
  ⟨sq_nonneg _,by rw [walkSquare,← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (walkSymbol_range z)⟩

/-- The return moments decrease with the number of step pairs. -/
theorem returnMoment_antitone (d : ℕ) [NeZero d] : Antitone (returnMoment d) := by
  intro k l h
  have hi (j : ℕ) : Integrable (fun z => walkSquare z ^ j) (angular d) :=
    angular_integrable ((walkSquare_continuous d).pow j)
  exact integral_mono (hi l) (hi k) fun z =>
    pow_le_pow_of_le_one (walkSquare_range z).1 (walkSquare_range z).2 h

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
