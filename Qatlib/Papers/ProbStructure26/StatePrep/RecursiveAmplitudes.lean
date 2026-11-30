/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Qatlib.Papers.ProbStructure26.StatePrep.LocalUpdate

/-!
# Recursive split amplitudes

The probability calculation in [Jiang2026ProblemStructure], Theorem 1 and
Supplementary Section II, describes feasible states as a disjoint union of
products. An ordered sweep uses the real two-level rotation
`Qatlib.Papers.ProbStructure26.StatePrep.pairEvolve` to route the residual
amplitude to successive interface labels. We model the resulting recursive
state on the finite type of feasible outcomes.

Each split law must be normalized and nonnegative. A zero residual mass gives
a zero input to the remaining rotations. Mapping the product components to
physical bit strings, synthesizing their controls, and bounding the depth and
size of the resulting circuit require additional hypotheses.

[arXiv](https://arxiv.org/abs/2609.40105v1)
-/

@[expose] public section

noncomputable section

namespace Qatlib.Papers.ProbStructure26.StatePrep

open Qatlib.Papers.ProbStructure26.StatePrep (pairEvolve)

/-- The residual-mass rotation on an incoming amplitude and an empty next label.
The angle is zero when both masses vanish. -/
def splitRotation (mass tail carry : ℝ) : ℝ × ℝ :=
  pairEvolve (Real.arcsin (Real.sqrt (tail / (mass + tail)))) (carry, 0)

/-- The residual-mass rotation deposits the square root of the current mass
and carries the square root of the remaining mass, including on a zero tail. -/
theorem split_rotation_sqrt {mass tail : ℝ} (hm : 0 ≤ mass) (ht : 0 ≤ tail) :
    splitRotation mass tail (Real.sqrt (mass + tail)) =
      (Real.sqrt mass, Real.sqrt tail) := by
  rcases (add_nonneg hm ht).eq_or_lt with hzero | hpos
  · have hm' : mass = 0 := by linarith
    have ht' : tail = 0 := by linarith
    simp [hm', ht', splitRotation, pairEvolve]
  have hratio : 0 ≤ tail / (mass + tail) := div_nonneg ht hpos.le
  have hratio_le : tail / (mass + tail) ≤ 1 :=
    (div_le_one hpos).2 (by linarith)
  have hcos : 1 - tail / (mass + tail) = mass / (mass + tail) := by
    rw [sub_div' (ne_of_gt hpos)]
    simp
  have cancel (x : ℝ) (hx : 0 ≤ x) :
      Real.sqrt (x / (mass + tail)) * Real.sqrt (mass + tail) = Real.sqrt x := by
    rw [Real.sqrt_div hx, div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 hpos))]
  simp only [splitRotation, pairEvolve, mul_zero, sub_zero, add_zero]
  rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg (tail / (mass + tail))])
    (Real.sqrt_le_one.2 hratio_le), Real.cos_arcsin, Real.sq_sqrt hratio, hcos,
    cancel mass hm, cancel tail ht]

/-- Sweep adjacent labels from left to right. Each rotation acts on the
incoming residual and the next, still empty label. The final label retains
the last residual without a further rotation. -/
def orderedSplit : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ
  | 0, _, carry => fun _ => carry
  | n + 1, mass, carry =>
    let rotated := splitRotation (mass 0) (∑ i, Fin.tail mass i) carry
    Fin.cons rotated.1 (orderedSplit n (Fin.tail mass) rotated.2)

/-- Starting with the square root of the total mass, the adjacent rotation
sweep emits the square-root amplitudes of all labels, even if interior
or trailing labels have zero mass. -/
theorem ordered_split_eq_sqrt (n : ℕ) (mass : Fin (n + 1) → ℝ)
    (hm : ∀ i, 0 ≤ mass i) (i : Fin (n + 1)) :
    orderedSplit n mass (Real.sqrt (∑ j, mass j)) i = Real.sqrt (mass i) := by
  induction n with
  | zero => simp [orderedSplit, Fin.fin_one_eq_zero i]
  | succ n ih =>
    have htail : 0 ≤ ∑ j : Fin (n + 1), Fin.tail mass j :=
      Finset.sum_nonneg fun j _ => hm j.succ
    rw [Fin.sum_univ_succ]
    change orderedSplit (n + 1) mass (Real.sqrt (mass 0 + ∑ j, Fin.tail mass j)) i = _
    simp only [orderedSplit, split_rotation_sqrt (hm 0) htail]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa only [Fin.cons_succ, Fin.tail] using ih (Fin.tail mass) (fun k => hm k.succ) j

/-- A finite split tree. A split has an ordered probability vector and a
left and right conditional tree for each interface label. -/
inductive SplitTree where
  | leaf
  | split (n : ℕ) (mass : Fin (n + 1) → ℝ) (nonneg : ∀ i, 0 ≤ mass i)
      (total : ∑ i, mass i = 1) (left right : Fin (n + 1) → SplitTree)

namespace SplitTree

/-- Feasible outcomes are uniquely indexed by an interface label followed by a
pair of child outcomes. A leaf has one outcome. -/
def Outcome : SplitTree → Type
  | .leaf => Unit
  | .split n _ _ _ left right => Σ i : Fin (n + 1), Outcome (left i) × Outcome (right i)

/-- The finite enumeration induced by the disjoint product decomposition. -/
instance outcomeFintype (t : SplitTree) : Fintype t.Outcome := by
  induction t with
  | leaf => exact inferInstanceAs (Fintype Unit)
  | split n _ _ _ left right hleft hright =>
    letI (i : Fin (n + 1)) : Fintype (left i).Outcome := hleft i
    letI (i : Fin (n + 1)) : Fintype (right i).Outcome := hright i
    change Fintype (Σ i : Fin (n + 1), (left i).Outcome × (right i).Outcome)
    exact inferInstance

/-- The law in the disjoint product decomposition, obtained by multiplying
the conditional probabilities at the selected splits. -/
def probability : (t : SplitTree) → t.Outcome → ℝ
  | .leaf, _ => 1
  | .split _ mass _ _ left right, x =>
    mass x.1 * (probability (left x.1) x.2.1 * probability (right x.1) x.2.2)

/-- Products of the conditional probabilities are nonnegative at every outcome. -/
private theorem probability_nonneg (t : SplitTree) : ∀ x, 0 ≤ t.probability x := by
  induction t with
  | leaf => intro x; simp [probability]
  | split n mass hm _ left right hl hr =>
    intro x
    exact mul_nonneg (hm x.1) (mul_nonneg (hl x.1 x.2.1) (hr x.1 x.2.2))

/-- Summing over the disjoint product outcomes preserves total probability one. -/
private theorem probability_sum (t : SplitTree) : ∑ x, t.probability x = 1 := by
  induction t with
  | leaf =>
    change (∑ _ : Unit, (1 : ℝ)) = 1
    simp
  | split n mass _ total left right hl hr =>
    change (∑ x : Σ i, (left i).Outcome × (right i).Outcome,
      mass x.1 * ((left x.1).probability x.2.1 * (right x.1).probability x.2.2)) = 1
    rw [Fintype.sum_sigma, ← total]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ x : (left i).Outcome × (right i).Outcome,
      mass i * ((left i).probability x.1 * (right i).probability x.2)) = mass i
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hr, mul_one, hl]

/-- The amplitude produced by the rotation sweep at the current split and
the product of the two conditional child preparations. -/
def amplitude : (t : SplitTree) → t.Outcome → ℝ
  | .leaf, _ => 1
  | .split n mass _ _ left right, x =>
    orderedSplit n mass 1 x.1 * (amplitude (left x.1) x.2.1 * amplitude (right x.1) x.2.2)

/-- The resulting real state in the Euclidean space on feasible outcomes. -/
def state (t : SplitTree) : EuclideanSpace ℝ t.Outcome := WithLp.toLp 2 t.amplitude

/-- Every coordinate of the recursively prepared state is the nonnegative
square root of its probability, and the output has Euclidean norm one. -/
theorem state_preparation (t : SplitTree) :
    (∀ x, t.state x = Real.sqrt (t.probability x)) ∧ ‖t.state‖ = 1 := by
  have coords : ∀ x, t.state x = Real.sqrt (t.probability x) := by
    change ∀ x, t.amplitude x = Real.sqrt (t.probability x)
    induction t with
    | leaf => intro x; simp [amplitude, probability]
    | split n mass hm total left right hl hr =>
      intro x
      change orderedSplit n mass 1 x.1 *
        ((left x.1).amplitude x.2.1 * (right x.1).amplitude x.2.2) =
          Real.sqrt (mass x.1 * ((left x.1).probability x.2.1 * (right x.1).probability x.2.2))
      have hsplit := ordered_split_eq_sqrt n mass hm x.1
      rw [total, Real.sqrt_one] at hsplit
      rw [hsplit, hl x.1 x.2.1, hr x.1 x.2.2, Real.sqrt_mul (hm x.1),
        Real.sqrt_mul (probability_nonneg (left x.1) x.2.1)]
  refine ⟨coords, ?_⟩
  have hnorm := EuclideanSpace.real_norm_sq_eq t.state
  have hsquare (x : t.Outcome) : (t.state x) ^ 2 = t.probability x := by
    rw [coords, Real.sq_sqrt (probability_nonneg t x)]
  simp_rw [hsquare] at hnorm
  rw [probability_sum] at hnorm
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using hnorm)

end SplitTree
end Qatlib.Papers.ProbStructure26.StatePrep
