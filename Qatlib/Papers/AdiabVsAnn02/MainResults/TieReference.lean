/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TieProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Linear comparison and a rare strip

Conditioning on the previously chosen sites keeps the linear
comparison law a product. Neither independence of the true chain
nor a product formula for the unconditional reference law is used.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties

open Finset
variable {n : ℕ}

/-- Complementation turns the number of zeros into ordinary weight. -/
def reverseBits (z : Bits n) : Bits n := fun i => !z i

/-- Complementation permutes the strings. -/
def reversePerm (n : ℕ) : Equiv.Perm (Bits n) :=
  Function.Involutive.toPerm reverseBits (by intro z; funext i; simp [reverseBits])

/-- The weight of the complemented string. -/
theorem reverse_weight (z : Bits n) :
    (hammingWeight (reverseBits z):ℝ) = (n:ℝ)-hammingWeight z := by
  rw [← Barrier.active,← Barrier.inactive]
  refine sum_congr rfl fun i _ => ?_
  cases h : z i <;> simp [reverseBits,h,bitToNat]

private theorem commutes (z : Bits n) (i : Fin n) :
    reverseBits (flip i z) = flip i (reverseBits z) := by
  funext j
  by_cases h : j=i
  · subst j; simp [reverseBits,flip_here]
  · simp [reverseBits,flip_else h]

/-- Convert zero probabilities to success parameters of Bernoulli
variables in the original orientation. -/
def ones (p : Fin n → ℝ) : Fin n → ℝ := fun i => 1-p i

private theorem mass (p : Fin n → ℝ) (z : Bits n) :
    law (ones p) (reverseBits z) = law p z := by
  refine prod_congr rfl fun i _ => ?_
  cases h : z i <;> simp [ones,bern,reverseBits,h]

/-- Expectation can be taken in either representation. -/
theorem reverse_avg (p : Fin n → ℝ) (f : Bits n → ℝ) :
    avg (ones p) f = avg p (fun z => f (reverseBits z)) := by
  symm
  apply Fintype.sum_equiv (reversePerm n)
  intro z
  change _ = law (ones p) (reverseBits z) * f (reverseBits z)
  rw [mass]

/-- A comparison chain with linear energy equal to the number of zeros. -/
def zeros (z : Bits n) := (n:ℝ)-hammingWeight z

/-- For any particular site, one update of the comparison chain
preserves independence. The input marginals count zero bits. -/
theorem reference_update (p : Fin n → ℝ) (c : Choice (Fin n)) (f : Bits n → ℝ) :
    avg (ones p) (step zeros flip c f) = avg (ones (update c p)) f := by
  rw [reverse_avg,reverse_avg,← update_avg]
  congr 1
  funext z
  simp only [step,propose,zeros,linear,← commutes,reverse_weight,sub_sub_cancel]

/-- Conditional on any previous site history, the reference law
has a controlled marginal at every coordinate. -/
def Balanced (r : ℝ) (p : Fin n → ℝ) : Prop := ∀ i, r/2 ≤ p i ∧ p i ≤ 1/2

/-- A cooler update preserves the marginal bounds. -/
theorem balanced_next {p : Fin n → ℝ} {r : ℝ} (hp : Balanced r p)
    {b : Bath} (hb : b.rate ≤ r) (i : Fin n) :
    Balanced b.rate (update ⟨i,b⟩ p) := by
  have hx := b.rate_bounds
  intro j
  change b.rate/2 ≤ Function.update p i (b.rate*(1-p i)) j ∧
    Function.update p i (b.rate*(1-p i)) j ≤ 1/2
  by_cases h : j=i
  · subst j
    rw [Function.update_self]
    constructor
    · nlinarith [hx.1,(hp i).2]
    · nlinarith [sq_nonneg (1-b.rate),
        mul_le_mul_of_nonneg_left (show b.rate/2 ≤ p i by linarith [(hp i).1]) hx.1]
  · rw [Function.update_of_ne h]
    exact ⟨by linarith [(hp j).1],(hp j).2⟩

/-- The original one probabilities are physical and at least a half. -/
theorem Balanced.physical {p : Fin n → ℝ} {r : ℝ} (hp : Balanced r p) (hr : 0 ≤ r)
    (i : Fin n) : ones p i ∈ Set.Icc (0:ℝ) 1 := by
  unfold ones
  constructor <;> linarith [(hp i).1,(hp i).2]

/-- The exponential tilt has at most its initial expectation
under every comparison product law. -/
theorem rare {p : Fin n → ℝ} {r : ℝ} (hp : Balanced r p) (hr : 0 ≤ r) :
    avg (ones p) (fun z => tilt n (hammingWeight z)) ≤ (255/256:ℝ)^n := by
  rw [← tilt_initial]
  unfold tilt
  rw [avg_scale,avg_scale,generating,generating]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · have hx := hp.physical hr i
    exact add_nonneg (mul_nonneg hx.1 (by norm_num)) (sub_nonneg.mpr hx.2)
  · unfold ones fair
    linarith [(hp i).2]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties
