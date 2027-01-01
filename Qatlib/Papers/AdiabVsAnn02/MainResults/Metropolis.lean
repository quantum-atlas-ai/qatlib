/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A finite-time Metropolis process

The one-bit proposals and acceptance probabilities follow Section 3 of
arXiv:quant-ph/0201031v1. The two outcomes of each proposal are combined
with the probability of the remaining event. Stopping at the first visit
also counts runs that leave the target again before their last step.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing

open scoped Classical

/-- A finite inverse temperature, including zero, or the frozen bath.
The frozen rule accepts ties as in the positive-temperature limit. -/
inductive Bath where
  | finite (β : ℝ) (valid : 0 ≤ β)
  | frozen

/-- Probability of accepting a unit energy increase. -/
def Bath.rate : Bath → ℝ
  | .finite β _ => Real.exp (-β)
  | .frozen => 0

/-- Metropolis acceptance from the signed change in energy. -/
def Bath.accept : Bath → ℝ → ℝ
  | .finite β _, δ => twoLevelAcceptance δ β
  | .frozen, δ => if δ ≤ 0 then 1 else 0

/-- The parameter decreases from one to zero as the bath cools. -/
theorem Bath.rate_bounds (b : Bath) : b.rate ∈ Set.Icc (0:ℝ) 1 := by
  cases b with
  | finite β h => exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)⟩
  | frozen => exact ⟨le_rfl,zero_le_one⟩

/-- Every acceptance and rejection pair defines probabilities. -/
theorem Bath.bounds (b : Bath) (δ : ℝ) : b.accept δ ∈ Set.Icc (0:ℝ) 1 := by
  cases b with
  | finite β _ =>
    exact ⟨twoLevelAcceptance_nonneg δ β,by rw [accept,twoLevelAcceptance_eq]; exact min_le_left _ _⟩
  | frozen =>
    rw [accept]
    split <;> simp

/-- A step which does not increase the energy is always accepted. -/
theorem Bath.down (b : Bath) {δ : ℝ} (hd : δ ≤ 0) : b.accept δ = 1 := by
  cases b with
  | finite β h =>
    rw [accept,twoLevelAcceptance_eq,min_eq_left]
    exact Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h) hd)
  | frozen => exact ite_eq_left hd

/-- An uphill step of k energy units incurs k factors of the bath rate. -/
theorem Bath.up (b : Bath) (k : ℕ) : b.accept k = b.rate ^ k := by
  cases b with
  | finite β h =>
    rw [accept,rate,twoLevelAcceptance_eq,min_eq_right,mul_comm,Real.exp_nat_mul]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (Nat.cast_nonneg _))
  | frozen =>
    rw [accept,rate]
    cases k with
    | zero => simp
    | succ k => simp; positivity

variable {X I C : Type}

/-- A proposed state is accepted or rejected, with the remaining
success probability evaluated at the corresponding successor. -/
def propose (H : X → ℝ) (b : Bath) (z y : X) (f : X → ℝ) : ℝ :=
  let a := b.accept (H y - H z)
  a * f y + (1-a) * f z

/-- A bound on each continuation also bounds the proposed transition. -/
theorem propose_le (H : X → ℝ) (b : Bath) (z y : X) {f : X → ℝ} {u : ℝ}
    (hz : f z ≤ u) (hy : f y ≤ u) : propose H b z y f ≤ u := by
  let a := b.accept (H y - H z)
  have ha := b.bounds (H y - H z)
  exact (add_le_add (mul_le_mul_of_nonneg_left hy ha.1)
    (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ha.2))).trans_eq
      (show a*u + (1-a)*u = u by ring)

/-- Nonnegative continuation probabilities stay nonnegative after a proposal. -/
theorem propose_nonneg (H : X → ℝ) (b : Bath) (z y : X) {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ propose H b z y f := by
  have ha := b.bounds (H y - H z)
  exact add_nonneg (mul_nonneg ha.1 (hf y)) (mul_nonneg (sub_nonneg.mpr ha.2) (hf z))

/-- A downhill proposal just evaluates the continuation at the new state. -/
theorem propose_down {H : X → ℝ} (b : Bath) {z y : X} (f : X → ℝ) (h : H y ≤ H z) :
    propose H b z y f = f y := by simp [propose,b.down (sub_nonpos.mpr h)]

/-- A predetermined proposal index and bath. -/
structure Choice (I : Type) where
  /-- Site to update. -/
  site : I
  /-- Temperature during this update. -/
  bath : Bath

/-- The cooling order used for prescribed sequences. -/
def Cooling (l : List (Choice I)) : Prop :=
  l.Pairwise fun c d => d.bath.rate ≤ c.bath.rate

/-- A transition kernel for deterministic choices with Metropolis acceptance. -/
def step (H : X → ℝ) (flip : I → X → X) (c : Choice I) (f : X → ℝ) (z : X) : ℝ :=
  propose H c.bath z (flip c.site z) f

/-- The continuation transform preserves the probability interval. -/
def Bounded (K : C → (X → ℝ) → X → ℝ) : Prop :=
  ∀ c f, (∀ z, f z ∈ Set.Icc (0:ℝ) 1) → ∀ z, K c f z ∈ Set.Icc (0:ℝ) 1

/-- The two branches are exhaustive for a prescribed proposal. -/
theorem step_bounded (H : X → ℝ) (flip : I → X → X) : Bounded (step H flip) :=
  fun c _ hf z => ⟨propose_nonneg H c.bath z (flip c.site z) (fun x => (hf x).1),
    propose_le H c.bath z (flip c.site z) (hf z).2 (hf _).2⟩

/-- Probability of a first visit, including the initial and terminal states.
The recursion conditions on the very next proposal and its acceptance. -/
def hit (K : C → (X → ℝ) → X → ℝ) (G : X → Prop) : List C → X → ℝ
  | [], z => if G z then 1 else 0
  | c::cs, z => if G z then 1 else K c (hit K G cs) z

/-- The probability stays in the unit interval for any finite schedule. -/
theorem hit_bounds {K : C → (X → ℝ) → X → ℝ} (hK : Bounded K)
    (G : X → Prop) (l : List C) (z : X) : hit K G l z ∈ Set.Icc (0:ℝ) 1 := by
  induction l generalizing z with
  | nil => rw [hit]; split <;> simp
  | cons c l ih =>
    rw [hit]
    split
    · simp
    · exact hK c _ ih z

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing
