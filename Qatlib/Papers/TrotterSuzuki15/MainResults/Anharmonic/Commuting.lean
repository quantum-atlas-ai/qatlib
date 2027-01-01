/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A lower-weight correction when commuting a conserved energy
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {x p A B : Operator D} {q n m : ℕ}
variable {E : ℝ → Set D} {s u : ℝ} {g : Flow D}


namespace EvenPower
variable {d l : ℕ}


/-- Interpolation covers all initial powers below the half-power
of the potential, at their exact assigned weights. -/
theorem EnergyClass.low (h : EnergyClass E x p d)
    (hx : Skew (Complex.I • x)) (hp : Skew (Complex.I • p)) (hl : l ≤ d) :
    Moment E x p d (2*l) (x^l) := by
  intro j
  obtain ⟨C,hC,h₁⟩ := h j
  obtain ⟨K,hK,h₂⟩ := h.half hx hp j
  refine ⟨C+K,by positivity,fun s hs v hv => ?_⟩
  have hs₀ := zero_lt_one.trans_le hs
  have hh : ‖(ham x p d^j) v‖ ≤ (C+K)*s^(4*d*j) :=
    (h₁ s hs v hv).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hK) (by positivity))
  have hi : ‖(x^d) ((ham x p d^j) v)‖ ≤ (C+K)*s^(4*d*j)*s^(2*d) := by
    rw [mul_assoc,← pow_add,add_comm (4*d*j)]
    exact (h₂ s hs v hv).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC) (by positivity))
  rw [add_comm (2*l),pow_add,← mul_assoc]
  exact interpolate hx _ hs₀ hh hi hl

/-- The energy commutator has lower weight than adding a
single momentum on the left. -/
theorem energy_bracket (hc : Relation x p) (hd : 0 < d)
    (ha : Weighted x p (2*d) n A) :
    Weighted x p (2*d) (n+(2*d-2)) (ad (ham x p d) A) := by
  have h₁ : Direction x p (2*d) (p*p) := ⟨1,Or.inl (one_smul _ _).symm⟩
  have h₂ : Direction x p (2*d) (x^(2*d)) := ⟨1,Or.inr (one_smul _ _).symm⟩
  rw [ham,left_add]
  exact (h₁.bracket hc (by omega) ha).add (h₂.bracket hc (by omega) ha)

/-- Transporting energy across the given polynomial produces
a higher input energy moment and one commutator correction. -/
theorem Moment.through (ha : Moment E x p d n A)
    (hb : Moment E x p d (n+(2*d-2)) (ad (ham x p d) A)) (j : ℕ) :
    Bound E (n+4*d*j+4*d) (ham x p d*(A*ham x p d^j)) := by
  let H := ham x p d
  have hh : H*A = A*H + ad H A := by
    change H*A = A*H + (H*A - A*H)
    abel
  rw [← mul_assoc,hh,add_mul,mul_assoc A H,← pow_succ']
  have he := ha (j+1)
  rw [Nat.mul_succ,← add_assoc] at he
  exact he.add ((hb j).relax (by omega))

/-- Left multiplication by momentum or by the potential
half-power, using only estimates of strictly lower weight. -/
theorem Moment.axes (ha : Moment E x p d n A)
    (hb : Moment E x p d (n+(2*d-2)) (ad (ham x p d) A))
    (hx : Skew (Complex.I • x)) (hp : Skew (Complex.I • p)) :
    Moment E x p d (2*d+n) (p*A) ∧ Moment E x p d (2*d+n) (x^d*A) := by
  have hh {B : Operator D} (hh : ∀ v, ‖B v‖^2 ≤ ‖v‖*‖ham x p d v‖) :
      Moment E x p d (2*d+n) (B*A) := by
    intro j
    rw [mul_assoc B A,add_assoc,add_comm (2*d)]
    exact axis_bound (ha j) (ha.through hb j) hh
  exact ⟨hh fun v => (le_add_of_nonneg_right (sq_nonneg _)).trans (positive_form hx hp _ v),
    hh fun v => (le_add_of_nonneg_left (sq_nonneg _)).trans (positive_form hx hp _ v)⟩

end EvenPower

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
