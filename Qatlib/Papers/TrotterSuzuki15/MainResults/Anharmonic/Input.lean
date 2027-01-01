/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Elliptic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite collection of energy bounds and a diagonal argument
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


variable {M : ℕ} {X P : Fin M → Operator D}

/-- Multiplying a polynomial by itself j times multiplies its
weight by j. -/
theorem power_weight (h : Weighted x p q n A) (j : ℕ) :
    Weighted x p q (n*j) (A^j) := by
  induction j with
  | zero => rw [pow_zero,mul_zero]; exact .one
  | succ j ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

/-- The full even Hamiltonian has weight 4d at degree 2d. -/
theorem ham_weight (x p : Operator D) (d : ℕ) :
    Weighted x p (2*d) (4*d) (ham x p d) := by
  exact .add (.relax (by omega) (.mul .mom .mom))
    (.relax (by omega) (.position_pow _))

/-- Each fixed energy moment of the low input has precisely
the scale needed in the even-power argument. -/
theorem input_energy (hc : Canonical X P) (i : Fin M) (hd : 0 < d) :
    EnergyClass (levels X P) (X i) (P i) d := by
  have hr : Relation (X i) (P i) := by unfold Relation; rw [hc.xp,ite_eq_left rfl]
  intro j
  have hw := power_weight (ham_weight (X i) (P i) d) j
  have hh := hw.tower hr (by omega) (hc.position i) (hc.momentum i) (level_tower X P i)
  simpa using hh.bound

/-- A finite collection of energy bounds, with harmless slack
for passage to the closure in a finite graph norm. -/
def partialClass (X P : Fin M → Operator D) (i : Fin M) (d l : ℕ)
    (s : ℝ) : Set D :=
  {w | ∃ v ∈ levels X P s, ∀ j : ℕ, j ≤ l →
    ‖(ham (X i) (P i) d^j) w‖ ≤ ‖(ham (X i) (P i) d^j) v‖ + 1}

/-- A sequence meeting successively more energy bounds forms
one controlled class. Each fixed moment has only finitely many
exceptions, whose norms are absorbed in its own constant. -/
theorem sequence_class (hc : Canonical X P) (i : Fin M) (hd : 0 < d)
    (a : ℕ → ℝ) (w : ℕ → D) (hw : ∀ l, w l ∈ partialClass X P i d l (a l)) :
    EnergyClass (fun s => {v | ∃ l, s = a l ∧ v = w l}) (X i) (P i) d := by
  intro j
  let H := ham (X i) (P i) d
  obtain ⟨C,hC,hb⟩ := input_energy hc i hd j
  let K := ∑ l ∈ Finset.range j, ‖(H^j) (w l)‖
  have hk : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C+1+K,by positivity,?_⟩
  rintro s hs v ⟨l,rfl,rfl⟩
  have hs' := one_le_pow₀ hs (n := 4*d*j)
  by_cases hl : j ≤ l
  · obtain ⟨v,hv,h⟩ := hw l
    refine (h j hl).trans ?_
    have ht := hb _ hs v hv
    rw [add_mul,add_mul,one_mul]
    linarith [mul_nonneg hk (show 0 ≤ (a l)^(4*d*j) from zero_le_one.trans hs')]
  have h₁ : ‖(H^j) (w l)‖ ≤ K :=
    Finset.single_le_sum (f := fun b => ‖(H^j) (w b)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
  exact h₁.trans ((le_add_of_nonneg_left (by positivity : 0 ≤ C+1)).trans
    (le_mul_of_one_le_right (by positivity) hs'))

end EvenPower

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
