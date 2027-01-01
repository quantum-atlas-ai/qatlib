/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Pairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact separation of the collective and relative dynamical sectors
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {M : ℕ} {x p : Fin M → Operator D}


variable {A B X P : Operator D}

/-- Algebraic separation of two oscillator pairs on D. -/
def Separate (A B X P : Operator D) :=
  ad A X = 0 ∧ ad A P = 0 ∧ ad B X = 0 ∧ ad B P = 0

/-- The relative pair commutes with both collective directions,
for every positive number of modes. -/
theorem Canonical.separate (h : Canonical x p) (hm : 0 < M) :
    Separate (relative x) (relative p) (collective x) (collective p) :=
  ⟨(central_self h.xx).separated hm,Central.separated h.xp hm,
    h.px.separated hm,(central_self h.pp).separated hm⟩

/-- A zero commutator is symmetric in its two inputs. -/
theorem reversed_zero (h : ad A B = 0) : ad B A = 0 := by rw [reverse_ad,h,neg_zero]

/-- A generator that commutes with two directions also commutes
with their operator commutator. -/
theorem bracket_fixed (ha : ad X A = 0) (hb : ad X B = 0) :
    ad X (ad A B) = 0 := by
  change ad X (A*B-B*A) = 0
  rw [map_sub,derivation,derivation,ha,hb,zero_mul,zero_mul,mul_zero,mul_zero,sub_self]

/-- Exchange the two sector roles. -/
theorem Separate.flip (h : Separate A B X P) : Separate X P A B :=
  ⟨reversed_zero h.1,reversed_zero h.2.2.1,reversed_zero h.2.1,reversed_zero h.2.2.2⟩

/-- The first commutator splits without cross terms. -/
theorem Separate.split (h : Separate A B X P) :
    ad (A+X) (B+P) = ad A B + ad X P := by
  rw [left_add,map_add,map_add,h.2.1,h.flip.2.1,add_zero,zero_add]

/-- Subtract a complete oscillator sector from a commuting sum.
The remaining operators still satisfy both signed bracket relations. -/
theorem Separate.remainder (h : Separate A B X P)
    (hall : Oscillator (A+X) (B+P)) (hc : Oscillator X P) : Oscillator A B := by
  obtain ⟨hx,hp⟩ := hall
  rw [h.split,left_add,map_add,map_add,bracket_fixed h.1 h.2.1,
    bracket_fixed h.flip.1 h.flip.2.1,add_zero,zero_add,hc.1,smul_add] at hx
  rw [h.split,left_add,map_add,map_add,bracket_fixed h.2.2.1 h.2.2.2,
    bracket_fixed h.flip.2.2.1 h.flip.2.2.2,add_zero,zero_add,hc.2,smul_add] at hp
  exact ⟨add_right_cancel hx,add_right_cancel hp⟩

/-- The relative pair obeys the same normalized oscillator
relations, including the trivial zero pair when M=1. -/
theorem Canonical.relative_pair (h : Canonical x p) (hm : 0 < M) :
    Oscillator (relative x) (relative p) := by
  apply (h.separate hm).remainder _ (h.collective_pair hm)
  rw [relative,relative,sub_add_cancel,sub_add_cancel]
  exact h.diagonal_pair

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
