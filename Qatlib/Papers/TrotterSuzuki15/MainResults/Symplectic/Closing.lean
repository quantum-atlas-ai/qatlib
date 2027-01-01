/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Bilinear
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A coefficient-dependent bound for the full physical closing family
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open Schrodinger
open UniformSpace (Completion)
variable {M : ℕ}

/-- One unweighted coordinate pair in the physical representation. -/
def monomial (M : ℕ) (a : Pair M) :=
  quadratic position momentum a.1 a.2

/-- The coefficient budget per input summand, measured in the
ordered pair convention of the stated decomposition. -/
def Bounded (vs : List (Pair M → ℝ)) (C : ℝ) :=
  ∀ v ∈ vs, ∑ a, |v a| ≤ C

/-- One slot per ordered pair and one per actual summand. -/
abbrev Slot (vs : List (Pair M → ℝ)) := Pair M ⊕ Fin vs.length

/-- A closing family containing the active summands themselves
and each ordered pair scaled by the common coefficient budget. -/
def closing (vs : List (Pair M → ℝ)) (C : ℝ) : Slot vs → Operator (Wave M)
  | .inl a => C • monomial M a
  | .inr i => term (vs.get i)

variable {vs : List (Pair M → ℝ)} {C : ℝ}

/-- Every operator in the enlarged family has an unscaled
coefficient row with absolute sum bounded by C. -/
theorem closing_row (hc : 0 ≤ C) (hv : Bounded vs C) (i : Slot vs) :
    Row (monomial M) (closing vs C i) C := by
  cases i with
  | inl a =>
    have h := (unit_row (monomial M) a).smul C
    rwa [mul_one,abs_of_nonneg hc] at h
  | inr i => exact ⟨vs.get i,rfl,hv _ (List.get_mem vs i)⟩

/-- The scaled family remains skew on the common Schwartz domain. -/
theorem closing_skew (vs : List (Pair M → ℝ)) (C : ℝ) (i : Slot vs) :
    Skew (closing vs C i) := by
  cases i with
  | inl a => exact real_skew (quadratic_skew (canonical M) a.1 a.2) C
  | inr i =>
    exact (physical_family M).skew _ (terms_mem vs _
      (List.mem_map.mpr ⟨_,List.get_mem vs i,rfl⟩))

/-- Every active operator occurs literally in the closing family.
Repeated terms retain separate indices. -/
theorem closing_active (vs : List (Pair M → ℝ)) (C : ℝ)
    (X : Operator (Wave M)) (hx : X ∈ terms vs) : ∃ i, X = closing vs C i := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv
  exact ⟨Sum.inr i,rfl⟩

/-- A structure-constant row of absolute sum at most 4C for
any pair in the closing family, even for dense combinations. -/
theorem closing_bracket (hc : 0 < C) (hv : Bounded vs C) (i j : Slot vs) :
    Row (closing vs C) (ad (closing vs C i) (closing vs C j)) (4*C) := by
  have hs (a b : Axis M) : ∃ i, closing vs C i = C • quadratic position momentum a b :=
    ⟨Sum.inl (a,b),rfl⟩
  have hb (a b : Pair M) := pair_row (canonical M) hc hs a.1 a.2 b.1 b.2
  have h := rows_commutator (F := monomial M) hb (by positivity) hc.le
    (closing_row hc.le hv i) (closing_row hc.le hv j)
  exact h.mono (le_of_eq (by field_simp))

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
