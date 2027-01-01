/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual rounded charge at the exponents of (17)
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open UniformSpace (Completion)
open Coupled.Schrodinger
variable {q k m r : ℕ} {s t ε δ : ℝ} {U : ℝ → Gate (Hilbert 1)} {z : Hilbert 1}


open SourceTermCount
variable {C : ℝ}

/-- Factor multiplying the right side of (17). C is the
error constant for degree q and order 2(k+1). No uniform
bound on this coefficient in k is assumed. -/
def coefficient (k : ℕ) (C : ℝ) :=
  4*(5:ℝ)^k * orderRoot k (2*(C+1)) / (5:ℝ)^(3*(k+1))

/-- The coefficient is strictly positive for a positive
physical error constant. -/
theorem coefficient_pos (k : ℕ) (hC : 0 < C) : 0 < coefficient k C := by
  unfold coefficient orderRoot
  positivity

/-- Exact match between the printed expression at p=k+1
and the real pre-rounding count for our list. -/
theorem raw_count (k : ℕ) (hq : 2 ≤ q) (hC : 0 < C) {a : ℝ}
    (ha : 1 ≤ a) (ht : 0 ≤ t) (he : 0 < ε) :
    demand q k C (width a) t ε * (4*5^k) =
      coefficient k C * eq17Bound (k+1) q a t ε := by
  rw [demand_width k hq hC ha ht he,coefficient,eq17Bound]
  set u := a ^ ((q:ℝ)/(4*((k+1:ℕ):ℝ))+(q:ℝ)/4-1/2)
  set v := t ^ (1+1/(2*((k+1:ℕ):ℝ)))
  set w := ε ^ (1/(2*((k+1:ℕ):ℝ)))
  rw [show (5:ℝ)^(3*(k+1))*u*v/w = (5:ℝ)^(3*(k+1))*(u*v/w) by ring,
    ← mul_assoc _ _ (u*v/w),div_mul_cancel₀ _ (by positivity)]
  ring

/-- The explicit nonprojected list with the prescribed charged
subdivision. The same word is used for all admissible inputs. -/
def scheme (q k m : ℕ) (C t ε : ℝ) :=
  word q k (subdivisions q k C (width m) t ε) t

/-- Both sides of the actual list count, including a single
block of rounding. The lower bound concerns this list only. -/
theorem rounded_count (k : ℕ) (hq : 2 ≤ q) (hC : 0 < C) (hm : 1 ≤ m)
    (ht : 0 ≤ t) (he : 0 < ε) :
    let N := ((scheme q k m C t ε).length:ℝ)
    let R := coefficient k C * eq17Bound (k+1) q m t ε
    R ≤ N ∧ N ≤ R + 4*5^k := by
  dsimp only
  have ha : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  rw [scheme,word_length,← raw_count k hq hC ha ht he]
  push_cast
  constructor
  · exact mul_le_mul_of_nonneg_right (demand_le _ _ _ _ _ _) (by positivity)
  have hh := mul_le_mul_of_nonneg_right (subdivisions_le q k hC (width_ge ha) ht he)
    (show 0 ≤ (4:ℝ)*5^k by positivity)
  simpa only [add_mul,one_mul] using hh

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
