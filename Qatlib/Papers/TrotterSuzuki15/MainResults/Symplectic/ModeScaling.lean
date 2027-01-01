/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Recursive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit uniform resource bounds for bounded coefficient lists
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

open SourceTermCount
variable {L A C m t ε : ℝ}

/-- The order-dependent list-length power is uniformly bounded
when at most A M² summands are present. This includes the extra
power 1/p for the smallest order p=1. -/
theorem length_power {p : ℕ} (hp : 0 < p) (ha : 1 ≤ A) (hl : 0 ≤ L)
    (h : L ≤ A*(M:ℝ)^2) :
    L^(2+1/(p:ℝ)) ≤ A^3 * ((M:ℝ)^2)^(2+1/(p:ℝ)) := by
  have ha' : 0 ≤ A := zero_le_one.trans ha
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hi := one_div_le_one_div_of_le zero_lt_one hp'
  have hb : A^(2+1/(p:ℝ)) ≤ A^3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num at hi ⊢;linarith)
  refine (Real.rpow_le_rpow hl h (by positivity : 0 ≤ 2+1/(p:ℝ))).trans ?_
  rw [Real.mul_rpow ha' (by positivity)]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

/-- The explicit dependence in the page 4 cost, before adding
the rounding term. C enters through both the structure rows and
the height. A controls the number of active summands. -/
theorem coefficient_factor {p : ℕ} (hp : 0 < p) (hM : 0 < M)
    (ha : 1 ≤ A) (hl : 0 ≤ L) (h : L ≤ A*(M:ℝ)^2)
    (hc : 0 ≤ C) (hm : 0 ≤ m) (ht : 0 < t) (he : 0 < ε) :
    eq5Bound p L (4*C) (C*m) t ε ≤
      4*C*A^3 * Fock.shape p (C*m) ((M:ℝ)^4*t) ε := by
  have hM' : 0 < (M:ℝ) := by positivity
  rw [shape_eq p (by positivity) (by positivity) he,← coupled_factor p hM' (by positivity) ht he,
    eq5Bound,eq5Bound]
  calc
    _ ≤ (5:ℝ)^(2*p) * (A^3 * ((M:ℝ)^2)^(2+1/(p:ℝ))) * (4*C) *
          (C*m)^(1/(2*(p:ℝ))) * t^(1+1/(2*(p:ℝ))) / ε^(1/(2*(p:ℝ))) := by
      have hb := length_power hp ha hl h
      gcongr
    _ = _ := by ring

/-- For all mode counts and all recursion orders the physical
list obeys the displayed polynomial scaling, with the common
coefficient budget and the price of one extra block explicit. -/
theorem mode_scaling {vs : List (Pair M → ℝ)} (hM : 0 < M)
    (hl : 0 < vs.length) (ha : 1 ≤ A) (hL : (vs.length:ℝ) ≤ A*(M:ℝ)^2)
    (hc : 0 < C) (hv : Bounded vs C)
    (hm : 0 ≤ m) (ht : 0 < t) (he : 0 < ε) (hr : ε ≤ C*m*t) (k : ℕ) :
    ∃ w, Schedule vs k C m t ε w ∧
      (w.length:ℝ) ≤ 40*C*A^3 * Fock.shape (k+1) (C*m) ((M:ℝ)^4*t) ε +
        sourceMacroCount vs.length (k+1) := by
  obtain ⟨w,hw,hb⟩ := recursive_product hl hc hv hm ht.le he hr k
  have hf := coefficient_factor (Nat.succ_pos k) hM ha (by positivity) hL hc.le hm ht he
  exact ⟨w,hw,by linarith only [hb,hf]⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
