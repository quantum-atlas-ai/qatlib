/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Recovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A polynomial test for approximation of differentiation by bounded signed samples
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace PolynomialGauge
open DomainFlow.Gauge Polynomial
open scoped ContDiff
open UniformSpace (Completion)

/-- A finite list of real sample sites with bounded signed
weights. The same site can occur more than once. -/
abbrev Nodes := List (ℝ × ℝ)

/-- Absolute values of the individual weights are at most one. -/
def Light (l : Nodes) := ∀ a ∈ l, |a.2| ≤ 1

/-- Applying a list of signed samples to a scalar function. -/
def sample (l : Nodes) (f : ℝ → ℝ) := (l.map fun a => a.2 * f a.1).sum

/-- The order-k moment of the signed samples. -/
def moment (l : Nodes) (k : ℕ) := sample l (fun t => t^k)

/-- A factor for a sample away from the origin. Sites closer
than the positive threshold are not inverted. -/
def weightAt (δ x : ℝ) := if δ ≤ |x| then x⁻¹ else 0

/-- All factors have controlled slope even if some sample
locations approach zero. -/
theorem weight_bound {δ : ℝ} (hd : 0 < δ) (x : ℝ) : |weightAt δ x| ≤ δ⁻¹ := by
  unfold weightAt
  split_ifs with h
  · rw [abs_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hd h
  rw [abs_zero]
  positivity

/-- The product vanishing at the far sites and equal to one
at zero, defined by its scalar action. -/
def factors (δ : ℝ) : Nodes → ℝ → ℝ
  | [], _ => 1
  | a::as, x => (1-weightAt δ a.1*x) * factors δ as x

/-- Every site outside the threshold is a root. -/
theorem kill_far {δ : ℝ} (hd : 0 < δ) {l : Nodes} {a : ℝ × ℝ}
    (ha : a ∈ l) (hx : δ ≤ |a.1|) : factors δ l a.1 = 0 := by
  induction l with
  | nil => simp at ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with rfl|h
    · rw [factors,weightAt,ite_eq_left hx,inv_mul_cancel₀ (abs_pos.mp (hd.trans_le hx)),
        sub_self,zero_mul]
    rw [factors,ih h,mul_zero]

/-- On the entire near interval each factor has magnitude at
most two, independently of the sample positions. -/
theorem near_bound {δ x : ℝ} (hd : 0 < δ) (l : Nodes) (hx : |x| ≤ δ) :
    |factors δ l x| ≤ 2^l.length := by
  induction l with
  | nil => simp [factors]
  | cons a as ih =>
    have hw : |weightAt δ a.1*x| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (weight_bound hd _) hx (abs_nonneg _) (by positivity)).trans_eq
        (inv_mul_cancel₀ hd.ne')
    have hm : |1-weightAt δ a.1*x| ≤ 2 :=
      (abs_sub _ _).trans (by rw [abs_one];linarith)
    rw [factors,abs_mul,List.length_cons,pow_succ']
    exact mul_le_mul hm ih (abs_nonneg _) (by norm_num)

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
