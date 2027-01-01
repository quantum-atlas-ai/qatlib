/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Convergence of every nonconstant polynomial phase coefficient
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

variable {p : ℕ → ℝ[X]} {b : ContDiffBump (0:ℝ)}

/-- Vanishing error on a packet implies vanishing error of
the finite differences on its inner plateau. -/
theorem Vanishes.difference (h : Vanishes p b) {s : ℝ} (hs : |s| ≤ b.rIn/2) :
    Vanishes (fun j => changeBy (p j) s) (interior b) := by
  unfold Vanishes at *
  have hu := h.const_mul 2
  rw [mul_zero] at hu
  exact squeeze_zero (fun _ => norm_nonneg _) (fun j => difference_error b (p j) hs) hu

/-- A fixed polynomial times a scalar tending to zero may be
removed without changing vanishing of the phase test. -/
theorem Vanishes.remove (h : Vanishes p b) (P : ℝ[X]) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) :
    Vanishes (fun j => p j - a j • P) b := by
  unfold Vanishes at *
  have hu := h.add ((small_scalar P (cutoff b)).comp ha)
  rw [add_zero] at hu
  exact squeeze_zero (fun _ => norm_nonneg _) (fun j => sub_le _ _ _) hu

/-- Strong approximation to the identity by bounded-degree
polynomial phases forces every nonconstant real coefficient
to tend to zero. The constant term may wind by multiples of 2π. -/
theorem Vanishes.coefficients (h : Vanishes p b) (d : ℕ) (hd : ∀ j, (p j).natDegree ≤ d)
    (k : ℕ) (hk : 0 < k) : Tendsto (fun j => (p j).coeff k) atTop (𝓝 0) := by
  induction d generalizing p b k with
  | zero =>
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun j =>
      (coeff_eq_zero_of_natDegree_lt ((hd j).trans_lt hk)).symm)
  | succ d ih =>
    have top : Tendsto (fun j => (p j).coeff (d+1)) atTop (𝓝 0) := by
      by_cases hz : d = 0
      · subst d
        exact h.linear hd
      let s := b.rIn/2
      have hs : 0 < s := half_pos b.rIn_pos
      have hh := h.difference (s := s) (abs_of_pos hs).le
      have he := ih hh (fun j => difference_degree (hd j) s) d (Nat.pos_of_ne_zero hz)
      have ht := he.div_const (((d+1:ℕ):ℝ)*s)
      rw [zero_div] at ht
      refine ht.congr' (Eventually.of_forall fun j => ?_)
      rw [difference_top (hd j)]
      field_simp
    by_cases he : k = d+1
    · subst k
      exact top
    have hr := ih (h.remove ((X:ℝ[X])^(d+1)) top) (fun j => remove_degree (hd j)) k hk
    refine hr.congr' (Eventually.of_forall fun j => ?_)
    simp [coeff_smul,coeff_X_pow,he]

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
