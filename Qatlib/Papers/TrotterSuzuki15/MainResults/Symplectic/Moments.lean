/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.SquarePair
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Occupation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform quadratic norms at bounded local occupation
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {M : ℕ} {x p : Fin M → Operator D}

variable {v : D} {m : ℕ}

/-- At bounded local occupation, each squared position and
momentum has norm at most 2m+2 on the entire input. The estimate
uses the fourth-degree identity to retain the CCR correction. -/
theorem squares (h : Canonical x p) (hl : Low x p m v) (hv : ‖v‖ ≤ 1) (i : Fin M) :
    ‖x i (x i v)‖ ≤ 2*(m:ℝ)+2 ∧ ‖p i (p i v)‖ ≤ 2*(m:ℝ)+2 := by
  have hc : ad (x i) (p i) = (Complex.I * ((1:ℝ):ℂ)) • (1 : Operator D) := by
    rw [h.xp,ite_eq_left rfl,Complex.ofReal_one,mul_one]
  have hh := square_inner (h.position i) (h.momentum i) hc v
  have he := pow_le_pow_left₀ (norm_nonneg _) (hl.energy hv i) 2
  rw [twiceEnergy,LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,
    norm_add_sq (𝕜 := ℂ),hh] at he
  have h₀ : ‖v‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
  constructor
  · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    nlinarith only [he,h₀,sq_nonneg ‖x i (p i v)‖,sq_nonneg ‖p i (p i v)‖,
      Nat.cast_nonneg (α := ℝ) m]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  nlinarith only [he,h₀,sq_nonneg ‖x i (p i v)‖,sq_nonneg ‖x i (x i v)‖,
    Nat.cast_nonneg (α := ℝ) m]

/-- The squared bound in combined phase-space indices. -/
theorem axis_square (h : Canonical x p) (hl : Low x p m v) (hv : ‖v‖ ≤ 1) (a : Axis M) :
    ‖observable x p a (observable x p a v)‖ ≤ 2*(m:ℝ)+2 := by
  rcases a with i|i
  · exact (squares h hl hv i).1
  exact (squares h hl hv i).2

/-- Ordered products of two arbitrary canonical variables have a
linear local-cutoff bound independent of the number of modes. -/
theorem pair_action (h : Canonical x p) (hl : Low x p m v) (hv : ‖v‖ ≤ 1) (a b : Axis M) :
    ‖observable x p a (observable x p b v)‖ ≤ 2*(m:ℝ)+3 := by
  let A := observable x p a
  let B := observable x p b
  have hs (c : Axis M) : Skew (Complex.I • observable x p c) := by
    rcases c with i|i
    · exact h.position i
    exact h.momentum i
  have hh := square_inner (hs a) (hs b) (canonical_form h a b) v
  have he := (re_inner_le_norm (𝕜 := ℂ) (A (A v)) (B (B v))).trans
    (mul_le_mul (axis_square h hl hv a) (axis_square h hl hv b)
      (norm_nonneg _) (by positivity))
  have ho : (omega a b)^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (omega_bound a b)
  have ht := (mul_le_of_le_one_left (sq_nonneg ‖v‖) ho).trans (pow_le_one₀ (norm_nonneg _) hv)
  unfold A B at he
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  nlinarith only [hh,he,ht,Nat.cast_nonneg (α := ℝ) m]

/-- Every symmetrically ordered skew monomial obeys the same
bound on a low-occupation superposition of norm at most one. -/
theorem low_height (h : Canonical x p) (hl : Low x p m v) (hv : ‖v‖ ≤ 1) (a b : Axis M) :
    ‖quadratic x p a b v‖ ≤ 2*(m:ℝ)+3 := by
  rw [quadratic,LinearMap.smul_apply,norm_smul,norm_div,norm_neg,Complex.norm_I,
    Complex.norm_ofNat,LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  linarith only [pair_action h hl hv a b,pair_action h hl hv b a]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
