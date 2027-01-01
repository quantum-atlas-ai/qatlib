/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Domain
public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Potentials
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The active pair, the sum and the central direction
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
variable {w u : Test δ} {a b : ℝ}

/-- The group multiplying by exp(itV) on all smooth packets. -/
def scalarFlow (V : ℝ → ℝ) (h : ContDiff ℝ ∞ V) : Flow Packet where
  gen := potential V h
  act := evolve V h
  zero := by intro f; ext x; simp
  add := by
    intro s t f
    ext x
    simp only [evolve_eval,add_mul,Complex.ofReal_add,Complex.exp_add,mul_assoc]
  origin := FiniteLie.PolynomialGauge.unbounded_origin _ _

/-- Restrict the translation derivative to the common Lie domain. -/
def forward (δ : ℝ) : Operator (Test δ) := diff.restrict fun _ h => diff_mem h

/-- Restrict the multiplication by ix to the common Lie domain. -/
def fieldOp (δ : ℝ) : Operator (Test δ) :=
  (potential id contDiff_id).restrict fun _ h =>
    mul_mem (u := fun x => (x:ℂ)*Complex.I) h (fun _ => rfl)

/-- Restrict the central multiplication by i. -/
def central (δ : ℝ) : Operator (Test δ) := Complex.I • (1 : Operator (Test δ))

/-- The reverse derivative plus the linear multiplication field.
The two active terms sum to multiplication by ix. -/
def backward (δ : ℝ) := fieldOp δ - forward δ

/-- Cancellation in the sum on the punctured domain. -/
theorem sum (δ : ℝ) : forward δ + backward δ = fieldOp δ := by
  rw [backward,add_sub_cancel]

/-- The central generator has no kernel. -/
theorem central_eval (w : Test δ) : central δ w = Complex.I • w := rfl

/-- All four presented operators are skew in the physical norm. -/
theorem skew (δ : ℝ) :
    Skew (forward δ) ∧ Skew (fieldOp δ) ∧ Skew (backward δ) ∧ Skew (central δ) := by
  have hf : Skew (forward δ) := fun u v => drift.skew u.val v.val
  have hg : Skew (fieldOp δ) := fun u v => (scalarFlow id contDiff_id).skew u.val v.val
  refine ⟨hf,hg,?_,?_⟩
  · intro u v
    rw [backward,LinearMap.sub_apply,LinearMap.sub_apply,inner_sub_left,inner_sub_right,
      hf,hg]
    ring
  intro u v
  change inner ℂ u.val (Complex.I • v.val) = -inner ℂ (Complex.I • u.val) v.val
  rw [inner_smul_left,inner_smul_right,Complex.conj_I,neg_mul,neg_neg]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
