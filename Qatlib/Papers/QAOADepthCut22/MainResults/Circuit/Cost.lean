/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Readout
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Paths
public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Interaction
public import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The preparation and measurement costs for MaxCut

Each unordered edge is counted once. The driver in Eq. (2.3)
differs from the measured cut of Eq. (2.2) by scaling and a
constant offset. Both operators are expressed on the real graph's
bit strings, for any finite vertex set.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Definitions Message
open Matrix

variable {V : Type} {p : ℕ}

/-- Product of the two Z spins on an unordered edge. -/
def parity (x : V → Bool) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => sgn (x u) (x v), fun _ _ => sgn_symm _ _⟩

theorem parity_mk (x : V → Bool) (u v : V) : parity x s(u,v) = sgn (x u) (x v) := rfl

/-- Measured number of cut edges, Eq. (2.2). -/
def cut (E : Finset (Sym2 V)) (x : V → Bool) : ℝ :=
  ∑ e ∈ E, (1 - parity x e) / 2

/-- One summand of the scaled preparation cost. -/
def interaction (D : ℕ) (e : Sym2 V) (x : V → Bool) : ℝ := -parity x e / Real.sqrt D

/-- The preparation cost of Eq. (2.3), with degree parameter `D`. -/
def scaledCost (D : ℕ) (E : Finset (Sym2 V)) (x : V → Bool) : ℝ :=
  ∑ e ∈ E, interaction D e x

/-- The contribution of an edge to the measurement is its cut indicator. -/
theorem cut_indicator (x : V → Bool) (u v : V) :
    (1 - parity x s(u,v))/2 = if x u = x v then 0 else 1 := by
  rw [parity_mk,sgn]
  split <;> norm_num

theorem scaled_affine (D : ℕ) (E : Finset (Sym2 V)) :
    scaledCost D E = fun x => 2 / Real.sqrt D * cut E x + -(E.card : ℝ) / Real.sqrt D := by
  funext x
  rw [scaledCost,cut,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,mul_one]
  simp only [interaction,← Finset.sum_div,Finset.sum_neg_distrib]
  ring

variable [Fintype V]

/-- Z on a single site with `false` encoding the positive spin. -/
def bitZ (v : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  diagonal fun x => (Hyper.spin (x v) : ℂ)

variable [DecidableEq V]

/-- The single-edge readout is the operator `ZᵤZᵥ`. -/
theorem parity_driver (u v : V) :
    driver (fun x => parity x s(u,v)) = bitZ u * bitZ v := by
  rw [driver,bitZ,bitZ,Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  rw [parity_mk,← Hyper.pair_spin,Complex.ofReal_mul]

theorem interaction_driver (D : ℕ) (u v : V) :
    driver (interaction D s(u,v)) = (-1/Real.sqrt D : ℝ) • (bitZ u * bitZ v) := by
  rw [← parity_driver,driver,driver,← Matrix.diagonal_smul]
  congr 1
  funext x
  rw [Pi.smul_apply,Complex.real_smul,← Complex.ofReal_mul,interaction]
  congr 1
  ring

omit [DecidableEq V] in
theorem scaled_driver (D : ℕ) (E : Finset (Sym2 V)) :
    driver (scaledCost D E) = ∑ e ∈ E, driver (interaction D e) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [Matrix.sum_apply,driver,scaledCost]
  · simp [Matrix.sum_apply,driver,h]

/-- Exact relation between preparing with the scaled and unscaled
costs. The offset does not change any diagonal readout. -/
theorem prepare_scaled (β γ : Fin p → ℝ) (D : ℕ) (E : Finset (Sym2 V))
    (O : (V → Bool) → ℂ) :
    expectation β γ (scaledCost D E) O =
      expectation β (fun r => 2 / Real.sqrt D * γ r) (cut E) O := by
  rw [scaled_affine,affine_cost]

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
