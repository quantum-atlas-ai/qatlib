/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Shifted
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A strictly positive physical phase gap at each bounded sample count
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

/-- Adding a free constant phase to the target does not weaken
the necessary positive-order moment tests. -/
theorem recover {b : ContDiffBump (0:ℝ)} {d : ℕ} {l : ℕ → Nodes} {c : ℕ → ℝ}
    (h : Vanishes (fun j => residual d (l j) - C (c j)) b)
    (i : ℕ) (hi : 0 < i) (hd : i < d) :
    Tendsto (fun j => moment (l j) i) atTop (𝓝 (wanted i)) := by
  have hp (j) : (residual d (l j) - C (c j)).natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le (residual_degree d _) (by simp))
  have hh := h.coefficients d hp (d-i) (by omega)
  let B := (d.choose (d-i):ℝ)
  have hb : B ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos (show d-i ≤ d by omega)).ne'
  have ht := (hh.div_const B).add_const (wanted i)
  rw [zero_div,zero_add] at ht
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  rw [coeff_sub,residual_coeff _ hi hd.le,coeff_C,ite_eq_right (by omega),sub_zero]
  change B * (_ - _) / B + _ = _
  field_simp
  ring

/-- A fixed-length list of bounded signed sample sites stays
a strictly positive distance from the derivative phase on the
test packet. The constant phase is arbitrary and uncharged. -/
theorem phase_gap (b : ContDiffBump (0:ℝ)) (n d : ℕ) (hd : n+1 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ l : Nodes, Light l → l.length ≤ n → ∀ c : ℝ,
      ε ≤ error (residual d l - C c) (cutoff b) := by
  by_contra! h
  have small (j : ℕ) := h (1/((j:ℝ)+1)) (by positivity)
  choose l hl hn c hc using small
  have hv : Vanishes (fun j => residual d (l j) - C (c j)) b :=
    squeeze_zero (fun _ => norm_nonneg _) (fun j => (hc j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact no_sequence n l hl hn fun i hi hi' => recover hv i hi (hi'.trans_lt hd)

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
