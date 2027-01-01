/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Laurent.Factor
public import Qatlib.Papers.OrderedSearch06.SdpForm.PrescribedSdpReadout
public import Qatlib.Concepts.Query.Oracles.OrderedOracle.TiSdpBridge.TiProgramHelpers
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Formula (25) for the first half of the doubled register
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Trajectory

open Qatlib.Papers.OrderedSearch06.LaurentDefs
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod

variable {n k : ℕ}


open Finset

/-- The correlation in (25). Our index `m` is one less than the paper's
summation index, so the first location is `n - 1 - m`. -/
def correlation (v : QState (Fin (2*n))) (d : ℕ) : ℂ :=
  2 * ∑ m : Fin (n-d),
    star (v ⟨n-1-m.val,by omega⟩) * v ⟨n-1-m.val-d,by omega⟩

/-- The two first-half amplitudes in one term of (25) carry precisely
the normalization canceled by the leading factor of two. -/
theorem scaled_entry (t : ℕ) (p : Fin n → ℂ) (i j : Fin n) :
    gramOuter p i j =
      2 * (star (tiPolynomialState n t p ⟨i.val,by omega⟩) *
        tiPolynomialState n t p ⟨j.val,by omega⟩) := by
  have h : ((Real.sqrt 2 : ℂ)⁻¹)^2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [ti_state_first n t p i, ti_state_first n t p j, star_mul, star_inv₀,
    Complex.star_def, Complex.conj_ofReal]
  change star (p i) * p j = _
  calc
    _ = 2 * ((Real.sqrt 2 : ℂ)⁻¹)^2 * (star (p i) * p j) := by rw [h]; ring
    _ = _ := by simp only [Complex.star_def]; ring

/-- The displacement in (25) recovers a subdiagonal trace. It agrees
with the positive coefficient for a symmetric Laurent polynomial. -/
theorem correlation_trace (t : ℕ) (p : Fin n → ℂ) (d : ℕ) :
    correlation (n := n) (tiPolynomialState n t p) d = genTrace (gramOuter p) (-(d : ℤ)) := by
  symm
  unfold genTrace correlation
  rw [← sum_product', ← sum_filter, Finset.mul_sum]
  refine sum_bij (fun e he => (⟨n-1-e.1.val, ?_⟩ : Fin (n-d))) ?_ ?_ ?_ ?_
  · have h := (mem_filter.mp he).2
    omega
  · intro e he
    exact mem_univ _
  · intro e he f hf h
    have h₁ := (mem_filter.mp he).2
    have h₂ := (mem_filter.mp hf).2
    have h₃ := congrArg Fin.val h
    dsimp only at h₃
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro m _
    refine ⟨(⟨n-1-m.val,by omega⟩,⟨n-1-m.val-d,by omega⟩),?_,?_⟩
    · refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,?_⟩
      dsimp only
      omega
    · apply Fin.ext
      dsimp only
      omega
  · intro e he
    have h := (mem_filter.mp he).2
    dsimp only
    rw [scaled_entry t]
    congr 4 <;> first | omega | (apply Fin.ext; dsimp only; omega)

end Qatlib.Papers.OrderedSearch06.MainResults.Trajectory
