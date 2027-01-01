/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.EdgeDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical gap from a polynomially controlled cut
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

open Real Coherent Tunneling Triple ActionRate Filter
open StrongField (clip)
open Tracking (position factor scale)
open scoped Topology

variable {n i j k q : ℕ} {s t u v a b c r θ φ : ℝ}
  {x : ℕ → ℝ} {l : Filter ℕ} {U : Ultrafilter ℕ}
  {I J P : ℕ → ℕ} {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

variable {L d σ H : ℝ}

/-- Two controlled amplitudes on a single edge give the required
gap estimate in the original unscaled energy units. -/
theorem edge_estimate (h : Mode q n s x) (hn : 128 ≤ n)
    (hi : i ≤ k) (hj : k < j) (hj' : j ≤ n) (hl : Large n x i) (hr : Large n x j)
    (h₁ : x k ≤ 2*exp (edgeExponent n r H))
    (h₂ : x (k+1) ≤ 2*exp (edgeExponent n r H)) :
    symGapAt q n s ≤ exp (-(n*r)+(16*H+8)*log n) := by
  have hp : 0 < n := by omega
  have ht : (128:ℝ) ≤ n := by exact_mod_cast hn
  let y := -edgeExponent n r H/n
  have hy : -(n*y) = edgeExponent n r H := by
    unfold y
    rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),neg_neg]
  rw [← hy] at h₁ h₂
  apply (h.upper_estimate hi hj hj' hl hr h₁ h₂).trans
  have hh : 128*(n:ℝ)^5 ≤ (n:ℝ)^6 := by
    rw [pow_succ (n:ℝ) 5,mul_comm]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  apply (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans_eq
  rw [show (n:ℝ)*(-2*y) = -(n*r)+(16*H+2)*log n by
    unfold edgeExponent at hy
    linarith only [hy],power_exp hp]
  congr 1
  push_cast
  ring

/-- The action median is approached at two consecutive grid points.
Both satisfy the same upper amplitude estimate. -/
theorem Frame.median_edge (hw : Wells q t θ φ)
    (hf : Frame q n s t (weight θ) (weight φ) x) (hc : Admissible (weight θ) (weight φ) c)
    (hr : Regularity q t (weight θ) (weight φ) c L)
    (hh : Suitable q t (weight θ) (weight φ) c L H) (h : Scale H n d)
    (hn : 1/(n:ℝ) ≤ c) {z : ℝ} (he : Corridor n (weight θ) (weight φ) z L d i j)
    (hz : z ∈ Set.Ioo (weight θ) (weight φ))
    (h₁ : primitive q t z-primitive q t (weight θ) = instantonAction q t θ φ/2)
    (h₂ : primitive q t (weight φ)-primitive q t z = instantonAction q t θ φ/2)
    (hg : endpointLoss L H+L ≤ log n) :
    let C := 2*exp (edgeExponent n (instantonAction q t θ φ) H)
    x (grid z n) ≤ C ∧ x (grid z n+1) ≤ C := by
  have hp : 0 < n := by have := h.1;omega
  obtain ⟨ha,hb⟩ := adjacent_error hp ((locations hw).1.1.trans hz.1).le
  have hi := he.2.1
  have hj := he.2.2.1
  exact ⟨hf.median_bound hw hc hr hh h hn he hi (by omega) hz h₁ h₂ ha hg,
    hf.median_bound hw hc hr hh h hn he (by omega) hj hz h₁ h₂ hb hg⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
