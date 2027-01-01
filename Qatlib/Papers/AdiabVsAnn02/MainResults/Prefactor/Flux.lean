/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Propagation
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.PeakAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A polynomially accurate flux bound across all cuts between the peaks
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

/-- Exponential charge for a cut, with its logarithmic loss displayed. -/
def charge (n : ℕ) (S H : ℝ) := exp (n*S+(8*H+5)*log n)

/-- Transfer a polynomially weighted amplitude estimate to an edge
flux bound. The cost of the kinetic prefactor is at most one power. -/
theorem charge_flux (h : Mode q n s x) (hi : i ≤ n) (hj : j ≤ n) (hk : k < n)
    (hf : 1/(n:ℝ) ≤ hopping n k s)
    (he : x i*x j ≤ (n:ℝ)^3*exp (n*r+(8*H+1)*log n)*(x k*x (k+1))) :
    (x i*x j)^2 ≤ charge n r H*flux n s x k := by
  have hn : 0 < n := by have := h.1;omega
  have hy := (mul_le_of_le_one_right (h.pos hi).le (h.unit hj)).trans (h.unit hi)
  have hp := mul_pos (h.pos hk.le) (h.pos hk)
  have ht : x k*x (k+1) ≤ (n:ℝ)*flux n s x k := by
    rw [flux,← mul_assoc]
    exact le_mul_of_one_le_left hp.le ((div_le_iff₀' (by positivity : (0:ℝ) < n)).mp hf)
  rw [sq]
  apply (mul_le_of_le_one_right (mul_pos (h.pos hi) (h.pos hj)).le hy).trans
  apply he.trans
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (n:ℝ)^3*exp _)).trans_eq
  have hs : charge n r H = (n:ℝ)^4*exp (n*r+(8*H+1)*log n) := by
    rw [charge,power_exp hn]
    congr 1
    push_cast
    ring
  rw [hs]
  ring

/-- For two peaks within the fixed band, the exponential profile
costs one action and the two explicitly logarithmic endpoint losses. -/
theorem Frame.charge (hw : Wells q t θ φ)
    (hf : Frame q n s t (weight θ) (weight φ) x)
    (hr : Regularity q t (weight θ) (weight φ) (margin (weight θ) (weight φ)) L)
    (hh : Suitable q t (weight θ) (weight φ) (margin (weight θ) (weight φ)) L H)
    (h : Scale H n d) (hn : 1/(n:ℝ) ≤ margin (weight θ) (weight φ))
    (hl : 2*areaConstant q t (weight θ) (weight φ) L ≤ log n)
    (hi : Peak n x i) (hj : Peak n x j)
    (hu : position n i ∈ band (2*margin (weight θ) (weight φ)))
    (hv : position n j ∈ band (2*margin (weight θ) (weight φ)))
    (hik : i ≤ k) (hkj : k < j) (hk : 1/(n:ℝ) ≤ hopping n k s) :
    (x i*x j)^2 ≤ Prefactor.charge n (instantonAction q t θ φ) H*flux n s x k := by
  have hc := admissible hw
  have hm := hf.2.1
  have hu' := wider hc.1 hu
  have hv' := wider hc.1 hv
  have h₁ := hf.action_bound hw hr hi hj hu' hv'
  have h₂ := (abs_le.mp (travel_loss q t h (show |(1:ℝ)| = 1 by norm_num) hc hu')).1
  have h₃ := (abs_le.mp (travel_loss q t h (show |(1:ℝ)| = 1 by norm_num) hc hv')).2
  have hk' := hkj.trans_le hj.1
  apply charge_flux hm hi.1 hj.1 hk' hk
  apply (hf.propagate hw hc hr hh h hn hj.1 hik hkj hu hv).trans
  apply mul_le_mul_of_nonneg_right _ (mul_pos (hm.pos hk'.le) (hm.pos hk')).le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  linarith only [h₁,h₂,h₃,hl]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
