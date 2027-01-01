/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Endpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Action-median edge amplitudes with a polynomial loss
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

variable {z : ℝ}

/-- Half of the physical action enters each amplitude. -/
def edgeExponent (n : ℕ) (r H : ℝ) := -(n*r)/2+(8*H+1)*log n

/-- A single lattice site within one mesh step of the action median
admits a uniform upper bound on its normalized ground amplitude. -/
theorem Frame.median_bound (hw : Wells q t θ φ)
    (hf : Frame q n s t (weight θ) (weight φ) x) (hc : Admissible (weight θ) (weight φ) c)
    (hr : Regularity q t (weight θ) (weight φ) c L)
    (hh : Suitable q t (weight θ) (weight φ) c L H) (h : Scale H n d)
    (hn : 1/(n:ℝ) ≤ c) (he : Corridor n (weight θ) (weight φ) z L d i j)
    (hi : i ≤ k) (hj : k ≤ j) (hz : z ∈ Set.Ioo (weight θ) (weight φ))
    (h₁ : primitive q t z-primitive q t (weight θ) = instantonAction q t θ φ/2)
    (h₂ : primitive q t (weight φ)-primitive q t z = instantonAction q t θ φ/2)
    (hk : |position n k-z| ≤ 1/n) (hg : endpointLoss L H+L ≤ log n) :
    x k ≤ 2*exp (edgeExponent n (instantonAction q t θ φ) H) := by
  have hij := hi.trans hj
  have hu := wider hc.1 (he.inside hc hr.1 h.2.2.1 le_rfl hij).1
  have hv := wider hc.1 (he.inside hc hr.1 h.2.2.1 hij le_rfl).1
  have ht := wider hc.1 (he.inside hc hr.1 h.2.2.1 hi hj).1
  have hm : z ∈ band c := ⟨hc.wells.1.1.trans hz.1.le,hz.2.le.trans hc.wells.2.2⟩
  have ha := (abs_le.mp (endpoint_price hw.1.2 hc hr h hu hc.wells.1 hw.2.2.2.1.scaled
    he.2.2.2.2.2.1)).2
  have hb := (abs_le.mp (endpoint_price hw.1.2 hc hr h hv hc.wells.2 hw.2.2.2.2.scaled
    he.2.2.2.2.2.2)).1
  obtain ⟨hl,hs⟩ := abs_le.mp (median_price hw.1.2 hc hr h ht hm hk)
  apply (hf.core hw hc hr hh h hn he hi hj).trans
  rw [two_mul,edgeExponent]
  apply add_le_add
  · exact exp_le_exp.mpr (by linarith only [ha,hl,hg,congrArg (fun u => (n:ℝ)*u) h₁])
  exact exp_le_exp.mpr (by linarith only [hb,hs,hg,congrArg (fun u => (n:ℝ)*u) h₂])

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
