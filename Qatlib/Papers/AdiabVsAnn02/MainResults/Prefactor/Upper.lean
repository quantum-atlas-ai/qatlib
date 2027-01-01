/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.EdgeGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A polynomially accurate trial cut at a genuine balancing time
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

/-- Every sequence of balancing pairs eventually obeys the same
polynomial bound on the physical gap. -/
theorem balanced_upper (hw : Wells q t θ φ) (hq : 3 ≤ q)
    (hr : Regularity q t (weight θ) (weight φ) (margin (weight θ) (weight φ)) L)
    (hh : Suitable q t (weight θ) (weight φ) (margin (weight θ) (weight φ)) L H)
    (hU : (U : Filter ℕ) ≤ atTop)
    (hp : ∀ᶠ n in U, Pair q n (S n) (X n) (I n) (J n)) :
    ∀ᶠ n : ℕ in U, symGapAt q n (S n) ≤
      exp (-(n*instantonAction q t θ φ)+(16*H+8)*log n) := by
  obtain ⟨z,hz,h₁,h₂⟩ := median hw
  obtain ⟨_,hi,hj⟩ := pair_limit hw hq hU hp
  have hc := admissible hw
  have hm := grid_limit hU ((locations hw).1.1.trans hz.1).le
  have hF := pair_frame hw hq hU hp
  have h₃ := (mesh hU 1).eventually (gt_mem_nhds hc.1)
  have h₄ := (corridor_eventually hc hr.1 hh.1 hz).filter_mono hU
  have h₅ := (log_absorb (endpointLoss L H+L)).filter_mono hU
  filter_upwards [hp,hF,h₃,h₄,h₅,(scale_eventually hh.1).filter_mono hU,
    order_limit hi hm hz.1,order_limit hm hj hz.2] with n h hf hn he hg hs ha hb
  obtain ⟨i,j,he⟩ := he
  have hv := hf.median_edge hw hc hr hh hs (le_of_lt hn) he hz h₁ h₂ hg
  exact edge_estimate h.1 (by have := hf.1;omega) ha.le hb h.2.2.1.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2 hv.1 hv.2

/-- The continuous path minimum also has the exact action with only
a polynomial loss on the upper side. -/
theorem upper_minimum (hw : Wells q t θ φ) (hq : 3 ≤ q)
    (hr : Regularity q t (weight θ) (weight φ) (margin (weight θ) (weight φ)) L)
    (hh : Suitable q t (weight θ) (weight φ) (margin (weight θ) (weight φ)) L H) :
    ∀ᶠ n : ℕ in atTop, symGap q n ≤
      exp (-(n*instantonAction q t θ φ)+(16*H+8)*log n) := by
  apply all_limits
  intro U hU
  obtain ⟨S,hs⟩ := ActionRate.select ((pair_exists hq).filter_mono hU)
  obtain ⟨X,hx⟩ := ActionRate.select hs
  obtain ⟨I,hi⟩ := ActionRate.select hx
  obtain ⟨J,hp⟩ := ActionRate.select hi
  filter_upwards [hp,balanced_upper hw hq hr hh hU hp] with n h he
  exact (minimum_le q n ⟨h.1.time.1,h.1.time.2.le⟩).trans he

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
