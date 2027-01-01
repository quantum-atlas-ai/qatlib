/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Potential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Analytic parameters attached to the two physical phases
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open Bifurcation
variable {x : ℝ}

/-- Distance in half-angle coordinates, vanishing at the indicated well. -/
def dev (u z : ℝ) := √u-z*√(1-u)

/-- Leaf position belonging to a nonnegative half-angle cotangent. -/
def home (z : ℝ) := z^2/(1+z^2)

/-- Imbalance discriminant in the symmetric phase. -/
def stiffness (z : ℝ) := z^4+4*z^2-1

/-- Symmetric potential minimum in the units of Eq. (45). -/
def symmetricValue (z : ℝ) := z*(z^2+3)/(2*(1+z^2))

/-- Exchanged minima in the units of Eq. (45). -/
def splitValue (x y : ℝ) := (1+x*y)/(2*(x+y))

/-- Parameters of the unsplit minimum including the critical point. -/
structure Single (s z : ℝ) : Prop where
  /-- The path starts at zero. -/
  start : 0 ≤ s
  /-- Interpolation lies before the split or at it. -/
  stop : s ≤ critical
  /-- Positive lower bound on the cotangent. -/
  floor : rootAtSplit ≤ z
  /-- Upper bound on the cotangent. -/
  top : z ≤ 1
  /-- Stationarity in the common coordinate. -/
  equation : z^4+2*(s/(1-s))*z^3 = 1
  /-- Nonnegativity of the quadratic stiffness. -/
  stable : 0 ≤ stiffness z

/-- Parameters of the two exchanged minima, with the smaller cotangent first. -/
structure Twin (s x y : ℝ) : Prop where
  /-- Time lies at or beyond the critical point. -/
  start : critical ≤ s
  /-- The transverse parameter stays positive. -/
  stop : s < 1
  /-- Both coordinates are positive. -/
  pos : 0 < x
  /-- A convention selecting the first of the two wells. -/
  order : x ≤ y
  /-- The second coordinate is at most one. -/
  top : y ≤ 1
  /-- The stationary sum and product lie on the unit circle. -/
  circle : (x+y)^2+(x*y)^2 = 1
  /-- The path ratio determines their ratio. -/
  equation : (1-s)*(x+y) = s*(x*y)

/-- Before the split the cotangent is bounded away from zero. -/
theorem Single.pos (h : Single s z) : 0 < z := root_pos.trans_le h.floor

/-- The time parameter in the first phase is in the domain of the row expansion. -/
theorem Single.time (h : Single s z) : s ∈ Set.Ico (0:ℝ) 1 :=
  ⟨h.start,by linarith only [h.stop,critical_bracket.2]⟩

/-- The time parameter in the second phase is in the domain of the row expansion. -/
theorem Twin.time (h : Twin s x y) : s ∈ Set.Ico (0:ℝ) 1 :=
  ⟨by linarith only [h.start,critical_bracket.1],h.stop⟩

/-- Both phases together cover every preterminal parameter. -/
theorem phases (hs : s ∈ Set.Ico (0:ℝ) 1) : (∃ z, Single s z) ∨ (∃ x y, Twin s x y) := by
  rcases le_or_gt s critical with h|h
  · obtain ⟨z,hz,he,hd⟩ := symmetric_root (div_nonneg hs.1 (sub_pos.mpr hs.2).le)
      ((before_iff hs.2).mpr h)
    exact Or.inl ⟨z,hs.1,h,hz.1,hz.2,he,hd⟩
  obtain ⟨x,y,hx,hxy,hy,_,he,ht,_⟩ := after ⟨h,hs.2⟩
  refine Or.inr ⟨x,y,h.le,hs.2,hx,hxy.le,hy.le,he,?_⟩
  rw [ht,← mul_assoc,mul_div_cancel₀ _ (sub_pos.mpr hs.2).ne']

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
