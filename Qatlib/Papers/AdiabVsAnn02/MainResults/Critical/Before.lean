/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Coercive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The full moving-row estimate up to and including the critical parameter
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
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {L K P : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- Every low physical layer remains within a bounded number of scaled
widths of the symmetric minimum. This includes a size-dependent approach to zero stiffness. -/
theorem Low.near_single (hi : Low U S X I) (g : Setup U S X)
    (h : ∀ᶠ n in U, Single (S n) (Z n)) (hv : Single s z)
    (hs : Tendsto S U (𝓝 s)) (hz : Tendsto Z U (𝓝 z)) :
    Limited U (coord (unitScale (spring Z)) (origin Z) I) := by
  have ht := home_open hv.pos
  have hl := symmetric_local g h hv hs hz
  have hd := (spring_bounds hz g.large).1
  have he := hd.upper g hs hv.time.2 (home_limit hz) ht hl
  obtain ⟨r,hr⟩ := hi.ceiling hd hs hv.time.2 he
  obtain ⟨hp,hq⟩ := hv.continuous hs hz (hi.symmetric g h hv hs hz) ht
  have hh := hv.coefficients ht
  have hg := (g.secants hs hv.time.2 (origin Z) (fun n => pos n (I n))).mul
    (aspect_bound U (spring Z))
  apply symmetric_coercive (F := spring Z) (r := r) hp hq hh.1 hh.2 hg
  filter_upwards [hr,h,hi] with n hn h₁ h₂
  exact (symmetric_shape h₁ h₂.1).symm.trans_le hn

/-- All moving rows in the first phase obey the required dimensionless
bounds, uniformly through the critical point. -/
theorem Interval.before (g : Interval U S X I J P)
    (h : ∀ᶠ n in U, Single (S n) (Z n)) (C : ℕ → Fin 2) :
    BoundedRow U S X I J P C := by
  obtain ⟨s,z,hv,hs,hz⟩ := symmetric_limit h
  have hd := (spring_bounds hz g.setup.large).1
  exact g.interior hd hs hv.time.2 (home_limit hz) (home_open hv.pos) C
    (symmetric_local g.setup h hv hs hz)
    (g.left.near_single g.setup h hv hs hz) (g.right.near_single g.setup h hv hs hz)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
