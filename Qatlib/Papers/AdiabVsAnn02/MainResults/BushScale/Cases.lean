/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Basin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Interior localization data on both sides of the bifurcation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {K P Q : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- Symmetric minima give a common localization window right through the split. -/
theorem single_basin (g : Setup U S X) (h : ∀ᶠ n in U, Single (S n) (Z n))
    (hv : Single s z) (hs : Tendsto S U (𝓝 s)) (hz : Tendsto Z U (𝓝 z)) :
    Basin U S (unitScale (spring Z)) (origin Z) X s (home z) :=
  ⟨g,(spring_bounds hz g.large).1,hs,hv.time.2,home_limit hz,home_open hv.pos,
    symmetric_local g h hv hs hz,fun _ hi => hi.near_single g h hv hs hz⟩

/-- The first of the exchanged minima carries the localized low layers. -/
theorem twin_basin (g : Setup U S X) (h : ∀ᶠ n in U, Twin (S n) (X₀ n) (Y₀ n))
    (hv : Twin s x y) (hs : Tendsto S U (𝓝 s)) (hx : Tendsto X₀ U (𝓝 x))
    (hy : Tendsto Y₀ U (𝓝 y)) :
    Basin U S (unitScale (separation X₀ Y₀)) (origin X₀) X s (home x) :=
  ⟨g,(split_bounds h g.large).1,hs,hv.stop,home_limit hx,home_open hv.pos,
    split_local g h hv hs hx hy,fun _ hi => hi.near_twin g h hv hs hx hy⟩

/-- The stiffness vanishes exactly at the known critical cotangent. -/
theorem critical_stiffness : stiffness rootAtSplit = 0 := by
  have he : rootAtSplit^2 = productAtSplit := sq_sqrt product_pos.le
  rw [stiffness,show rootAtSplit^4 = (rootAtSplit^2)^2 by ring,he,product_identity,sub_self]

/-- The known critical point is an admissible symmetric configuration. -/
theorem critical_single : Single critical rootAtSplit := by
  refine ⟨by linarith only [critical_bracket.1],le_rfl,le_rfl,
    by linarith only [root_bracket.2],?_,critical_stiffness.ge⟩
  have hp := root_pos
  have he : critical = 2/(rootAtSplit+2) := by
    unfold critical ratioAtSplit;field_simp
  have hf : critical/(1-critical) = 2/rootAtSplit := by
    rw [div_eq_div_iff (show 1-critical ≠ 0 by linarith only [critical_bracket.2]) hp.ne']
    rw [he]
    field_simp
    ring
  rw [hf]
  have hh : 2*(2/rootAtSplit)*rootAtSplit^3 = 4*rootAtSplit^2 := by field_simp;norm_num
  rw [hh]
  exact sub_eq_zero.mp critical_stiffness

/-- At the critical point the width uses exactly the inverse cube-root energy. -/
theorem critical_basin (g : Setup U (fun _ => critical) X) :
    Basin U (fun _ => critical) core (fun _ => home rootAtSplit) X critical (home rootAtSplit) := by
  have he : unitScale (spring (fun _ => rootAtSplit)) = core := by
    funext n
    simp [unitScale,level,spring,critical_stiffness,max_eq_left (core_pos n).le]
  have hh := single_basin (Z := fun _ => rootAtSplit) g (Eventually.of_forall fun _ => critical_single)
    critical_single tendsto_const_nhds tendsto_const_nhds
  rw [he] at hh
  exact hh

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
