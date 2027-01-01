/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.FirstOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Confinement to the unique symmetric well before the split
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

/-- The zero of the half-angle distance identifies the physical position
even if the limiting cotangent vanishes. -/
theorem dev_zero (hu : u ∈ Set.Icc (0:ℝ) 1) (he : dev u z = 0) : u = home z := by
  have hh := congrArg (fun t => t^2) (sub_eq_zero.mp he)
  change (√u)^2 = (z*√(1-u))^2 at hh
  rw [sq_sqrt hu.1,mul_pow,sq_sqrt (sub_nonneg.mpr hu.2)] at hh
  rw [home,eq_div_iff (by positivity : 1+z^2 ≠ 0)]
  linarith only [hh]

/-- A symmetric-phase scalar minimizer is unique, including zero stiffness. -/
theorem Single.unique (h : Single s z) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (he : valley s u = valley s (home z)) : u = home z := by
  apply dev_zero hu (z := z)
  by_contra hh
  have ht := h.form hu
  rw [he,h.minimum,sub_self,zero_mul] at ht
  have hc := sub_pos.mpr h.time.2
  have hp := sq_pos_of_ne_zero hh
  have hk := fourth_pos h.pos
  have hd := mul_nonneg h.stable (second_nonneg ⟨h.pos.le,h.top⟩
    (sqrt_nonneg u) (sqrt_nonneg (1-u)))
  exact (mul_pos (mul_pos (sq_pos_of_pos hc) hp)
    (add_pos_of_pos_of_nonneg (mul_pos hk hp) hd)).ne' ht.symm

/-- Continuous dependence of the stiffness polynomial. -/
theorem stiffness_limit (hz : Tendsto Z U (𝓝 z)) :
    Tendsto (fun n => stiffness (Z n)) U (𝓝 (stiffness z)) :=
  ((hz.pow 4).add ((hz.pow 2).const_mul 4)).sub tendsto_const_nhds

/-- Every sequence of symmetric parameters has a symmetric limiting pair. -/
theorem symmetric_limit (h : ∀ᶠ n in U, Single (S n) (Z n)) :
    ∃ s z, Single s z ∧ Tendsto S U (𝓝 s) ∧ Tendsto Z U (𝓝 z) := by
  obtain ⟨s,hs,hs'⟩ := compact_limit (S := S) (a := 0) (b := critical)
    (h.mono fun _ e => ⟨e.start,e.stop⟩)
  obtain ⟨z,hz,hz'⟩ := compact_limit (S := Z) (a := rootAtSplit) (b := 1)
    (h.mono fun _ e => ⟨e.floor,e.top⟩)
  have ht : s < 1 := by linarith only [hs.2,critical_bracket.2]
  have hd := ge_of_tendsto (stiffness_limit hz') (h.mono fun _ e => e.stable)
  refine ⟨s,z,⟨hs.1,hs.2,hz.1,hz.2,?_,hd⟩,hs',hz'⟩
  have hh := hs'.div (tendsto_const_nhds.sub hs') (sub_pos.mpr ht).ne'
  exact tendsto_nhds_unique ((hz'.pow 4).add ((hh.const_mul 2).mul (hz'.pow 3)))
    (tendsto_const_nhds.congr' (h.mono fun _ e => e.equation.symm))

/-- Every low layer converges to the symmetric minimum at leading order. -/
theorem Low.symmetric (hi : Low U S X I) (g : Setup U S X)
    (h : ∀ᶠ n in U, Single (S n) (Z n)) (hv : Single s z)
    (hs : Tendsto S U (𝓝 s)) (hz : Tendsto Z U (𝓝 z)) :
    Tendsto (fun n => pos n (I n)) U (𝓝 (home z)) := by
  obtain ⟨u,hu,hu'⟩ := grid_limit (hi.mono fun _ e => e.1)
  have he := hi.vanish (A := origin Z) g ((h.and g.modes).mono fun _ e => e.1.trial e.2)
  have ht := ((valley_limit hs hu').sub (valley_limit hs (home_limit hz))).div
    (tendsto_const_nhds.sub hs) (sub_pos.mpr hv.time.2).ne'
  have hg := tendsto_nhds_unique ht he
  have hm := sub_eq_zero.mp ((div_eq_zero_iff.mp hg).resolve_right (sub_pos.mpr hv.time.2).ne')
  rwa [← hv.unique hu hm]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
