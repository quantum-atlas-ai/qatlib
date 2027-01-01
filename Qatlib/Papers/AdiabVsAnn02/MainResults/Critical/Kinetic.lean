/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Probe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Limiting kinetic cost of an interior quartic probe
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

/-- Continuity of the quartic test, including its zero endpoints. -/
theorem bump_limit (hu : Tendsto F U (𝓝 u)) :
    Tendsto (fun n => bump (F n)) U (𝓝 (bump u)) :=
  (tendsto_const_nhds.sub (hu.pow 2)).pow 2

/-- Limit of the even part of the central differences. -/
theorem even_limit (hu : Tendsto F U (𝓝 u)) (hh : Tendsto G U (𝓝 0)) :
    Tendsto (fun n => evenPart (F n) (G n)) U (𝓝 (evenPart u 0)) :=
  (tendsto_const_nhds.sub ((hu.pow 2).const_mul 6)).sub (hh.pow 2)

/-- Limit of the odd part of the central differences. -/
theorem odd_limit (hu : Tendsto F U (𝓝 u)) (hh : Tendsto G U (𝓝 0)) :
    Tendsto (fun n => oddPart (F n) (G n)) U (𝓝 (oddPart u 0)) :=
  ((hu.const_mul (-4)).mul (tendsto_const_nhds.sub (hu.pow 2))).add
    ((hu.const_mul 4).mul (hh.pow 2))

/-- The first difference drops out at this scale, while the second difference
retains the limiting physical span. -/
theorem Scale.kinetic_limit (h : Scale U D) (g : Setup U S X)
    (hi : ∀ᶠ n in U, I n ≤ n) (hs : Tendsto S U (𝓝 s))
    (ha : Tendsto (fun n => pos n (I n)) U (𝓝 a)) (hu : a ∈ Set.Ioo (0:ℝ) 1)
    (hl : Tendsto F U (𝓝 u)) (C : ℕ → Fin 2) :
    Tendsto (fun n => kinetic n (I n) (S n) (D n) (F n) (C n))
      U (𝓝 (5*((1-s)*span a)*evenPart u 0)) := by
  have he := ((g.interior_sum hi hs ha hu C).mul h.even).mul (even_limit hl h.step)
  have ho := ((g.interior_diff hi hs ha hu C).vanish h.odd).mul (odd_limit hl h.step)
  have ht := he.add ho
  rw [zero_mul,add_zero,mul_comm _ 5] at ht
  exact ht

/-- On the whole closed trial window a strict limiting comparison turns into
an eventual strict energy bound, including a contact approaching an endpoint. -/
theorem probe_lt (hu : Tendsto F U (𝓝 u)) (hv : Tendsto G U (𝓝 v)) (hw : Tendsto H U (𝓝 w))
    (he : ∀ᶠ n in U, Z n*bump (F n) ≤ G n*bump (F n)+H n)
    (hm : v*bump u+w < r*bump u) :
    ∀ᶠ n in U, Z n < r := by
  have hh := ((hv.mul (bump_limit hu)).add hw).eventually_lt
    ((bump_limit hu).const_mul r) hm
  filter_upwards [hh,he] with n hn hz
  exact lt_of_mul_lt_mul_right (hz.trans_lt hn) (show 0 ≤ bump (F n) from sq_nonneg _)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
