/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Variational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ground energy in an interior localization window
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

/-- Locate one low layer by maximizing both transformed amplitudes. -/
theorem exists_low (g : Setup U S X) : ∃ I, Low U S X I := by
  have he : ∀ᶠ n in U, ∃ b i, Peak n (S n) (X n) b i := by
    filter_upwards with n
    obtain ⟨b,i,hi,hh⟩ := maximize (Critical.amplitude n (S n) (X n)) (Nat.zero_le n)
    have hv := hi.2
    exact ⟨b,i,hv,hh _ _ hi,hh _ _ ⟨Nat.zero_le _,by omega⟩,fun hl => hh _ _ ⟨Nat.zero_le _,hl⟩⟩
  obtain ⟨C,hc⟩ := select he
  obtain ⟨I,hi⟩ := select hc
  exact ⟨I,g.low hi⟩

/-- The interior localization data used for both gap estimates. -/
structure Basin (U : Ultrafilter ℕ) (S D A : ℕ → ℝ) (X : ℕ → Shape) (s a : ℝ) : Prop where
  /-- Moving physical ground states. -/
  setup : Setup U S X
  /-- Admissible fluctuation scale. -/
  scale : Scale U D
  /-- Limiting time. -/
  time : Tendsto S U (𝓝 s)
  /-- The limiting time is strictly preterminal. -/
  before : s < 1
  /-- Limiting center. -/
  center : Tendsto A U (𝓝 a)
  /-- The center is in the open physical interval. -/
  interior : a ∈ Set.Ioo (0:ℝ) 1
  /-- Bounded local energy response. -/
  localBound : LocalPotential U S D A
  /-- All low layers lie within bounded scaled distance of the center. -/
  confined : ∀ I, Low U S X I → Limited U (coord D A I)

/-- The normalized energy offset stays bounded in both directions. -/
theorem Basin.ground (h : Basin U S D A X s a) : Limited U (cost S D A X) := by
  obtain ⟨I,hi⟩ := exists_low h.setup
  have he := h.scale.upper h.setup h.time h.before h.center h.interior h.localBound
  exact hi.both h.scale h.time h.before he
    (h.localBound I (hi.mono fun _ e => e.1) (h.confined I hi))

/-- The corrected row energy excess is bounded at all moving interior indices
within a bounded number of widths. -/
theorem Basin.excess (h : Basin U S D A X s a) (hi : ∀ᶠ n in U, I n ≤ n)
    (hz : Limited U (coord D A I)) (C : ℕ → Fin 2) :
    Limited U (fun n => (site n (I n) (S n) (C n)-energy n (S n) (X n))/D n) :=
  h.scale.excess h.setup h.time h.before h.center h.interior h.ground h.localBound hi hz C

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
