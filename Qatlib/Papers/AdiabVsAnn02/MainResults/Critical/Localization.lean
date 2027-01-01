/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Interior comparison from localization of all low layers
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

/-- The moving-layer comparison reduces to proving that two low layers
lie at bounded scaled distance from the same interior center. -/
theorem Interval.interior (g : Interval U S X I J P) (h : Scale U D)
    (hs : Tendsto S U (𝓝 s)) (ht : s < 1)
    (ha : Tendsto A U (𝓝 a)) (hu : a ∈ Set.Ioo (0:ℝ) 1) (C : ℕ → Fin 2)
    (hp : LocalPotential U S D A)
    (hi : Limited U (coord D A I)) (hj : Limited U (coord D A J)) :
    BoundedRow U S X I J P C := by
  have hh := h.middle g.inside hi hj
  have hv := h.position ha hh
  have hl := g.setup.interior_left g.valid hs hv hu C
  have hr := g.setup.interior_diff g.valid hs hv hu C
  have hd := half_pos (mul_pos (sub_pos.mpr ht) (span_pos hu))
  have h₁ := h.upper g.setup hs ht ha hu hp
  have h₂ := g.left.both h hs ht h₁ (hp I (g.left.mono fun _ e => e.1) hi)
  apply row_budget h.positive _ (h.excess g.setup hs ht ha hu h₂ hp g.valid hh C) hr
    (h.between_cost hi hj hl hd) (g.between_drift hl hd)
  filter_upwards [hl.eventually (lt_mem_nhds hd)] with n hn
  exact (div_pos_iff_of_pos_right (size_pos n)).mp hn

/-- The physical width to energy ratio has bounded limit even in the critical regime. -/
theorem Scale.relative_bound (h : Scale U D) :
    Limited U (fun n => relative n (D n)) := by
  refine ⟨1,h.floor.mono fun _ he => ?_⟩
  obtain ⟨hl,hr⟩ := Critical.relative_bound he
  exact (abs_of_nonneg hl).trans_le hr

/-- Exact relation between a physical displacement and its scaled coordinate. -/
theorem displacement (hd : 0 < d) (n : ℕ) (u a : ℝ) :
    scaled n d a u*relative n d = (u-a)/d := by
  have hw := width_pos n hd
  rw [scaled,relative,← mul_div_assoc,div_mul_cancel₀ _ hw.ne']

/-- A bounded scaled coordinate gives a bounded displacement in energy units. -/
theorem Scale.offset (h : Scale U D) (hi : Limited U (coord D A I)) :
    Limited U (fun n => (pos n (I n)-A n)/D n) := by
  apply (hi.mul h.relative_bound).congr
  exact h.positive.mono fun n hd => displacement hd n _ _

/-- Away from the split on the chosen scale, the same displacement is negligible. -/
theorem Scale.offset_zero (h : Scale U D) (hi : Limited U (coord D A I))
    (hr : Tendsto (fun n => relative n (D n)) U (𝓝 0)) :
    Tendsto (fun n => (pos n (I n)-A n)/D n) U (𝓝 0) := by
  apply (hi.vanish hr).congr'
  exact h.positive.mono fun n hd => displacement hd n _ _

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
