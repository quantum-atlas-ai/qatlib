/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Lie
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common core for the generator of the fixed target
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}

/-- The shift of the total generator maps the common domain
onto itself, since each inverse preserves individual channels. -/
theorem shift_onto (w : Domain) : ∃ f : Domain, f - total f = w := by
  induction w using DFinsupp.induction with
  | h0 => exact ⟨0,by simp⟩
  | ha i b w _ _ ih =>
    obtain ⟨u,hu⟩ := Wall.onto b
    obtain ⟨v,hv⟩ := ih
    refine ⟨DFinsupp.single i u + v,?_⟩
    rw [map_add,add_sub_add_comm,hv]
    have ht : total (DFinsupp.single i u) = DFinsupp.single i (fieldOp (width i) u) :=
      stack_one _ _ _
    rw [ht,← DFinsupp.single_sub,hu]

/-- The shifted range of the domain is dense in the full space. -/
theorem dense_shift : DenseRange (fun f : Domain => embed f - embed (total f)) := by
  refine dense.mono ?_
  rintro _ ⟨w,rfl⟩
  obtain ⟨u,hu⟩ := shift_onto w
  exact ⟨u,by dsimp only; rw [← map_sub,hu]⟩

/-- A skew generator derivative gives an exact squared norm
identity for its graph. -/
theorem shift_sq (h : Moves evolution z v) : ‖z-v‖^2 = ‖z‖^2 + ‖v‖^2 := by
  have hh := skew_pair target_data.1 h h
  have he := congrArg (RCLike.re (K := ℂ)) hh
  rw [map_add,map_zero,inner_re_symm v z] at he
  rw [norm_sub_sq (𝕜 := ℂ)]
  linarith

/-- Strong graph approximation of the target by common-domain
test vectors within the same fixed space. -/
theorem approximate (h : Moves evolution z v) (he : 0 < ε) :
    ∃ u, dist z (embed u) < ε ∧ dist v (embed (total u)) < ε := by
  obtain ⟨u,hu⟩ := Metric.denseRange_iff.mp dense_shift (z-v) ε he
  have ht := target_data.1
  rw [sum_eq] at ht
  have hx : Moves evolution (z-embed u) (v-embed (total u)) := by
    unfold Moves at h ⊢
    simp only [map_sub]
    exact h.sub (ht.2.2.2 u)
  rw [dist_eq_norm,sub_sub_sub_comm] at hu
  have hb := (sq_lt_sq₀ (norm_nonneg _) he.le).mpr hu
  rw [shift_sq hx] at hb
  refine ⟨u,?_⟩
  rw [dist_eq_norm,dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) he.le,
    ← sq_lt_sq₀ (norm_nonneg _) he.le]
  exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) hb,
    lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) hb⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
