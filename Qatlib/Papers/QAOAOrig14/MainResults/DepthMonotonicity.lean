/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Monotonicity of the optimized QAOA objective

[FarhiGoldstoneGutmann2014QAOA], Eqs. (6)–(9)
([arXiv:1411.4028v1](https://arxiv.org/html/1411.4028v1#S1)).
An alternating word applies a cost isometry and then a mixer isometry at
each depth. The allowed angle pairs include zero. Appending the pair of
identity operations preserves the state, so the sets of attainable
objective values are nested. Norm preservation bounds their suprema.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Qatlib.Papers.QAOAOrig14.MainResults

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Apply each cost phase and mixer in circuit order. -/
def alternatingState (cost mixer : ℝ → E →ₗᵢ[ℂ] E)
    (angles : List (ℝ × ℝ)) (initial : E) : E :=
  angles.foldl (fun state θ => mixer θ.2 (cost θ.1 state)) initial

/-- The alternating word preserves the initial-state norm. -/
theorem alternating_state_norm (cost mixer : ℝ → E →ₗᵢ[ℂ] E)
    (angles : List (ℝ × ℝ)) (initial : E) :
    ‖alternatingState cost mixer angles initial‖ = ‖initial‖ := by
  induction angles generalizing initial with
  | nil => rfl
  | cons θ angles ih =>
    change ‖alternatingState cost mixer angles (mixer θ.2 (cost θ.1 initial))‖ = ‖initial‖
    rw [ih, LinearIsometry.norm_map, LinearIsometry.norm_map]

/-- Appending the zero-angle layer leaves the circuit state unchanged. -/
theorem alternating_state_append_zero (cost mixer : ℝ → E →ₗᵢ[ℂ] E)
    (hc : cost 0 = LinearIsometry.id) (hm : mixer 0 = LinearIsometry.id)
    (angles : List (ℝ × ℝ)) (initial : E) :
    alternatingState cost mixer (angles ++ [(0, 0)]) initial =
      alternatingState cost mixer angles initial := by
  simp [alternatingState, List.foldl_append, hc, hm]

/-- The attainable objective values at depth `p` for the given angle domain. -/
def attainableValues (cost mixer : ℝ → E →ₗᵢ[ℂ] E) (objective : E →L[ℂ] E)
    (allowed : Set (ℝ × ℝ)) (initial : E) (p : ℕ) : Set ℝ :=
  { v | ∃ angles : List (ℝ × ℝ), angles.length = p ∧ (∀ θ ∈ angles, θ ∈ allowed) ∧
    v = (⟪alternatingState cost mixer angles initial,
      objective (alternatingState cost mixer angles initial)⟫_ℂ).re }

/-- Padding by an identity layer embeds one depth's attainable values in the next. -/
theorem attainable_values_subset_succ (cost mixer : ℝ → E →ₗᵢ[ℂ] E)
    (objective : E →L[ℂ] E) (allowed : Set (ℝ × ℝ)) (initial : E) (p : ℕ)
    (hc : cost 0 = LinearIsometry.id) (hm : mixer 0 = LinearIsometry.id)
    (hz : (0, 0) ∈ allowed) :
    attainableValues cost mixer objective allowed initial p ⊆
      attainableValues cost mixer objective allowed initial (p + 1) := by
  rintro v ⟨angles, hlen, hall, hv⟩
  refine ⟨angles ++ [(0, 0)], by simp [hlen], ?_, ?_⟩
  · intro θ hθ
    rcases List.mem_append.mp hθ with hθ | hθ
    · exact hall θ hθ
    · obtain rfl := List.mem_singleton.mp hθ
      exact hz
  · simpa only [alternating_state_append_zero cost mixer hc hm] using hv

/-- The optimal objective is the supremum over the allowed words of the fixed depth. -/
noncomputable def optimalValue (cost mixer : ℝ → E →ₗᵢ[ℂ] E) (objective : E →L[ℂ] E)
    (allowed : Set (ℝ × ℝ)) (initial : E) (p : ℕ) : ℝ :=
  sSup (attainableValues cost mixer objective allowed initial p)

/-- With zero angles available, increasing the QAOA depth cannot decrease its optimum. -/
theorem optimal_value_monotone (cost mixer : ℝ → E →ₗᵢ[ℂ] E)
    (objective : E →L[ℂ] E) (allowed : Set (ℝ × ℝ)) (initial : E)
    (hc : cost 0 = LinearIsometry.id) (hm : mixer 0 = LinearIsometry.id)
    (hz : (0, 0) ∈ allowed) :
    Monotone (optimalValue cost mixer objective allowed initial) := by
  have hnonempty (p : ℕ) : (attainableValues cost mixer objective allowed initial p).Nonempty := by
    refine ⟨_, List.replicate p (0, 0), List.length_replicate, ?_, rfl⟩
    intro θ hθ
    simpa [(List.mem_replicate.mp hθ).2] using hz
  have hbounded (p : ℕ) : BddAbove (attainableValues cost mixer objective allowed initial p) := by
    refine ⟨‖initial‖ * (‖objective‖ * ‖initial‖), ?_⟩
    rintro v ⟨angles, _, _, rfl⟩
    let state := alternatingState cost mixer angles initial
    have hs : ‖state‖ = ‖initial‖ := alternating_state_norm cost mixer angles initial
    change (⟪state, objective state⟫_ℂ).re ≤ _
    calc
      _ ≤ ‖⟪state, objective state⟫_ℂ‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ ≤ ‖state‖ * ‖objective state‖ := norm_inner_le_norm _ _
      _ ≤ ‖state‖ * (‖objective‖ * ‖state‖) :=
        mul_le_mul_of_nonneg_left (objective.le_opNorm state) (norm_nonneg _)
      _ = _ := by rw [hs]
  apply monotone_nat_of_le_succ
  intro p
  exact csSup_le_csSup (hbounded (p + 1)) (hnonempty p)
    (attainable_values_subset_succ cost mixer objective allowed initial p hc hm hz)

end Qatlib.Papers.QAOAOrig14.MainResults
