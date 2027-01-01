/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.TableOne
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Independent final transfers without removing the other oracle terms

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

variable {C B : Finset (Vertex m)}

/-- The two marked potentials coincide on input supported in a row
where they agree. -/
theorem shifted_agree (ha : ∀ v ∈ rows R, v ∈ F ↔ v ∈ C) (hs : B ⊆ rows R) (γ : ℝ) :
    shifted F γ (uniform B) = shifted C γ (uniform B) := by
  have he : op (oracle F) (uniform B) = op (oracle C) (uniform B) := by
    ext1 v
    by_cases hv : v ∈ B
    · simp only [oracle_at,ha v (hs hv)]
    simp [oracle_at,uniform,ind_at,hv]
  rw [shifted_act,shifted_act,he]

/-- The sharp finite transfer bound still holds with all marks in the
other cliques present. -/
theorem Layout.local_transfer (h : Layout R C k) (hm : 0 < m) (hp : 0 < R.card)
    (hk : 0 < k) (ha : ∀ v ∈ rows R, v ∈ F ↔ v ∈ C) (γ : ℝ) :
    leg F γ (lastTime m k) (uniform (rows R)) (uniform C) ≤ lastError m k γ := by
  have ht : 0 ≤ lastTime m k := by unfold lastTime ρ; positivity
  obtain ⟨hr,hb⟩ := row_norms hm hp
  obtain ⟨hf,hf'⟩ := h.mark_norms hk hp
  unfold leg lastError
  apply transfer ht (last_clock hm hk)
  · rw [shifted_agree ha (show rows R ⊆ rows R from le_rfl),h.last_rows hk]
    exact (scaled_difference hr.le hb.le _).trans (le_add_of_nonneg_right (by positivity))
  · rw [shifted_agree ha h.subset,h.last_marks hm]
    refine (norm_add_le _ _).trans (add_le_add (scaled_difference hf.le hf'.le _) ?_)
    refine scaled_difference hf.le ?_ _
    rw [norm_smul,hr,mul_one,Complex.norm_real,Real.norm_eq_abs,lastCoupling,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (rho_pos hm).le)]
    exact lastCoupling_le hm (h.le hp)

/-- A normalized class in a single clique transfers to its own marks
at the physical final time. -/
theorem path_transfer {q : ℕ} (h : Layout R C k) (hm : q < m) (hr : R.card = 1)
    (hk : 0 < k) (ha : ∀ v ∈ rows R, v ∈ F ↔ v ∈ C)
    (hs : B ⊆ rows R) (hb : B.card = m-q) (γ : ℝ) :
    leg F γ (lastTime m k) (uniform B) (uniform C) ≤
      2*(ρ m * Real.sqrt q) + lastError m k γ := by
  have hp : 0 < R.card := hr.symm ▸ Nat.one_pos
  have hh := active_distance (q := q) hp hs (by omega)
    (by rw [rows_card,hr,hb,one_mul,one_mul]; omega)
  rw [norm_sub_rev] at hh
  exact propagate (generator_hermitian _ _) _ hh
    (h.local_transfer (by omega) hp hk ha γ)

end Qatlib.Papers.WongMultimark16.Search.Physical
