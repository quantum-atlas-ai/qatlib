/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.FixedDepth
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.GapTransfer

@[expose] public section

/-!
# Optimizing in the order of Section 8.6

The grid hypotheses are purely classical. They may be imposed on
arbitrarily large sizes for a fixed degree and depth. The degree
limit is taken at fixed angles before any optimization over angles
or limit in depth. A loss surviving normalization is essential.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular

open Filter Topology Sampling

variable {k p : ℕ} [NeZero k] {B : ℕ → ℝ} {b : ℝ}

/-- The optimized coefficient uses the supremum in Eq. (8.24).
No optimal angle pair or uniform convergence in the angles is
assumed. The overlap interval can vary with the degree. -/
theorem optimized_le (hb : Tendsto B atTop (𝓝 b))
    (hg : ∀ᶠ D in atTop, ∃ a d : ℝ, 0 < a ∧ a < d ∧ d < 1 ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ L, grids k D p L ρ a d (target k D (B D))) :
    best k p ≤ b := by
  apply ciSup_le
  rintro ⟨β,γ⟩
  have ht : Tendsto (fun D => (finiteValue k β γ D).re) atTop
      (𝓝 (infiniteValue k β γ).re) :=
    (Complex.continuous_re.tendsto _).comp (Hyper.degree_limit k β γ)
  apply le_of_tendsto_of_tendsto ht hb
  filter_upwards [eventually_gt_atTop (0:ℕ),hg] with D hD h
  obtain ⟨a,d,_,had,hd,hg'⟩ := h
  exact coefficient_le β γ hD had hd hg'

/-- A common strict upper bound along unboundedly many depths
suffices to rule out convergence of the optimized ratio to one. -/
theorem not_optimal {P : ℝ} (hP : 0 < P) (hloss : b < P)
    (hg : ∃ᶠ p : ℕ in atTop, ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 b) ∧
      ∀ᶠ D in atTop, ∃ a d : ℝ, 0 < a ∧ a < d ∧ d < 1 ∧
        ∀ ρ : ℝ, 0 < ρ → ∃ L, grids k D p L ρ a d (target k D (B D))) :
    ¬ Tendsto (fun p => best k p / P) atTop (𝓝 1) := by
  intro ht
  have hx : b / P < 1 := (div_lt_one hP).mpr hloss
  obtain ⟨p,⟨B,hB,hg'⟩,hp⟩ := (hg.and_eventually (ht.eventually (Ioi_mem_nhds hx))).exists
  exact (div_le_div_of_nonneg_right (optimized_le hB hg') hP.le).not_gt hp

/-- A classical energy cutoff at a fixed fraction of its normalized
limiting benchmark gives the same fractional gap in every depth
ratio. The input M is normalized as in Eq. (8.2), after removing
the constant half and dividing by the degree-dependent scale. -/
theorem relative_loss {P η : ℝ} (hP : 0 < P) {M : ℕ → ℝ} (hM : Tendsto M atTop (𝓝 P))
    (hg : ∀ᶠ D in atTop, ∃ a d : ℝ, 0 < a ∧ a < d ∧ d < 1 ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ L, grids k D p L ρ a d (target k D ((1-η)*M D))) :
    best k p / P ≤ 1-η := by
  apply (div_le_iff₀ hP).mpr
  exact optimized_le (B := fun D => (1-η)*M D) (hM.const_mul _) hg

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular
