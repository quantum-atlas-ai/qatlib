/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Compress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full-space minimizers compared with an invariant trajectory

Any full-space ground state close to an expanded sector state has nonzero
compression. Its normalized compression must minimize the reduced energy.
This argument assumes neither that a comparison vector was symmetric
nor that the full gap equals the sector gap.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

/-- A normalized sector competitor gives exactly the same energy
and norm when expanded to the full space. -/
theorem expand_trial (d s : ℝ) (v : Site n → ℝ) :
    (∑ z, ((matrix n *ᵥ v) z)^2) = ∑ z, (v z)^2 ∧
    mean (matrix n *ᵥ v) (fullMatrix n d s) = mean v (bushHLam n d s) := by
  constructor
  · simpa only [dotProduct,← sq] using matrix_dot v v
  · have h : fullMatrix n d s *ᵥ (matrix n *ᵥ v) =
        matrix n *ᵥ (bushHLam n d s *ᵥ v) := by
      rw [mulVec_mulVec,mulVec_mulVec,matrix,intertwine]
    rw [mean,h]
    exact matrix_dot v _

/-- When a full minimizer has a nonzero projection, its normalized
compression attains the sector minimum. -/
theorem project_ground {v : FullSite n → ℝ} (hv : Ground (fullMatrix n d s) v)
    {c : ℝ} (hc : ∑ i, ((c • compress v) i)^2 = 1) :
    Ground (bushHLam n d s) (c • compress v) := by
  have he := ground_eigen (full_hermitian n d s) hv (x := v) (by rw [hv.1,mul_one])
  have hh : bushHLam n d s *ᵥ (c • compress v) =
      mean v (fullMatrix n d s) • (c • compress v) := by
    rw [mulVec_smul,compress_action,he,compress,mulVec_smul,smul_comm]
    rfl
  refine ⟨hc,fun z hz => ?_⟩
  have hr := expand_trial d s z
  rw [mean_of_eigen hh hc]
  exact (hv.2 _ (hr.1.trans hz)).trans_eq hr.2

private theorem ket_scale (x : Site n → ℝ) (b : ℝ) :
    ket (b • x) = (b:ℂ) • ket x := by
  apply WithLp.ofLp_injective
  funext i
  change (↑(b*x i):ℂ) = (b:ℂ)*(x i:ℂ)
  exact Complex.ofReal_mul _ _

private theorem scale_dist {x : Site n → ℝ} {b : ℝ} (hb : 0 < b)
    (hu : ‖ket (b • x)‖ = 1) : ‖ket (b • x)-ket x‖ = |1-‖ket x‖| := by
  rw [ket_scale,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb] at hu
  have hh : ket (b • x)-ket x = ((↑(b-1):ℂ)) • ket x := by
    rw [ket_scale,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
  rw [hh,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    ← abs_of_nonneg (norm_nonneg (ket x)),← abs_mul,sub_mul,one_mul,hu,
    abs_of_nonneg (norm_nonneg _)]

/-- A full comparison vector close up to phase to the physical state
can be replaced by a sector ground vector with at most twice the error. -/
theorem projected {v : FullSite n → ℝ} (hv : Ground (fullMatrix n d s) v)
    {ψ : Sector n} (hψ : ‖ψ‖ = 1) {c : ℂ} (hc : ‖c‖ = 1) {ε : ℝ}
    (hε : ε < 1) (h : ‖expand n ψ - c • ket v‖ ≤ ε) :
    ∃ y, Ground (bushHLam n d s) y ∧ ‖ψ-c • ket y‖ ≤ 2*ε := by
  have hm := (compress_bound (expand n ψ - c • ket v)).trans h
  rw [map_sub,map_smul,adjoint_expand,compress_ket] at hm
  have hz : compress v ≠ 0 := by
    intro he
    have h₀ : ket (compress v) = 0 := by rw [he]; ext i; simp [ket]
    rw [h₀,smul_zero,sub_zero,hψ] at hm
    exact (not_le_of_gt hε) hm
  obtain ⟨b,hb,hu⟩ := Inertia.normalize hz
  refine ⟨b • compress v,project_ground hv hu,?_⟩
  have he := (abs_norm_sub_norm_le ψ (c • ket (compress v))).trans hm
  rw [hψ,norm_smul,hc,one_mul] at he
  refine (norm_sub_le_norm_sub_add_norm_sub ψ (c • ket (compress v)) _).trans ?_
  rw [← smul_sub,norm_smul,hc,one_mul,norm_sub_rev (ket (compress v)),
    scale_dist hb (ket_unit hu)]
  linarith

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
