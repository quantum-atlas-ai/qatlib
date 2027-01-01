/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Open
public import Qatlib.Papers.SwitchAdiab12.MainResults.SpectralBranch
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

/-!
# A global isolated branch for a simple subinterval

Cut off the parameter outside an enlarged compact segment. The physical
Hamiltonian is unchanged on the segment and no simplicity is needed at
the far endpoint of the original optimization path.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Nontrivial E]
open scoped ContDiff
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral

private theorem smooth_retraction {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ EqOn σ id (Icc 0 a) ∧
      ∀ s, σ s ∈ Icc (-r) (a+r) := by
  let b : ContDiffBump (a/2) := ⟨a/2,a/2+r,by positivity,by linarith⟩
  refine ⟨fun x => a/2 + b x * (x-a/2),contDiff_const.add
    (b.contDiff.mul (contDiff_id.sub contDiff_const)),?_,?_⟩
  · rintro x ⟨hx,hy⟩
    have h : x ∈ closedBall (a/2) b.rIn := by
      rw [mem_closedBall,Real.dist_eq,abs_le]
      change -(a/2) ≤ x-a/2 ∧ x-a/2 ≤ a/2
      constructor <;> linarith
    simp only [b.one_of_mem_closedBall h,one_mul,id_eq]
    ring
  · intro x
    rcases le_or_gt b.rOut (dist x (a/2)) with hx|hx
    · simp only [b.zero_of_le_dist hx,zero_mul,add_zero]
      constructor <;> linarith
    change dist x (a/2) < a/2+r at hx
    rw [Real.dist_eq] at hx
    have hh : |b x * (x-a/2)| ≤ a/2+r := by
      rw [abs_mul,abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans hx.le
    obtain ⟨hl,hu⟩ := abs_le.mp hh
    constructor <;> linarith

/-- Any compact simple part of a smooth self-adjoint path admits an
isolated spectral branch agreeing with the path and its maximum energy there. -/
theorem branch_on [CompleteSpace E] (H : ℝ → (E →L[ℂ] E)) (hc : ContDiff ℝ ∞ H)
    (hh : ∀ s, IsSelfAdjoint (H s)) {a : ℝ} (ha : 0 < a)
    (hs : ∀ t ∈ Icc 0 a, SimpleTop (H t)) :
    ∃ A : Branch E, EqOn A.H H (Icc 0 a) ∧ ∀ s, A.energy s = peak (A.H s) := by
  obtain ⟨r,hr,he⟩ := extend_segment H hc.continuous ha hs
  obtain ⟨g,_,hg⟩ := uniform_gap H hc.continuous isCompact_Icc (fun t _ => hh t) he
  obtain ⟨σ,hσ,hf,hd⟩ := smooth_retraction ha hr
  refine ⟨⟨H ∘ σ,peak ∘ H ∘ σ,g,hc.comp hσ,
    peak_continuous.comp (hc.continuous.comp hσ.continuous),fun s => hg _ (hd s)⟩,?_,fun _ => rfl⟩
  exact fun t ht => congrArg H (hf ht)

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
