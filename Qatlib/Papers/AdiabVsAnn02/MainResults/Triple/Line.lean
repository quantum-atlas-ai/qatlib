/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Duration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Complex eigenvectors below the first excitation lie on the real ground line

Both real and imaginary components are compared using the positive
ordered gap in the symmetric sector. The zero vector is allowed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

open LinearEvolution
open BushGap (ket)
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {μ : ℝ}

omit [DecidableEq ι] in
private theorem real_line {u x : ι → ℝ} {g : ℝ} (hu : Ground A u)
    (hs : ∀ y : ι → ℝ, (∑ i, (y i)^2) = 1 →
      mean u A+g*(1-(u ⬝ᵥ y)^2) ≤ mean y A)
    (hg : 0 < g) (hl : μ ≤ mean u A) (he : A *ᵥ x = μ • x) :
    ∃ c : ℝ, x = c • u := by
  by_cases h : x = 0
  · exact ⟨0,by simp [h]⟩
  obtain ⟨b,hb,hy⟩ := Inertia.normalize h
  have hf : A *ᵥ (b • x) = μ • (b • x) := by rw [mulVec_smul,he,smul_comm]
  have hm := mean_of_eigen hf hy
  have hh : 1-(u ⬝ᵥ (b • x))^2 ≤ 0 := by
    apply le_of_mul_le_mul_left _ hg
    linarith only [hm,hs _ hy,hl]
  have hz : ∑ i, ((b • x) i - (u ⬝ᵥ (b • x))*u i)^2 = 0 :=
    le_antisymm ((deficit hu.1 hy).trans_le hh) (sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨(u ⬝ᵥ (b • x))/b,?_⟩
  funext i
  have hi := sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i (mem_univ i)))
  simp only [Pi.smul_apply,smul_eq_mul] at hi ⊢
  rw [div_mul_eq_mul_div,eq_div_iff hb.ne',mul_comm]
  exact hi

private theorem parts {x : EuclideanSpace ℂ ι}
    (he : lift A x = (μ:ℂ) • x) :
    A *ᵥ (fun i => (x i).re) = μ • (fun i => (x i).re) ∧
    A *ᵥ (fun i => (x i).im) = μ • (fun i => (x i).im) := by
  have h (i : ι) : (∑ j, (A i j:ℂ)*x j) = (μ:ℂ)*x i :=
    congrArg (fun y : EuclideanSpace ℂ ι => y i) he
  constructor
  · funext i
    simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] using! congrArg Complex.re (h i)
  · funext i
    simpa only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero] using! congrArg Complex.im (h i)

/-- In particular a possibly complex compression of a full-space
ground eigenvector has this form whenever its energy is no higher
than the sector minimum. -/
theorem complex_line {u : ι → ℝ} {x : EuclideanSpace ℂ ι} {g : ℝ} (hu : Ground A u)
    (hs : ∀ y : ι → ℝ, (∑ i, (y i)^2) = 1 →
      mean u A+g*(1-(u ⬝ᵥ y)^2) ≤ mean y A)
    (hg : 0 < g) (hl : μ ≤ mean u A) (he : lift A x = (μ:ℂ) • x) :
    ∃ c : ℂ, x = c • ket u := by
  obtain ⟨ha,hb⟩ := parts he
  obtain ⟨a,h₁⟩ := real_line hu hs hg hl ha
  obtain ⟨b,h₂⟩ := real_line hu hs hg hl hb
  refine ⟨⟨a,b⟩,?_⟩
  apply WithLp.ofLp_injective
  funext i
  change x i = (⟨a,b⟩ : ℂ)*(u i:ℂ)
  apply Complex.ext
  · simpa using! congrFun h₁ i
  · simpa using! congrFun h₂ i

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
