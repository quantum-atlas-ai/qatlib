/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.HalfSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A spectral gap from normalized cuts for real and complex eigenfunctions

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Boundary
open Regular Forest

variable {V : Type} [Fintype V] [DecidableEq V] {G A : SimpleGraph V} {S T U : Finset V}
variable {i u v w x y : V} {k r n m j s l t L : ℕ} {a b c d h p q ε δ : ℝ}
variable {f g y₀ : V → ℝ}


/-- Unnormalized finite Cheeger lower estimate for a real
zero-sum adjacency eigenvector. -/
theorem real_cheeger (hg : UniformDegree G k) (hx : Expands G h) (hh : 0 ≤ h)
    (he : Level G f a) (hz : ∑ i, f i = 0) (hf : f ≠ 0) :
    h^2 ≤ 8*k*((k:ℝ)-a) := by
  obtain ⟨g,hu,hp,hs⟩ := he.small_sign hz hf
  have ht := squared_coarea hx hh (f := plus g) (fun _ => le_max_right _ _) hs
  have ha : 0 ≤ energy G (plus g) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ together G (plus g) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc := ht.trans (mul_le_mul (hu.energy_bound hg) (together_bound hg (plus g))
    hb (ha.trans (hu.energy_bound hg)))
  rw [mul_pow] at hc
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  exact hc.trans_eq (by ring)

variable {F : V → ℂ}

omit [DecidableEq V] in
/-- Taking a real linear component retains the eigenvector equation. -/
theorem real_part (he : G.adjMatrix ℂ *ᵥ F = (a:ℂ) • F) :
    Level G (fun i => (F i).re) a ∧ Level G (fun i => (F i).im) a := by
  have ht (i : V) : ∑ j ∈ G.neighborFinset i, F j = (a:ℂ)*F i := by
    rw [← adjMatrix_mulVec_apply,he,Pi.smul_apply,smul_eq_mul]
  constructor
  · intro i
    simpa [Complex.re_sum] using congrArg Complex.re (ht i)
  intro i
  simpa [Complex.im_sum] using congrArg Complex.im (ht i)

/-- Complex adjacency eigenfunctions are covered by at least one
nonzero real component. -/
theorem complex_cheeger (hg : UniformDegree G k) (hx : Expands G h) (hh : 0 ≤ h)
    (he : G.adjMatrix ℂ *ᵥ F = (a:ℂ) • F) (hz : ∑ i, F i = 0) (hf : F ≠ 0) :
    h^2 ≤ 8*k*((k:ℝ)-a) := by
  obtain ⟨hr,hi⟩ := real_part he
  by_cases hu : (fun i => (F i).re) = 0
  · apply real_cheeger hg hx hh hi (by rw [← Complex.im_sum,hz]; rfl)
    intro hv
    apply hf
    funext i
    exact Complex.ext (congrFun hu i) (congrFun hv i)
  exact real_cheeger hg hx hh hr (by rw [← Complex.re_sum,hz]; rfl) hu

/-- Ratio bound depending only on the fixed degree. -/
def limitRatio (k : ℕ) := 1-expansion^2/(8*(k:ℝ)^2)

/-- The ratio bound is strictly below one and nonnegative at every
positive degree. -/
theorem ratio_range (hk : 0 < k) : 0 ≤ limitRatio k ∧ limitRatio k < 1 := by
  have hu : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ht := one_le_pow₀ hu (n := 2)
  have hp := expansion_pos
  unfold limitRatio
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr ?_),sub_lt_self _ (by positivity)⟩
  unfold expansion
  linarith

/-- Every eigenvalue on the nonconstant space satisfies the uniform
one-sided bound. -/
theorem ratio_bound (hg : UniformDegree G k) (hx : Expands G expansion) (hk : 0 < k)
    (he : G.adjMatrix ℂ *ᵥ F = (a:ℂ) • F) (hz : ∑ i, F i = 0) (hf : F ≠ 0) :
    a/k ≤ limitRatio k := by
  have ht := complex_cheeger hg hx expansion_pos.le he hz hf
  rw [limitRatio]
  field_simp
  linarith

end Boundary

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
