/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A low energy vector pinned at an arbitrary endpoint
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
variable {X Y : Shape} {x y₀ : Site n → ℝ}

/-- A low trial with zero amplitude at a prescribed physical site. -/
theorem pinned (h : Band n s X) (z : Site n) :
    ∃ Y : Shape, (∑ j, (Critical.restrict n Y j)^2) = 1 ∧
      Critical.restrict n Y z = 0 ∧ energy n s Y < energy n s X+2*bushGapAt n s := by
  let r := energy n s X+2*bushGapAt n s
  have he : ∃ v : Site n → ℝ, (Pi.single z (1:ℝ)) ⬝ᵥ v = 0 ∧
      mean v (bushHLam n 1 s) < r*(∑ j, v j^2) := by
    by_contra! hv
    have hh := QuantumSpike.second_level (bushHLam_isHermitian n 1 s) (size n)
      (Pi.single z 1) r hv h.ground
    have hg := BushGap.positive n zero_lt_one
      (Set.Ico_subset_Icc_self h.path.time)
    change r ≤ energy n s X+bushLamGapAt n 1 s at hh
    unfold r at hh
    rw [gap_eq] at hh hg
    linarith only [hh,hg]
  obtain ⟨v,hv,ht⟩ := he
  have hn : v ≠ 0 := by rintro rfl;simp [mean] at ht
  have hz : v z = 0 := by simpa [dotProduct,Pi.single_apply] using hv
  obtain ⟨c,hc,hu⟩ := Inertia.normalize hn
  refine ⟨extend (c • v),?_,?_,?_⟩
  · rw [restrict_extend];exact hu
  · rw [restrict_extend,Pi.smul_apply,hz,smul_zero]
  rw [energy,restrict_extend,Inertia.scale_mean]
  have hh : c^2*(∑ j, v j^2) = 1 := by
    simpa only [Inertia.mass,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum] using hu
  change _ < r
  exact (mul_lt_mul_of_pos_left ht (sq_pos_of_pos hc)).trans_eq
    (by rw [mul_left_comm,hh,mul_one])

/-- A unit comparison with prescribed zero on the off branch at layer j. -/
structure Pin (n : ℕ) (s : ℝ) (X Y : Shape) (j : ℕ) : Prop where
  /-- The positive ground mode. -/
  band : Band n s X
  /-- The comparison is normalized. -/
  unit : (∑ z, (Critical.restrict n Y z)^2) = 1
  /-- The endpoint is a physical layer. -/
  end_le : j ≤ n
  /-- The comparison vanishes at this particular site. -/
  zero : Y 1 j = 0
  /-- At most twice the actual gap in energy excess. -/
  low : energy n s Y < energy n s X+2*bushGapAt n s

/-- Every physical layer can serve as a pin. -/
theorem choose_pin (h : Band n s X) (hj : j ≤ n) : ∃ Y, Pin n s X Y j := by
  obtain ⟨Y,hu,hz,he⟩ := pinned h (1,⟨j,by omega⟩)
  exact ⟨Y,h,hu,hj,hz,he⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
