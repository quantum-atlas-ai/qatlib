/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Orthogonal matrix trials bound the true ordered gap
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

/-- A common row bound suffices for the normalized energy of a single trial. -/
theorem envelope_energy (hd : 0 < d) (hs : s < 1) (hp : 0 < radius n d)
    (hl : radius n d ≤ j) (hr : j+radius n d ≤ n)
    (hh : ∀ c i, i ∈ Set.Ioo (j-radius n d) (j+radius n d) → RowCap n j s E d M c i) :
    ∃ t : ℝ, (∑ z, ((t • localized n s j (radius n d)) z)^2) = 1 ∧
      mean (t • localized n s j (radius n d)) (bushHLam n 1 s) ≤ E+M*d := by
  let V := localized n s j (radius n d)
  obtain ⟨t,ht,hu⟩ := Inertia.normalize (localized_ne hs hp hl ((Nat.le_add_right _ _).trans hr))
  refine ⟨t,hu,?_⟩
  suffices mean (t • V) (bushHLam n 1 s) ≤
      (E+M*d)*(∑ z, ((t • V) z)^2) by
    exact this.trans_eq (by rw [show (∑ z, ((t • V) z)^2) = 1 from hu,mul_one])
  rw [mean,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rcases z with ⟨c,i⟩
  by_cases hi : i.val ∈ Set.Ioo (j-radius n d) (j+radius n d)
  · have hv : 0 ≤ V (c,i) := mul_nonneg (axis_pos _ _ hs c).le (envelope_nonneg _ _ _)
    have he : (bushHLam n 1 s *ᵥ V) (c,i) ≤ (E+M*d)*V (c,i) :=
      (hh c i hi).action hd hs hp hl hi (Nat.le_of_lt_succ i.isLt)
    rw [mulVec_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg t) hv)]
  have hz : V (c,i) = 0 := by simp [V,localized,trial,envelope,hi]
  simp [hz]

/-- Any two disjoint quartic trial windows with a common row cap bound
the actual ordered spectral gap, including the factor from the two trials. -/
theorem gap_from_windows (h : Band n s X) (hd : 0 < d) (hp : 0 < radius n d)
    (hl : radius n d ≤ j) (hr : k+radius n d ≤ n) (ht : j+radius n d ≤ k-radius n d)
    (hw : ∀ a, a = j ∨ a = k → ∀ c i, i ∈ Set.Ioo (a-radius n d) (a+radius n d) →
      RowCap n a s (energy n s X) d M c i) :
    bushGapAt n s ≤ 2*M*d := by
  obtain ⟨a,ha,he⟩ := envelope_energy hd h.path.time.2 hp hl (by omega) (hw j (Or.inl rfl))
  obtain ⟨b,hb,hf⟩ := envelope_energy hd h.path.time.2 hp (by omega) hr (hw k (Or.inr rfl))
  have hh := pair_bound (bushHLam_isHermitian n 1 s) (size n) h.ground ha hb
    (by rw [smul_dotProduct,dotProduct_smul,localized_orthogonal n s ht,smul_zero,smul_zero])
  change 2*energy n s X+bushLamGapAt n 1 s ≤ _ at hh
  rw [gap_eq] at hh
  linarith only [he,hf,hh]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
