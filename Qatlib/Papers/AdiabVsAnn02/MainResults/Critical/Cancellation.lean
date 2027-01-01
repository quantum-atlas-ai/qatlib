/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Hops
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cancellation of opposite first-order changes of the reference vector
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}

/-- Individual errors on the two links after the first-order expansion. -/
theorem directed_errors (hn : 1 ≤ n) (hi : i ≤ n) (hs : s ∈ Set.Ico (0:ℝ) 1) (b : Fin 2) :
    leftHop n i s b-drive s*prevEdge n i+skew n i s b*prevEdge n i/(2*N n) ∈
      Set.Icc (0:ℝ) (1/(2*N n*(1-s))) ∧
    rightHop n i s b-drive s*edge n i-skew n i s b*edge n i/(2*N n) ∈
      Set.Icc (0:ℝ) (1/(2*N n*(1-s))) := by
  have hh := link_sum hn hi
  have ha : 0 ≤ prevEdge n i := sqrt_nonneg _
  have hb : 0 ≤ edge n i := sqrt_nonneg _
  have hl : prevEdge n i ∈ Set.Icc (0:ℝ) (N n) := ⟨ha,by linarith only [hb,hh]⟩
  have hr : edge n i ∈ Set.Icc (0:ℝ) (N n) := ⟨hb,by linarith only [ha,hh]⟩
  constructor
  · simpa only [leftHop,mul_one] using
      hop_remainder i hs b (t := 1) (by norm_num) hl
  simpa only [rightHop,mul_neg_one,neg_mul,neg_div,sub_eq_add_neg] using
    hop_remainder i hs b (t := -1) (by norm_num) hr

/-- Cancellation on the two links leaves only a drift correction and
the controlled second-order term. -/
theorem combined_error (hn : 1 ≤ n) (hi : i ≤ n) (hs : s ∈ Set.Ico (0:ℝ) 1) (b : Fin 2) :
    |leftHop n i s b+rightHop n i s b-drive s*(prevEdge n i+edge n i)| ≤
      drift n i/(2*N n)+1/(N n*(1-s)) := by
  have hh := skew_range n i hs b
  have hx := size_pos n
  have hc := sub_pos.mpr hs.2
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := directed_errors hn hi hs b
  have he : |skew n i s b*prevEdge n i/(2*N n)-skew n i s b*edge n i/(2*N n)| ≤
      drift n i/(2*N n) := by
    rw [← sub_div,← mul_sub,abs_div,abs_mul,abs_of_nonneg hh.1,
      abs_of_pos (by positivity : 0 < 2*N n)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hh.2) (by positivity)
  have ht : 2*(1/(2*N n*(1-s))) = 1/(N n*(1-s)) := by field_simp
  have hp : 0 ≤ 1/(N n*(1-s)) := by positivity
  exact abs_le.mpr ⟨by linarith only [h₁,h₃,hp,(abs_le.mp he).2],
    by linarith only [h₂,h₄,ht,(abs_le.mp he).1]⟩

/-- Uniform bound on the difference of the directed hopping rates. -/
theorem hop_drift (hn : 1 ≤ n) (hi : i ≤ n) (hs : s ∈ Set.Ico (0:ℝ) 1) (b : Fin 2)
    (h : 2 ≤ N n*(1-s)) :
    |leftHop n i s b-rightHop n i s b| ≤ drive s*drift n i+1 := by
  have hx := size_pos n
  have hc := sub_pos.mpr hs.2
  have hh := skew_range n i hs b
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := directed_errors hn hi hs b
  have ha : 0 ≤ prevEdge n i := sqrt_nonneg _
  have hb : 0 ≤ edge n i := sqrt_nonneg _
  have he : skew n i s b*prevEdge n i/(2*N n)+skew n i s b*edge n i/(2*N n)
      ∈ Set.Icc (0:ℝ) (1/2) := by
    rw [← add_div,← mul_add]
    exact ⟨div_nonneg (mul_nonneg hh.1 (add_nonneg ha hb)) (by positivity),
      (div_le_iff₀ (by positivity : 0 < 2*N n)).mpr (by
        linarith only [((mul_le_of_le_one_left (add_nonneg ha hb) hh.2).trans (link_sum hn hi))])⟩
  have ht : 1/(2*N n*(1-s)) ≤ 1/2 :=
    (div_le_iff₀ (by positivity : 0 < 2*N n*(1-s))).mpr (by linarith only [h])
  have hd : |drive s*prevEdge n i-drive s*edge n i| ≤ drive s*drift n i := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ drive s from (half_pos hc).le),drift]
  exact abs_le.mpr ⟨by linarith only [h₁,h₄,ht,he.2,(abs_le.mp hd).1],
    by linarith only [h₂,h₃,ht,he.1,(abs_le.mp hd).2]⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
