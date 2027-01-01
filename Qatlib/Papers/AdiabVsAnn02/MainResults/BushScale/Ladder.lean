/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Last
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lower-amplitude propagation through a bounded number of terminal layers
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

/-- Increasing the ordinary weight lowers the local two-by-two minimum. -/
theorem block_mono (hs : s ∈ Set.Ico (0:ℝ) 1) (hij : i ≤ j) (n : ℕ) :
    block n j s ≤ block n i s := by
  have ht := pos_antitone n hij
  have ha : argument n j ≤ argument n i := sub_le_sub ht le_rfl
  have he := radial_increment hs.2 (argument n j) (argument n i)
  rw [abs_of_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr ha))] at he
  rw [block,block]
  linarith only [mul_le_mul_of_nonneg_left he (size_pos n).le,
    congrArg (fun t => s*t) (argument_eq n i),congrArg (fun t => s*t) (argument_eq n j)]

/-- Lower of the two rescaled branch amplitudes at a given weight. -/
def smaller (n : ℕ) (s : ℝ) (X : Shape) (i : ℕ) :=
  min (Critical.amplitude n s X 0 i) (Critical.amplitude n s X 1 i)

/-- A minimum on the two-point root space is attained. -/
theorem smaller_at (n i : ℕ) (s : ℝ) (X : Shape) :
    (∃ b, Critical.amplitude n s X b i = smaller n s X i) ∧
      ∀ b, smaller n s X i ≤ Critical.amplitude n s X b i := by
  constructor
  · unfold smaller
    rcases le_total (Critical.amplitude n s X 0 i) (Critical.amplitude n s X 1 i) with h|h
    · exact ⟨0,(min_eq_left h).symm⟩
    exact ⟨1,(min_eq_right h).symm⟩
  intro b
  fin_cases b
  · exact min_le_left _ _
  exact min_le_right _ _

/-- At the smaller amplitude the vertical coupling can only help the
lower bound supplied by a previous layer. -/
theorem prev_transfer (h : Band n s X) (hk : k < n) :
    drive s*edge n k/2*smaller n s X k ≤
      (block n (k+1) s-energy n s X)*smaller n s X (k+1) := by
  obtain ⟨b,hb⟩ := (smaller_at n (k+1) s X).1
  have hh := h.transformed (show k+1 ≤ n from hk) b
  rw [Nat.add_sub_cancel,hb] at hh
  have ha := (hop_lower (k+1) h.path.time b h.path.field).1
  rw [prev_next] at ha
  obtain ⟨ht,hl,hr⟩ := h.path.hops b (k+1)
  have hp := mul_le_mul_of_nonneg_left ((smaller_at n k s X).2 b) hl
  have hv := mul_le_mul_of_nonneg_left ((smaller_at n (k+1) s X).2 b.rev) ht
  have hi : 0 ≤ smaller n s X k := le_min (h.positive 0 k).le (h.positive 1 k).le
  linarith only [hh,hp,hv,mul_le_mul_of_nonneg_right ha hi,
    mul_nonneg hr (h.positive b (k+1+1)).le]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
