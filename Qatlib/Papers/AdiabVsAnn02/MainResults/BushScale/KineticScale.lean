/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Scores
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common comparison at extensive and shrinking link scales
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
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {K P Q : ℕ → ℕ} {C R T : ℕ → Fin 2} {X Y : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- Convert a moving-row kinetic comparison in external units
to a bound on both dimensionless scores. -/
theorem row_score (hg : ∀ᶠ n in U, 0 < G n) (hd : ∀ᶠ n in U, 0 < D n)
    (hl : Tendsto (fun n => leftHop n (K n) (S n) (C n)/G n) U (𝓝 a)) (ha : 0 < a)
    (he : Limited U (fun n => (site n (K n) (S n) (C n)-energy n (S n) (X n))/D n))
    (hf : Limited U (fun n => leftHop n (K n) (S n) (C n)-rightHop n (K n) (S n) (C n)))
    (ht : Limited U (fun n => D n*((J n:ℝ)-I n)^2/G n))
    (hu : Limited U (fun n => ((J n:ℝ)-I n)/G n)) :
    (∀ᶠ n in U, 0 < leftHop n (K n) (S n) (C n)) ∧
    Limited U (fun n => score n (S n) (X n) ((J n:ℝ)-I n) (C n) (K n)) := by
  have hp : ∀ᶠ n in U, 0 < leftHop n (K n) (S n) (C n) :=
    (hg.and (hl.eventually (lt_mem_nhds ha))).mono fun _ h =>
      (div_pos_iff_of_pos_right h.1).mp h.2
  refine ⟨hp,?_⟩
  apply (((he.mul ht).div hl ha).abs.add ((hf.mul hu).div hl ha).abs).congr
  filter_upwards [hg,hd,hp] with n hn hs hv
  unfold score
  congr 2 <;> field_simp

/-- A kinetic reference and an admissible local energy scale on the
interval doubled past the selected pin. -/
def Beyond (I J : ℕ → ℕ) (n : ℕ) := beyond (I n) (J n)

/-- The physical length of the doubled interval is bounded by twice
the length of the whole low region. -/
theorem doubled (hp : p ≤ i) (hi : i ≤ j) :
    0 ≤ (beyond i j:ℝ)-i ∧ (beyond i j:ℝ)-i ≤ 2*length p j := by
  have he : (p:ℝ) ≤ i := by exact_mod_cast hp
  have hh : (i:ℝ) ≤ j := by exact_mod_cast hi
  rw [beyond,length,Nat.cast_succ,Nat.cast_add,Nat.cast_sub hi]
  constructor <;> linarith only [he,hh]

/-- If the limiting row profile is controlled on the doubled interval,
the comparison factor up to the pin is independent of size. -/
theorem compare_up_to_pin (g : Setup U S X)
    (hij : ∀ᶠ n in U, I n ≤ J n) (ht : ∀ᶠ n in U, Beyond I J n ≤ n)
    (hr : Limited U (fun n => rootLoss n (I n) (S n)))
    (hh : ∀ (K : ℕ → ℕ) (B : ℕ → Fin 2),
      (∀ᶠ n in U, K n ∈ Set.Icc (I n) (Beyond I J n)) →
      (∀ᶠ n in U, 0 < leftHop n (K n) (S n) (B n)) ∧
      Limited U (fun n => score n (S n) (X n) ((Beyond I J n:ℝ)-I n) (B n) (K n)))
    (C : ℕ → Fin 2) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ᶠ n in U, ∀ k, I n ≤ k → k ≤ J n →
      X n (C n) (I n) ≤ r*X n 1 k := by
  have hv : ∀ᶠ n in U, I n ≤ Beyond I J n :=
    hij.mono fun _ h => h.trans (Nat.le_succ_of_le (Nat.le_add_right _ _))
  obtain ⟨M,hM⟩ := all_scores hv hh
  obtain ⟨m,hm,hm'⟩ := power_degree M
  obtain ⟨r,h₁⟩ := (hr.pow 2).mul (fixed U (2^m))
  refine ⟨max r 1,le_max_right _ _,?_⟩
  filter_upwards [g.modes,hij,ht,hM,h₁] with n hn hi he hc hl
  intro k hk hk'
  exact (compare_forward hn hi he hm hm' hc (C n) k hk hk').trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hl.trans (le_max_left _ _))) (hn.pos _ _).le)

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
