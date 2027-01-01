/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.EndRegion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Low layers with a bounded terminal thickness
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

/-- In a bounded terminal window a low layer is only finitely many steps
from the last physical weight. -/
theorem end_steps (g : Boundary U S X₀ Y₀ X) (hi : Soft U S (fun _ => 1) X I)
    (ht : Limited U (thickness S)) :
    Limited U (fun n => N n*pos n (I n)) := by
  apply ((end_thin g hi ht).pow 2).congr
  filter_upwards [hi.valid] with n hn
  rw [mul_pow,sq_sqrt (size_pos n).le,sq_sqrt (pos_range hn).1.le]

/-- The first low layer is a bounded integer distance from the final one. -/
theorem thin_length (g : Boundary U S X₀ Y₀ X) (e : Packet U S (fun _ => 1) X Y P I J C)
    (ht : Limited U (thickness S)) :
    ∃ m : ℕ, ∀ᶠ n in U, length (P n) (J n) ≤ m ∧ J n-P n ≤ m := by
  obtain ⟨r,hr⟩ := end_steps g e.sites.1 ht
  obtain ⟨m,hm⟩ := exists_nat_gt (r+1)
  refine ⟨m,?_⟩
  filter_upwards [hr,e.ordered] with n hn ⟨h₁,h₂,h₃⟩
  have hp := (le_abs_self _).trans hn
  rw [pos,mul_div_cancel₀ _ (size_pos n).ne'] at hp
  have hj : (J n:ℝ) ≤ n := by exact_mod_cast h₃
  have hh : length (P n) (J n) ≤ m := by unfold length;linarith only [hp,hj,hm]
  refine ⟨hh,?_⟩
  have he : (↑(J n-P n:ℕ):ℝ) ≤ m := by
    rw [Nat.cast_sub (h₁.trans h₂)]
    unfold length at hh
    linarith only [hh]
  exact_mod_cast he

/-- The root-change cost stays bounded in a thin window. -/
theorem thin_roots (g : Boundary U S X₀ Y₀ X) (hi : Soft U S (fun _ => 1) X I)
    (ht : Limited U (thickness S)) :
    Limited U (fun n => rootLoss n (I n) (S n)) := by
  apply root_loss g.setup
  apply (limited ((end_steps g hi ht).div_top g.setup.field)).congr
  exact Eventually.of_forall fun n => mul_div_mul_left _ _ (size_pos n).ne'

/-- The two directed rates at a low layer have an explicit upper bound
which becomes small with the thickness. -/
theorem thin_hops (h : Regular n s) (hi : i ≤ n) (c : Fin 2) :
    leftHop n i s c+rightHop n i s c ≤
      (1-s)*√(N n)*(√(N n)*√(pos n i))+uniformError n s := by
  have hp := size_pos n
  have hc := sub_pos.mpr h.time.2
  have he := (abs_le.mp (combined_error h.size hi h.time c)).2
  have hv := pos_range hi
  have hw : span (pos n i) ≤ √(pos n i) :=
    sqrt_le_sqrt (mul_le_of_le_one_right hv.1.le (sub_le_self 1 hv.1.le))
  have hh := mul_le_mul_of_nonneg_left (link_comparison h.size hi).2 hc.le
  rw [drive] at he
  unfold Critical.middle at hh
  rw [mul_assoc (1-s),← mul_assoc (√(N n)),mul_self_sqrt hp.le,uniformError]
  linarith only [he,hh,mul_le_mul_of_nonneg_left hw (mul_pos hc hp).le,
    drift_error hi,show 0 ≤ 1/(N n*(1-s)) by positivity,
    show 2/(N n*(1-s)) = 2*(1/(N n*(1-s))) by ring]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
