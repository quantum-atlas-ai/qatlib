/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Centers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scaled coordinates of physical layers and trial contacts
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
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {L K P : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}

/-- Dimensionless coordinate of a varying layer relative to the moving center. -/
def coord (D A : ℕ → ℝ) (I : ℕ → ℕ) (n : ℕ) :=
  scaled n (D n) (A n) (pos n (I n))

/-- Exact difference identity for two integer layers after rescaling. -/
theorem coord_difference (hd : 0 < D n) (I J : ℕ → ℕ) (A : ℕ → ℝ) :
    N n*width n (D n)*(coord D A I n-coord D A J n) = (J n:ℝ)-I n := by
  rw [coord,coord,scaled,scaled,← sub_div,sub_sub_sub_cancel_right,mul_assoc,
    mul_div_cancel₀ _ (width_pos n hd).ne',grid_difference]

/-- Bounded scaled displacement implies convergence to the limiting center. -/
theorem Scale.position (h : Scale U D) (ha : Tendsto A U (𝓝 a))
    (hi : Limited U (coord D A I)) :
    Tendsto (fun n => pos n (I n)) U (𝓝 a) := by
  have hh := (hi.vanish h.narrow).add ha
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [h.positive] with n hd
  rw [coord,scaled,div_mul_cancel₀ _ (width_pos n hd).ne',sub_add_cancel]

/-- The dimensionless displacement of a trial contact is the negative of the
signed lattice coordinate up to vanishing center and radius rounding. -/
theorem Scale.contact_position (h : Scale U D) (ha : ∀ᶠ n in U, A n ≤ 1)
    (hi : Tendsto (fun n => rel (center n (A n)) (radius n (D n)) (I n)) U (𝓝 u)) :
    Tendsto (coord D A I) U (𝓝 (-u)) := by
  have he := (h.centered ha).sub (hi.mul h.rounded)
  rw [mul_one,zero_sub] at he
  apply he.congr'
  filter_upwards [h.radius_pos,h.positive] with n hr hd
  have ht := coord_difference hd I (fun n => center n (A n)) A
  rw [rel]
  change coord D A (fun n => center n (A n)) n-
      ((I n:ℝ)-center n (A n))/radius n (D n)*
      ((radius n (D n):ℝ)/(N n*width n (D n))) = _
  have hw := width_pos n hd
  have hn := size_pos n
  field_simp
  linarith only [ht]

/-- Position of a layer decreases with its weight index. -/
theorem pos_antitone (n : ℕ) (hij : i ≤ j) : pos n j ≤ pos n i := by
  apply le_of_mul_le_mul_left _ (size_pos n)
  have he := grid_difference n i j
  have hi : (i:ℝ) ≤ j := by exact_mod_cast hij
  linarith only [he,hi]

/-- The scaled displacement of any intermediate layer is bounded when both
endpoints have bounded scaled displacement. -/
theorem Scale.middle (h : Scale U D) (hp : ∀ᶠ n in U, I n < P n ∧ P n < J n)
    (hi : Limited U (coord D A I)) (hj : Limited U (coord D A J)) :
    Limited U (coord D A P) := by
  obtain ⟨r,hr⟩ := hi
  obtain ⟨t,ht⟩ := hj
  refine ⟨max t r,?_⟩
  filter_upwards [hr,ht,hp,h.positive] with n h₁ h₂ hh hd
  have he (i j : ℕ) (hij : i ≤ j) :
      scaled n (D n) (A n) (pos n j) ≤ scaled n (D n) (A n) (pos n i) :=
    div_le_div_of_nonneg_right (sub_le_sub (pos_antitone n hij) le_rfl) (width_pos n hd).le
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans
    ((abs_le.mp h₂).1.trans (he _ _ hh.2.le)),(he _ _ hh.1.le).trans
    ((abs_le.mp h₁).2.trans (le_max_right _ _))⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
