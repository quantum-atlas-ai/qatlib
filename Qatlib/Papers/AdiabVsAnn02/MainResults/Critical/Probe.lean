/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Interior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Selection of a moving contact from true positive ground states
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

/-- Lattice coordinate of a contact with the rounded window. -/
def location (D A : ℕ → ℝ) (I : ℕ → ℕ) (n : ℕ) :=
  rel (center n (A n)) (radius n (D n)) (I n)

/-- Exact kinetic contribution at a contact after dividing by the energy scale. -/
def kinetic (n i : ℕ) (s d u : ℝ) (c : Fin 2) :=
  (leftHop n i s c+rightHop n i s c)/N n*(N n*((1:ℝ)/radius n d)^2/d)*
    evenPart u (1/radius n d)+
  (leftHop n i s c-rightHop n i s c)*((1:ℝ)/radius n d/d)*oddPart u (1/radius n d)

/-- Ground energy above the shifted reference, on the chosen scale. -/
def cost (S D A : ℕ → ℝ) (X : ℕ → Shape) (n : ℕ) :=
  (energy n (S n) (X n)-expanded n (S n) (A n))/D n

/-- Relative potential at the moving index, on the same scale. -/
def potential (S D A : ℕ → ℝ) (I : ℕ → ℕ) (n : ℕ) :=
  (expanded n (S n) (pos n (I n))-expanded n (S n) (A n))/D n

/-- The contact inequality in dimensionless coordinates, expressed relative
to any prescribed reference value. -/
theorem scaled_test {X : Shape} {c : Fin 2} (hd : 0 < d) (a : ℝ)
    (hh : (energy n s X-site n i s c)*bump u ≤
      (leftHop n i s c+rightHop n i s c)*((1:ℝ)/radius n d)^2*evenPart u (1/radius n d)+
      (leftHop n i s c-rightHop n i s c)*((1:ℝ)/radius n d)*oddPart u (1/radius n d)) :
    (energy n s X-expanded n s a)/d*bump u ≤
    ((expanded n s (pos n i)-expanded n s a)/d+
      (site n i s c-expanded n s (pos n i))/d)*bump u+kinetic n i s d u c := by
  have hn := size_pos n
  have he : (leftHop n i s c+rightHop n i s c)/N n*(N n*((1:ℝ)/radius n d)^2/d) =
      (leftHop n i s c+rightHop n i s c)*((1:ℝ)/radius n d)^2/d := by
    rw [← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ hn.ne']
  rw [kinetic,he]
  have ht := div_le_div_of_nonneg_right hh hd.le
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

/-- At every sufficiently large size a true moving row witnesses the
dimensionless trial comparison for a center converging into the interior. -/
theorem Scale.probe (h : Scale U D) (g : Setup U S X) (ha : Tendsto A U (𝓝 a))
    (hu : a ∈ Set.Ioo (0:ℝ) 1) :
    ∃ (I : ℕ → ℕ) (C : ℕ → Fin 2) (u : ℝ), u ∈ Set.Icc (-1:ℝ) 1 ∧
      Tendsto (location D A I) U (𝓝 u) ∧ Tendsto (coord D A I) U (𝓝 (-u)) ∧
      (∀ᶠ n in U, I n ≤ n) ∧ ∀ᶠ n in U,
        cost S D A X n*bump (location D A I n) ≤
        (potential S D A I n+
          (site n (I n) (S n) (C n)-expanded n (S n) (pos n (I n)))/D n)*
          bump (location D A I n)+kinetic n (I n) (S n) (D n) (location D A I n) (C n) := by
  have hh := (g.modes.and (h.radius_pos.and (h.fits ha hu))).mono
    (fun _ e => e.1.window e.2.1 e.2.2.1 e.2.2.2)
  obtain ⟨C,hc⟩ := select hh
  obtain ⟨I,hi⟩ := select hc
  have hr : ∀ᶠ n in U, location D A I n ∈ Set.Icc (-1:ℝ) 1 := by
    filter_upwards [hi,h.radius_pos,h.fits ha hu] with n he hp ht
    exact Set.Ioo_subset_Icc_self (rel_range hp ht.1 he.1)
  obtain ⟨u,ht,hv⟩ := compact_limit hr
  have hf := (ha.eventually (gt_mem_nhds hu.2)).mono (fun _ he => he.le)
  refine ⟨I,C,u,ht,hv,h.contact_position hf hv,?_,?_⟩
  · exact (hi.and (h.fits ha hu)).mono fun _ he => he.1.1.2.le.trans he.2.2
  exact (hi.and h.positive).mono fun n he => scaled_test he.2 (A n) he.1.2

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
