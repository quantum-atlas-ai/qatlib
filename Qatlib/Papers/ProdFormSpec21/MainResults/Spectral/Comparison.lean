/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Separated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The effective projection and its spectral-distance bound
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped InnerProductSpace
variable {u v w z : EuclideanSpace ℂ ι} {a b c : ℂ}
variable {e f : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)} {i j : ι} {J K : Finset ι}


/-- The minimum identity also gives an upper estimate of
projector distance from the directed transition alone. -/
theorem distance_from_loss (hρ : Density ρ) (hp : Projector P) (hq : Projector Q)
    (h : trace (ρ*P) = 1) (hd : ‖P-Q‖ < 1) :
    ‖P-Q‖^2 ≤ ‖(1-Q)*P‖^2 := by
  obtain ⟨σ,hσ,hs,he⟩ := (minimum hρ hp hq h hd).1
  have hh := hσ.restricted hp hs (P-Q)
  have ha : (P-Q)*P = (1-Q)*P := by rw [sub_mul,hp.2,sub_mul,one_mul]
  rw [← loss_eq_square hσ hp hq hs,Complex.sub_re,Complex.one_re,ha] at hh
  linarith only [hh,he]

/-- Distance estimate in terms of a separated spectrum. The
condition on the projector distance is the one stated in
Theorem 1. The argument works for an interior band. -/
theorem region_distance {d r : ι → ℂ} (ha : Diagonalizes A e d) (hb : Diagonalizes B f r)
    (hg : 0 < gap) (hs : ∀ j ∈ J, ∀ i ∉ K, gap ≤ ‖r i-d j‖)
    (hρ : Density ρ) (h : trace (ρ*region e J) = 1) (hd : ‖region e J-region f K‖ < 1) :
    ‖region e J-region f K‖^2 ≤ (J.card:ℝ)*(‖A-B‖/gap)^2 :=
  (distance_from_loss hρ (region_projector _ _) (region_projector _ _) h hd).trans
    (region_transfer ha hb hg hs)

/-- The effective region consists of the perturbed phases
within a strict half-gap of the original region. -/
def cluster (d r : ι → ℂ) (J : Finset ι) (gap : ℝ) : Finset ι :=
  Finset.univ.filter fun i => ∃ j ∈ J, ‖r i - d j‖ < gap/2

omit [DecidableEq ι] in
/-- Every excluded perturbed label is separated by at least
a half-gap from every selected original label. -/
theorem outside_cluster (d r : ι → ℂ) (J : Finset ι) (gap : ℝ) :
    ∀ j ∈ J, ∀ i ∉ cluster d r J gap, gap/2 ≤ ‖r i-d j‖ := by
  intro j hj i hi
  exact le_of_not_gt (fun hx => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hj,hx⟩))

omit [DecidableEq ι] in
/-- Conversely, perturbed labels in the cluster are separated
from every excluded original label. -/
theorem inside_cluster {d : ι → ℂ} (h : Separated d J gap) (r : ι → ℂ) :
    ∀ i ∈ cluster d r J gap, ∀ j ∉ J, gap/2 ≤ ‖d j-r i‖ := by
  intro i hi j hj
  obtain ⟨k,hk,hh⟩ := (Finset.mem_filter.mp hi).2
  have he := norm_sub_le_norm_sub_add_norm_sub (d j) (r i) (d k)
  linarith only [he,hh,h k hk j hj]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
