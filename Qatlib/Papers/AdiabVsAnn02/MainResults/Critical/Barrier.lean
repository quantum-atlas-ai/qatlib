/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Powers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pointwise exclusion of a deep valley between two peaks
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
open StrongField (clip)

variable {X Y : Shape} {E : ℝ} {c : Fin 2}

variable {m p : ℕ} {M : ℝ}

/-- Two dimensionless bounds at one layer of a proposed interval.
The same comparison constant is used for drift and energy. -/
def Controlled (n : ℕ) (s : ℝ) (X : Shape) (c : Fin 2) (p : ℕ) (L M : ℝ) :=
  0 < leftHop n p s c ∧
    (site n p s c-energy n s X)*L^2 ≤ M*leftHop n p s c ∧
    |rightHop n p s c-leftHop n p s c| * L ≤ M*leftHop n p s c

/-- A descending power vanishing one step to the right of the selected cut. -/
def testPower (k m p : ℕ) := ((k:ℝ)+1-p)^m

/-- An interior contact forces enough curvature to dominate the power coefficient. -/
theorem Band.power_contact (g : Band n s X) (hp : 0 < p) (hpk : p ≤ k) (hkn : k ≤ n)
    (hc : Contact n s X (testPower k m) c p) :
    leftHop n p s c*chooseTwo m ≤
      (site n p s c-energy n s X)*((k:ℝ)+1-p)^2+
      (rightHop n p s c-leftHop n p s c)*m*((k:ℝ)+1-p) := by
  have hh : (p:ℝ) ≤ k := by exact_mod_cast hpk
  have he := g.contact (hpk.trans hkn) hc
  obtain ⟨_,ha,hb⟩ := g.path.hops c p
  apply power_test (by linarith only [hh] : 1 ≤ (k:ℝ)+1-p) m ha hb
  unfold testPower at he
  rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_add,Nat.cast_one,
    show (k:ℝ)+1-(p-1) = k+1-p+1 by ring,show (k:ℝ)+1-(p+1) = k+1-p-1 by ring] at he
  rwa [neg_sub]

/-- A positive test of sufficiently large fixed degree has no interior
contact under the dimensionless bounds. -/
theorem Band.no_contact (g : Band n s X) (hip : i < p) (hpk : p ≤ k)
    (hkj : k < j) (hj : j ≤ n) (hm : M+M*m < chooseTwo m)
    (h : Controlled n s X c p ((j:ℝ)-i) M) : ¬Contact n s X (testPower k m) c p := by
  intro hc
  have he := g.power_contact (by omega : 0 < p) hpk (by omega) hc
  obtain ⟨ha,h₁,h₂⟩ := h
  have hp : (p:ℝ) ≤ k := by exact_mod_cast hpk
  have hh : 0 ≤ (k:ℝ)+1-p := by linarith only [hp]
  have hl : (k:ℝ)+1-p ≤ (j:ℝ)-i := by
    have ht : (k:ℝ)+1 ≤ j := by exact_mod_cast hkj
    have hu : (i:ℝ) ≤ p := by exact_mod_cast hip.le
    linarith only [ht,hu]
  have hd := (mul_le_mul (le_abs_self _) hl hh (abs_nonneg _)).trans h₂
  have hg : (site n p s c-energy n s X)*((k:ℝ)+1-p)^2 ≤ M*leftHop n p s c := by
    rcases le_total (site n p s c-energy n s X) 0 with ht|ht
    · exact (mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg _)).trans
        ((mul_nonneg (abs_nonneg _) (hh.trans hl)).trans h₂)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hl 2) ht).trans h₁
  linarith only [he,hg,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) m),
    mul_lt_mul_of_pos_left hm ha]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
