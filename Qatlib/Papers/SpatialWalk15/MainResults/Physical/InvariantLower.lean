/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.InvariantUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The boundary invariant stays large near the free spectral support

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Regular
open Forest Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j u v w x y z : V}
variable {G A : SimpleGraph V} {k r n m R L : ℕ}
variable {a b c d ε δ η σ E B K C M T q : ℝ}
variable {D : ℝ} {f g : V → ℝ} {u₀ : ℕ → ℝ} {e : ℝ}


/-- A fixed relative energy interval beyond the free spectral endpoints. -/
def margin (D : ℝ) := 1/(8*D^2)

/-- The interval has strictly positive width and lies in the range
of the finite upper estimate. -/
theorem margin_range (hd : 1 ≤ D) : 0 < margin D ∧ margin D ≤ 1 := by
  have hp : 0 < D := by linarith
  unfold margin
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by nlinarith)⟩

/-- The coefficient of the squared root amplitude in the boundary
invariant, before adding the residual. -/
def coefficient (b D E : ℝ) := b^2 + (D-E)*(D+(b-1)*E)

/-- At the rate 1/k the boundary condition is incompatible with
a mode in or close to the spectrum of the free operator. -/
theorem coefficient_lower (hd : 1 ≤ D) (hb : 1 ≤ b) (hu : b ≤ 2)
    (he : |E| ≤ D*(1+margin D)) : 1/2 ≤ coefficient b D E := by
  have hp : 0 < D := by linarith
  have hm := margin_range hd
  have ha : E-D ≤ D*margin D := by linarith [(abs_le.mp he).2]
  have hf : E^2-D^2 ≤ 3*D^2*margin D := by
    have ht := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs,mul_pow] at ht
    have hj : (1+margin D)^2 ≤ 1+3*margin D := by nlinarith [hm.1,hm.2]
    linarith [mul_le_mul_of_nonneg_left hj (sq_nonneg D)]
  have hl : (2-b)*D*(E-D) ≤ 1/8 := by
    have hh : (2-b)*D ≤ D := by nlinarith
    have hn : 0 ≤ (2-b)*D := mul_nonneg (by linarith) hp.le
    refine (mul_le_mul_of_nonneg_left ha hn).trans ?_
    refine (mul_le_mul_of_nonneg_right hh (mul_nonneg hp.le hm.1.le)).trans_eq ?_
    unfold margin
    field_simp
  have hg : (b-1)*(E^2-D^2) ≤ 3/8 := by
    refine (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hb)).trans ?_
    have hn : 0 ≤ 3*D^2*margin D := mul_nonneg (by positivity) hm.1.le
    refine (mul_le_of_le_one_left hn (by linarith)).trans_eq ?_
    unfold margin
    field_simp
  unfold coefficient
  linarith [one_le_pow₀ hb (n := 2)]

/-- The mixed root-residual term has a bounded coefficient. -/
theorem boundary_cross (hd : 1 ≤ D) (hb : 1 ≤ b) (hu : b ≤ 2)
    (he : |E| ≤ 2*D) : |2*D-(2-b)*E| ≤ 4*D := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul (2-b),abs_of_nonneg (show 0 ≤ 2*D by linarith),
    abs_of_nonneg (show 0 ≤ 2-b by linarith)]
  linarith [mul_le_of_le_one_left (abs_nonneg E) (show 2-b ≤ 1 by linarith)]

/-- Lower estimate with the actual boundary error at the root retained. -/
theorem lower (hd : 1 ≤ D) (hb : 1 ≤ b) (hu : b ≤ 2) (hc : 0 < c)
    (ha : c ≤ a) (hm : |a| ≤ 1) (hg : |e| ≤ η)
    (he : |E| ≤ D*(1+margin D))
    (h₀ : u₀ 0 = b*a) (h₁ : u₀ 1 = (E-D)*a-e) :
    c^2/2 - 4*D*η ≤ invariant u₀ E 0 := by
  have ht : |E| ≤ 2*D := by
    nlinarith [(margin_range hd).2]
  have hh : |(2*D-(2-b)*E)*a*e| ≤ 4*D*η := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) hm).trans
      (boundary_cross hd hb hu ht)) hg (abs_nonneg _) (by linarith)
  have hp := mul_le_mul (coefficient_lower hd hb hu he)
    (pow_le_pow_left₀ hc.le ha 2) (sq_nonneg _) (by
      linarith [coefficient_lower hd hb hu he])
  unfold coefficient at hp
  rw [invariant,h₀,h₁]
  linarith [(abs_le.mp hh).1,sq_nonneg e]

end Regular

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
