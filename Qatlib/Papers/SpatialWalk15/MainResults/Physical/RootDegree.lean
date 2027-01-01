/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SignedMessage
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RootMessage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common energy localizes the degree of each admissible root

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory
open SimpleGraph hiding degree
open scoped Classical
namespace Forest
open Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k v w u z : V}
variable {G A : SimpleGraph V} {r n m R L : ℕ} {p : unitInterval}
variable {a b c d ε δ η σ : ℝ}
open Sparse (degree degree_pos small small_pos small_pow small_limit window)
variable {S D : Finset V} {x y z₀ f g : V → ℝ} {q t B M K C L₀ : ℝ}
variable {E : ℝ}


/-- A dimension-free bound on the normalized degree mismatch,
keeping the squared amplitude as a weight. -/
theorem Wave.mismatch (h : Wave G i (reach m) B (widthAt m) E K x y)
    (hd : Damped m E q t) (hk : |K| * widthAt m^2 ≤ 4) :
    |(E-K)/q-valence G i/B^2| * (x i)^2 ≤ (signedFactor t+8)*widthAt m^2 := by
  have hx := (mass_at (Finset.mem_univ i) x).trans h.unit
  have hr : 1 ≤ reach m := by unfold reach; omega
  have hm := mul_le_mul (h.message_bound hd) hx (abs_nonneg _) (by
    have hs := (abs_nonneg _).trans (h.message_bound hd)
    exact hs)
  unfold messageSum at hm
  have hy := h.root_residual hr hd.root (hd.bound.trans hd.strict.le) hk
  rw [← abs_of_nonneg (sq_nonneg (x i)),← abs_mul,sq (x i),← mul_assoc,h.first_message hr hd.nz,
    add_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith

/-- Constant in the degree window for a fixed minimum amplitude c. -/
def degreeFactor (t c : ℝ) := (signedFactor t+8)/c^2

/-- Every root with a localized approximate eigenvector at the given
energy must have a degree close to the same center. -/
theorem Wave.degree_interval (h : Wave G i (reach m) B (widthAt m) E K x y)
    (hd : Damped m E q t) (hk : |K| * widthAt m^2 ≤ 4)
    (hc : 0 < c) (hx : c ≤ x i) (hb : B^2 = degree m) (hm : 0 < m) :
    |valence G i - (E-K)/q*degree m| ≤ degreeFactor t c * (m:ℝ)^4 := by
  have hp := degree_pos hm
  have ht := h.mismatch hd hk
  rw [hb] at ht
  have hs : |(E-K)/q-valence G i/degree m| ≤ degreeFactor t c*widthAt m^2 := by
    rw [degreeFactor,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hx 2) (abs_nonneg _)).trans ht
  have hu := mul_le_mul_of_nonneg_right hs hp.le
  have he : ((E-K)/q-valence G i/degree m)*degree m = (E-K)/q*degree m-valence G i := by
    rw [sub_mul,div_mul_cancel₀ _ hp.ne']
  rw [← tolerance_scale hm,← mul_assoc,abs_sub_comm,← he,abs_mul,abs_of_pos hp]
  exact hu

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
