/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SignedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Simultaneous first and second local degree controls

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


/-- Graph information independent of the root. The signed error on
a neighbor set pays the square of the one-vertex error. -/
structure Accurate (G : SimpleGraph V) (d η : ℝ) : Prop where
  /-- Positive reference degree. -/
  positive : 0 < d
  /-- Positive basic tolerance. -/
  tol : 0 < η
  /-- Small enough to compare with twice the expected degree. -/
  small : η ≤ 1/2
  /-- The inverse degree is below the quadratic error scale. -/
  one : 1 ≤ η^2*d
  /-- Individual degree error. -/
  single : ∀ i, |valence G i-d| ≤ 2*η*d
  /-- Cancellation among neighbor errors. -/
  signed : ∀ i, |∑ j ∈ G.neighborFinset i, (valence G j-d)| ≤ 5*η^2*d^2

omit [DecidableEq V] in
/-- The uniform cap needed for local tree exposure. -/
theorem Accurate.capped (h : Accurate G d η) : Capped G (2*d) := by
  intro i
  linarith [(abs_le.mp (h.single i)).2,mul_le_mul_of_nonneg_right h.small h.positive.le]

/-- A deterministic implication of the row and drift tests. -/
theorem from_tests (h : Tested p G) (hd : scale (Fintype.card V) p = d) (hp : 0 < d)
    (hk : 2 ≤ depth (Fintype.card V)) (hs : 0 < η) (hu : η ≤ 1/2) (ho : 1 ≤ η^2*d)
    (hc : spread (Fintype.card V) p ≤ η) (hr : ρ (Fintype.card V) ≤ η) :
    Accurate G d η := by
  have hx : 0 < scale (Fintype.card V) p := hd.symm ▸ hp
  have hv : 0 ≤ width (depth (Fintype.card V)) d := by unfold width; positivity
  have ht : width (depth (Fintype.card V)) d ≤ η*d := by
    rwa [spread,hd,div_le_iff₀ hp] at hc
  have hf (i : V) : |rowSum p G i 1| ≤ η*d := by
    have he := h.1.2 i 1 (by decide) (by omega)
    rw [pow_one,hd] at he
    exact he.trans ht
  have hj (i : V) : |valence G i-d| ≤ 2*η*d := by
    have ha := hf i
    rw [row_one,hd,abs_le] at ha
    have he := mul_le_mul_of_nonneg_right (show η^2 ≤ η by nlinarith) hp.le
    rw [abs_le]
    constructor <;> linarith [p.2.1,p.2.2]
  refine ⟨hp,hs,hu,ho,hj,?_⟩
  intro i
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have h₁ : |rowSum p G i 2| ≤ η^2*d^2 := by
    have he := h.1.2 i 2 (by decide) hk
    rw [hd] at he
    exact he.trans ((pow_le_pow_left₀ hv ht 2).trans_eq (mul_pow η d _))
  have h₂ : |(p:ℝ)*totalNoise p G| ≤ η^2*d^2 := by
    have he := signed_mean h hn hx
    rw [hd] at he
    rw [sq η]
    exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul hr hc
      (spread_nonneg _ _) hs.le) (sq_nonneg _))
  have h₃ : |(p:ℝ)*rowSum p G i 1| ≤ η^2*d^2 := by
    rw [abs_mul,abs_of_nonneg p.2.1]
    have he := (mul_le_of_le_one_left (abs_nonneg (rowSum p G i 1)) p.2.2).trans (hf i)
    linarith [mul_le_mul_of_nonneg_right hu hp.le,mul_le_mul_of_nonneg_right ho hp.le]
  have h₄ : |(p:ℝ)*valence G i| ≤ 2*η^2*d^2 := by
    have hz : 0 ≤ valence G i := by rw [valence_eq]; positivity
    rw [abs_mul,abs_of_nonneg p.2.1,abs_of_nonneg hz]
    linarith [mul_le_of_le_one_left hz p.2.2,(abs_le.mp (hj i)).2,
      mul_le_mul_of_nonneg_right hu hp.le,mul_le_mul_of_nonneg_right ho hp.le]
  have he := signed_neighbors p G i
  rw [hd] at he
  rw [he]
  rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
