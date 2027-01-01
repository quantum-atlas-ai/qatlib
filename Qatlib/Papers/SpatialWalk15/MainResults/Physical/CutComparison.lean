/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CutParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A binomial recurrence valid at both parities of cut size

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
namespace Boundary
open Regular Forest

variable {V : Type} [Fintype V] [DecidableEq V] {G A : SimpleGraph V} {S T U : Finset V}
variable {i u v w x y : V} {k r n m j s l t L : ℕ} {a b c d h p q ε δ : ℝ}
variable {x₀ Z : ℝ} {N : ℕ → ℝ}


/-- Real counts at successive radii for each parity of the cut size. -/
structure Progression (N : ℕ → ℝ) (Z x₀ : ℝ) (L : ℕ) : Prop where
  /-- Nonnegative counts. -/
  nonneg : ∀ j, 0 ≤ N j
  /-- Bound by the full sample. -/
  cap : ∀ j, N j ≤ Z
  /-- Square root of the ratio is at least one. -/
  base : 1 ≤ x₀
  /-- Scaled recurrence. -/
  step : ∀ j, stage j < L →
    N j * (((L-stage j:ℕ):ℝ)*x₀)^2 ≤ N (j+2) * ((stage j+1:ℕ):ℝ)^2

/-- The recurrence for the actual labelled sample meets these real
bounds without conditioning on a nonempty sample space. -/
theorem CutData.progression (S : Finset V) (h : CutData (Fintype.card V) k S.card) :
    Progression (fun j => (stratum k S j).card) (family V k).card
      (ratio (Fintype.card V) S.card) (trials S.card) := by
  refine ⟨fun j => Nat.cast_nonneg _,fun _ => Nat.cast_le.mpr (Finset.card_filter_le _ _),
    h.ratio_one,?_⟩
  intro j hj
  let n := Fintype.card V
  let s := S.card
  let L := trials s
  let x₀ := ratio n s
  let a := ((L-stage j:ℕ):ℝ)
  have hu : (2:ℝ)*a ≤ ((s*k-j:ℕ):ℝ) := by
    unfold a L s
    exact_mod_cast h.left hj.le
  have hv : (2:ℝ)*a*x₀^2 ≤ (((n-s)*k-j-2*k^2:ℕ):ℝ) := h.right hj.le
  have hb : (j:ℝ)+2 ≤ 2*((stage j+1:ℕ):ℝ) := by
    exact_mod_cast (show j+2 ≤ 2*(stage j+1) by unfold stage; omega)
  have ht : ((stratum k S j).card:ℝ)*(((s*k-j:ℕ):ℝ)*(((n-s)*k-j-2*k^2:ℕ):ℝ)) ≤
      (stratum k S (j+2)).card*((j:ℝ)+2)^2 := by
    unfold s n
    exact_mod_cast recurrence k S j
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hh := mul_le_mul hu hv (by positivity) (by positivity)
  have hc := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (stratum k S j).card)
  have hf := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 2)
    (Nat.cast_nonneg (α := ℝ) (stratum k S (j+2)).card)
  change ((stratum k S j).card:ℝ)*(a*x₀)^2 ≤ _
  linarith

/-- Binomial coefficient with the bias included. -/
def weight (L : ℕ) (x₀ : ℝ) (r : ℕ) := (L.choose r:ℝ)*x₀^r

/-- Ratio identity without division or nonzero hypotheses. -/
theorem weight_step (L : ℕ) (x₀ : ℝ) (r : ℕ) :
    weight L x₀ (r+1) * ((r+1:ℕ):ℝ) = weight L x₀ r * (((L-r:ℕ):ℝ)*x₀) := by
  have ht : (L.choose (r+1):ℝ)*((r+1:ℕ):ℝ) = (L.choose r:ℝ)*((L-r:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq L r
  rw [weight,weight,pow_succ]
  linarith [congrArg (fun y : ℝ => y*(x₀^r*x₀)) ht]

end Boundary

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
