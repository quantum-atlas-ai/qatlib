/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalScale

@[expose] public section

/-!
# Finite bounds in the thermal limiting model

The constants depend only on the model. They separate the linear term,
the free curvature and the ordered-pair contribution of a pass. The
truncated map carries a growth factor which tends to one.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Thermal

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder

variable {D m : ℕ}

/-- Maximum over the nonempty bath list. -/
def peak (hm : 0 < m) (f : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0,hm⟩,Finset.mem_univ _⟩ f

theorem le_peak (hm : 0 < m) (f : Fin m → ℝ) (i : Fin m) : f i ≤ peak hm f :=
  Finset.le_sup' f (Finset.mem_univ i)

/-- Largest one-interaction generator estimate. -/
def maxRate (hm : 0 < m) (H : Operator D) (V : Fin m → Operator D) :=
  peak hm fun i => rate (share m H) (V i)

/-- Largest one-interaction remainder estimate. -/
def maxTail (hm : 0 < m) (H : Operator D) (V : Fin m → Operator D) (ω : Fin m → ℝ) :=
  peak hm fun i => tailRate (share m H) (V i) (ω i)

/-- Free-system curvature estimate per collision. -/
def bend (m : ℕ) (H : Operator D) := 2 * (‖H‖ / m) ^ 2

theorem maxRate_nonneg (hm : 0 < m) (H : Operator D) (V : Fin m → Operator D) :
    0 ≤ maxRate hm H V :=
  le_trans (by unfold rate; positivity)
    (le_peak hm (fun i => rate (share m H) (V i)) ⟨0,hm⟩)

theorem maxTail_nonneg (hm : 0 < m) (H : Operator D) (V : Fin m → Operator D)
    (ω : Fin m → ℝ) : 0 ≤ maxTail hm H V ω :=
  le_trans (tailRate_nonneg _ _ _)
    (le_peak hm (fun i => tailRate (share m H) (V i) (ω i)) ⟨0,hm⟩)

/-- The per-pass Hamiltonian family at the simulation step size. -/
def baths (H : Operator D) (V : Fin m → Operator D) (ω : Fin m → ℝ) (t : ℝ) (n : ℕ) :=
  joints H V ω (fun _ => (Real.sqrt (t/n))⁻¹)

/-- Step-independent error coefficient of the physical channel. -/
def cost (hm : 0 < m) (G : GKSL D) (V : Fin m → Operator D) (ω : Fin m → ℝ) :=
  coefficient G m (maxRate hm G.ham V) (bend m G.ham + maxTail hm G.ham V ω)

theorem cost_nonneg (hm : 0 < m) (G : GKSL D) (V : Fin m → Operator D)
    (ω : Fin m → ℝ) : 0 ≤ cost hm G V ω :=
  coefficient_nonneg _ _ (maxRate_nonneg hm _ _)
    (add_nonneg (by unfold bend; positivity) (maxTail_nonneg hm _ _ _))

/-- At every nonzero step no longer than one, both induced-norm bounds hold.
No expansion coefficient is supplied as an accuracy hypothesis. -/
theorem limiting_bounds {G : GKSL D} {V : Fin m → Operator D} {p : Fin m → ℝ}
    (hm : 0 < m) (h : Matches G V p) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ω : Fin m → ℝ) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) (hs : t / n ≤ 1) :
    correspondenceError G (baths G.ham V ω t n) (fun i => state (p i)) t n ≤
      t ^ 2 / n * cost hm G V ω ∧
    secondError G (baths G.ham V ω t n) (fun i => state (p i)) t n ≤
      Real.exp (t ^ 2 / n * (m * maxTail hm G.ham V ω)) * (t ^ 2 / n *
        coefficient G m (maxRate hm G.ham V) (bend m G.ham)) := by
  let τ := t / n
  let A := maxRate hm G.ham V
  let B := bend m G.ham
  let R := maxTail hm G.ham V ω
  have ha : 0 ≤ A := maxRate_nonneg _ _ _
  have hb : 0 ≤ B := by unfold B bend; positivity
  have hr : 0 ≤ R := maxTail_nonneg _ _ _ _
  have ht' : 0 < τ := by unfold τ; positivity
  have hv (i : Fin m) : rate (share m G.ham) (V i) ≤ A :=
    le_peak hm (fun j => rate (share m G.ham) (V j)) i
  have hw (i : Fin m) : bias (share m G.ham) (V i) (Real.sqrt τ)⁻¹ τ ≤ τ ^ 2 * B := by
    rw [limiting_bias _ _ ht', share_norm]
    exact le_rfl
  have hu (i : Fin m) : tail (share m G.ham) (V i) (ω i) (Real.sqrt τ)⁻¹ τ ≤ τ ^ 2 * R :=
    (limiting_tail _ _ _ ht' hs).trans
      (mul_le_mul_of_nonneg_left (le_peak hm (fun j => tailRate (share m G.ham) (V j) (ω j)) i) (sq_nonneg _))
  obtain ⟨hc,hd⟩ := comparison hm h hp ω (fun _ => (Real.sqrt τ)⁻¹) hn ht.le hv hw hu
  constructor
  · rw [← mul_add] at hc
    exact hc.trans (scale_coefficient G m n hn ha (add_nonneg hb hr) hs)
  · have he : (n : ℝ) * (m * (τ ^ 2 * R)) = t ^ 2 / n * (m * R) := by
      unfold τ
      field_simp
    rw [he, mul_comm (n : ℝ) (Real.exp _), mul_assoc] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (scale_coefficient G m n hn ha hb hs)
      (Real.exp_pos _).le)

end Qatlib.Papers.RepeatedLind23.MainResults.Thermal
