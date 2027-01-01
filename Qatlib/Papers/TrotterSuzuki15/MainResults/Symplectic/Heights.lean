/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Rows
public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Control of the entire Lie-family height from the input alone
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {g : Flow D}


/-- Propagation of an initial graph-norm bound under any single
stable flow. The common input domain need not be complete. -/
theorem graph_growth (h : Stable g H) {K y : ℝ} (hk : 0 ≤ K) (hy : 0 ≤ y)
    (hb : ∀ i, Row H (ad g.gen (H i)) K)
    (v : D) (hv : ∀ i, ‖H i v‖ ≤ y) {t : ℝ} (ht : 0 ≤ t) (i : J) :
    ‖H i (g.act t v)‖ ≤ y*Real.exp (K*t) := by
  let f := fun s : ℝ => fun j => g.act (-s) (H j (g.act s v))
  let d := fun s : ℝ => fun j => -(g.act (-s) (ad g.gen (H j) (g.act s v)))
  have hd (s : ℝ) : HasDerivAt f (d s) s := by
    apply hasDerivAt_pi.mpr
    intro j
    have he := g.inverse_moving (h.compatible j v s)
    rw [← neg_sub,map_neg] at he
    exact he
  have h₀ : ‖f 0‖ ≤ y := by
    apply (pi_norm_le_iff_of_nonneg hy).mpr
    intro j
    simpa only [f,neg_zero,g.zero] using hv j
  have hnorm (s : ℝ) (j : J) : ‖H j (g.act s v)‖ ≤ ‖f s‖ := by
    have he := norm_le_pi_norm (f s) j
    simpa only [f,LinearIsometryEquiv.norm_map] using he
  have hd' (s : ℝ) : ‖d s‖ ≤ K * ‖f s‖ + 0 := by
    rw [add_zero]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    simp only [d,norm_neg,LinearIsometryEquiv.norm_map]
    exact (hb j).apply_le _ (norm_nonneg _) (hnorm s)
  have he := norm_le_gronwallBound_of_norm_deriv_right_le
    (a := 0) (b := t) (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt) h₀ (fun s _ => hd' s) t (right_mem_Icc.mpr ht)
  rw [gronwallBound_ε0,sub_zero] at he
  exact (hnorm t i).trans he

/-- Summing the commutator rows over the actual list gives an
explicit row budget for the total generator. -/
theorem total_row {hs : List (Flow D)} {γ : J → J → J → ℝ}
    (h : Invariant hs g H γ) {B : ℝ} (hr : RowBound γ B) (i : J) :
    Row H (ad g.gen (H i)) (hs.length*B) := by
  rw [h.sum]
  suffices ∀ xs : List (Flow D), (∀ f ∈ xs, f ∈ hs) →
      Row H (ad (xs.map Flow.gen).sum (H i)) (xs.length*B) from this hs (by simp)
  intro xs hm
  induction xs with
  | nil => exact ⟨0,by simp [ad],by simp⟩
  | cons f xs ih =>
    obtain ⟨j,hj⟩ := h.active f (hm f List.mem_cons_self)
    have hp : Row H (ad f.gen (H i)) B :=
      ⟨γ j i,by rw [hj,h.rows];rfl,hr j i⟩
    rw [List.map_cons,List.sum_cons,left_add,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm _ B]
    exact hp.add (ih fun _ ha => hm _ (List.mem_cons_of_mem _ ha))

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
