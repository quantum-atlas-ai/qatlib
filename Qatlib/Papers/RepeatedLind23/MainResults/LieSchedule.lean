/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.InteractionCommutators

@[expose] public section

/-!
# An integer first-order schedule for the whole collision algorithm

The label-specific segment counts charge the ordered commutator sum. A
nonempty word still has one segment when every commutator is zero. The
reported length is that of the unfused product, before any gate merging.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.TrotterFormula.LieStrang

variable {D L m : ℕ}

/-- Least positive integer above a nonnegative sufficient real count. -/
def positiveCeil (x : ℝ) := max 1 ⌈x⌉₊

theorem positiveCeil_pos (x : ℝ) : 0 < positiveCeil x :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem positiveCeil_ge (x : ℝ) : x ≤ positiveCeil x :=
  (Nat.le_ceil x).trans (by exact_mod_cast (le_max_right 1 ⌈x⌉₊))

theorem positiveCeil_le {x : ℝ} (hx : 0 ≤ x) : (positiveCeil x : ℝ) ≤ x + 1 := by
  rw [positiveCeil, Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) (Nat.ceil_lt_add_one hx).le

/-- A local tolerance `δ/2` is sufficient for the exponential word. -/
def segments (H : Fin L → Joint D) (τ δ : ℝ) :=
  positiveCeil (τ ^ 2 * commCost H / δ)

theorem segments_bounds (H : Fin L → Joint D) (τ : ℝ) {δ : ℝ} (hd : 0 < δ) :
    0 < segments H τ δ ∧
    τ ^ 2 / (2 * segments H τ δ) * commCost H ≤ δ/2 ∧
    (segments H τ δ : ℝ) ≤ τ ^ 2 * commCost H / δ + 1 := by
  have hs : 0 < segments H τ δ := positiveCeil_pos _
  have he : τ ^ 2 * commCost H / δ ≤ segments H τ δ := positiveCeil_ge _
  have hc := comm_nonneg H
  refine ⟨hs,?_,positiveCeil_le (by positivity)⟩
  rw [div_le_iff₀ hd] at he
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Physical order used in the first- and higher-order schedules. -/
def terms (H : Fin L → Operator D) (V : Fin m → Operator D) (ω : Fin m → ℝ) (τ : ℝ) :=
  fun i => family m H (V i) (ω i) τ

theorem terms_sum {G : GKSL D} {H : Fin L → Operator D} (hH : ∑ j, H j = G.ham)
    (V : Fin m → Operator D) (ω : Fin m → ℝ) (t : ℝ) (n : ℕ) (i : Fin m) :
    ∑ j, terms H V ω (t/n) i j = Thermal.baths G.ham V ω t n i := by
  unfold terms
  rw [family_sum, hH]
  rfl

/-- A full, tolerance-safe replacement for a continuous first-order cost
formula. The local commutators in `segments` are evaluated by `family_cost`. -/
theorem lie_run {G : GKSL D} {V : Fin m → Operator D} {p : Fin m → ℝ}
    {H : Fin L → Operator D} (hh : ∀ j, (H j).IsHermitian) (hH : ∑ j, H j = G.ham)
    (hm : 0 < m) (h : Thermal.Matches G V p) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ω : Fin m → ℝ) {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    let n := count hm G V ω t ε
    let τ := t / n
    let δ := tolerance m n ε
    let K := terms H V ω τ
    let r := fun i => segments (K i) τ δ
    let U := fun i => lie (K i) τ (r i)
    Executes G U p n t ε ∧
      charge n (fun i => (lieWord (K i) τ (r i)).length) = n * (L+2) * ∑ i, r i ∧
      ∀ i, 0 < r i ∧ (r i : ℝ) ≤ τ ^ 2 * commCost (K i) / δ + 1 := by
  let n := count hm G V ω t ε
  let τ := t / n
  let δ := tolerance m n ε
  let K := terms H V ω τ
  let r := fun i => segments (K i) τ δ
  obtain ⟨hn,_,ha⟩ := Execution.schedule hm h hp ω ht he
  have hd : 0 < δ := tolerance_pos hm hn he
  have hr (i) := segments_bounds (K i) τ hd
  have hu (i) := lie_spec (family_hermitian m hh (V i) (ω i) τ) τ (hr i).1
  refine ⟨ha _ (fun i => (hu i).1) ?_,?_,fun i => ⟨(hr i).1,(hr i).2.2⟩⟩
  · intro i
    rw [← terms_sum hH]
    exact (hu i).2.2.trans (hr i).2.1
  · change charge n (fun i => (lieWord (K i) τ (r i)).length) = n * (L+2) * ∑ i, r i
    rw [charge_eq, Nat.mul_assoc]
    apply congrArg (n * ·)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (hu i).2.1

end Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula
