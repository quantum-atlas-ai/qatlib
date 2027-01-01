/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Taylor
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.MeasureJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Remainders at displaced inputs disappear independently of the error budget
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- A sufficient local growth condition. The auxiliary bounds on
one-pulse displaced inputs are used only to establish convergence.
They never enter the error or cost expression. -/
def Controlled (hs : List (Flow D)) (N : ℕ) (d : ℝ) : Prop :=
  ∀ g, Fraction hs g → ∀ v : D, ∃ b : ℕ → ℝ,
    (∀ j, 0 ≤ b j) ∧ (∀ s ∈ Icc 0 d, Measured hs (g.act (-s) v) b) ∧
      Tendsto (fun n => weight (N*d) n * b n) atTop (𝓝 0)

variable {hs : List (Flow D)} {V : Submodule ℝ (Operator D)} {g f : Flow D}
  {N : ℕ} {u d : ℝ} {b : ℕ → ℝ}

/-- Splitting a degree below n between the first pulse and the
tail has a total n-th remainder weight at most that of all N letters. -/
theorem residual_weight {m : ℕ} (hm : m+1 ≤ N) (hu : u ∈ Icc 0 d)
    (n : ℕ) :
    (∑ j : Fin n, weight (m*u) j.val * weight u (n-j.val)) ≤ weight (N*d) n := by
  obtain ⟨hu,hd⟩ := hu
  have hs := split_weight (m*u) u n
  refine le_trans (b := weight (m*u+u) n) ?_ ?_
  · linarith only [hs,weight_nn (show 0 ≤ (m:ℝ)*u by positivity) n]
  rw [show (m:ℝ)*u+u = ((m+1:ℕ):ℝ)*u by push_cast; ring]
  unfold weight
  gcongr

/-- A single term of the triangular truncation. Its total degree
is n, including all derivatives of the head and tail. -/
theorem Regular.residual_term (h : Regular hs V) (hg : Fraction hs g)
    (xs : List (Flow D)) (hx : ∀ x ∈ xs, Fraction hs x) (hf : Fraction hs f)
    (v : D) (hu : u ∈ Icc 0 d) (hb : ∀ j, 0 ≤ b j)
    (hm : ∀ s ∈ Icc 0 d, Measured hs (g.act (-s) v) b)
    (n : ℕ) (j : Fin n) :
    let Y := jet (xs.map Flow.gen) f.gen j.val
    ‖u^j.val • (conjugate g u Y - single g.gen Y (n-j.val) u) v‖ ≤
      weight (xs.length*u) j.val * weight u (n-j.val) * b n := by
  have hu0 := hu.1
  have hj := weight_nn (Nat.cast_nonneg (α := ℝ) xs.length) j.val
  have he := h.remainder hg (h.jet_mem xs hx (h.scaled hf) j.val) v (n-j.val)
    hu0 (mul_nonneg hj (hb n)) (by
      intro s hs'
      have hm' := (hm s (Icc_subset_Icc_right hu.2 hs')).iterate_bound hg xs hx hf
        j.val (n-j.val)
      rw [Nat.add_sub_of_le j.isLt.le] at hm'
      exact hm')
  dsimp only
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ u^j.val)).trans_eq (by
    unfold weight
    rw [mul_pow]
    ring)

/-- Conjugating a truncated tail differs from the truncation of
the full prefix by at most a single n-th factorial weight. -/
theorem Regular.residual (h : Regular hs V) (hg : Fraction hs g)
    (xs : List (Flow D)) (hx : ∀ x ∈ xs, Fraction hs x) (hf : Fraction hs f)
    (hn : xs.length+1 ≤ N) (v : D) (hu : u ∈ Icc 0 d) (hb : ∀ j, 0 ≤ b j)
    (hm : ∀ s ∈ Icc 0 d, Measured hs (g.act (-s) v) b) (n : ℕ) :
    ‖conjugate g u (truncation (xs.map Flow.gen) f.gen n u) v -
      truncation ((g::xs).map Flow.gen) f.gen n u v‖ ≤ weight (N*d) n * b n := by
  rw [List.map_cons,truncation_cons,truncation,map_sum,
    LinearMap.sum_apply,LinearMap.sum_apply,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (residual_weight hn hu n) (hb n))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [map_smul,LinearMap.smul_apply,← smul_sub]
  exact h.residual_term hg xs hx hf v hu hb hm n j

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
