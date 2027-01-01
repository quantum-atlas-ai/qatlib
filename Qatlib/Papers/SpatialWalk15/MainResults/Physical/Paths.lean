/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Choices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A recursive bound for arbitrary dependent walks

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
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {x z b d a t : ℝ} {ι : Type} [Fintype ι]

/-- The estimate keeps an arbitrary prefix of previously exposed edges.
This also permits a new walk segment to restart at a prescribed vertex. -/
def PathEstimate (p : unitInterval) (k : ℕ) (f : SimpleGraph V → ℝ) :=
  ∀ (m : ℕ) (w : Fin m → Sym2 V) (r : ℕ) (z x : ℝ),
    m+k ≤ r → 0 ≤ z → 1 ≤ x → (p:ℝ) ≤ z*x^2 → (Fintype.card V:ℝ)*z ≤ r →
    |mean p (fun G => (∏ i, noise p G (w i))*f G)| ≤
      z^(Finset.univ.image w).card * x^(m+k) * (2*(r:ℝ))^k

/-- At the end of a walk one can retain any fixed coefficient bounded
by one, e.g. the indicator of a return to the root. -/
theorem constant_path (p : unitInterval) (ha : |a| ≤ 1) :
    PathEstimate p 0 (fun _ : SimpleGraph V => a) := by
  intro m w r z x _ hz hx hp _
  simp_rw [mul_comm _ a]
  rw [mean_mul,abs_mul,Nat.add_zero,pow_zero,mul_one]
  have he := noise_bound w hz hx hp
  rw [Fintype.card_fin] at he
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans he

/-- A sum over all possible next vertices extends the path by one edge. -/
theorem step_path {f : V → SimpleGraph V → ℝ} (v : V)
    (h : ∀ i, PathEstimate p k (f i)) :
    PathEstimate p (k+1) (fun G => ∑ i, noise p G s(v,i) * f i G) := by
  intro m w r z x hm hz hx hp hn
  have he : m+1+k = m+(k+1) := by omega
  have hu : ∀ i,
      |mean p (fun G => (∏ j, noise p G (w j)) * (noise p G s(v,i) * f i G))| ≤
        z^(insert s(v,i) (Finset.univ.image w)).card * x^(m+(k+1)) * (2*(r:ℝ))^k := by
    intro i
    have hi := h i (m+1) (Fin.cons s(v,i) w) r z x (he.le.trans hm) hz hx hp hn
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,letters_cons,he] at hi
    simpa only [mul_assoc,mul_left_comm] using hi
  simp_rw [Finset.mul_sum]
  rw [mean_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hu i).trans ?_)
  have hc : (Finset.univ.image w).card ≤ r :=
    Finset.card_image_le.trans (by rw [Finset.card_univ,Fintype.card_fin]; omega)
  have ht := next_weight v (Finset.univ.image w) hz
  have hv : ((Finset.univ.image w).card:ℝ) + (Fintype.card V:ℝ)*z ≤ 2*(r:ℝ) := by
    linarith [show ((Finset.univ.image w).card:ℝ) ≤ r by exact_mod_cast hc]
  rw [← Finset.sum_mul,← Finset.sum_mul]
  have h₀ := le_trans zero_le_one hx
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (ht.trans (mul_le_mul_of_nonneg_left hv (by positivity))) (by positivity))
    (by positivity)).trans_eq ?_
  rw [pow_succ (2*(r:ℝ))]
  ring

/-- With the empty prefix, the same estimate bounds the actual mean. -/
theorem PathEstimate.bound {f : SimpleGraph V → ℝ} (h : PathEstimate p k f)
    (hz : 0 ≤ z) (hx : 1 ≤ x) (hp : (p:ℝ) ≤ z*x^2) (hn : (Fintype.card V:ℝ)*z ≤ k) :
    |mean p f| ≤ (x*(2*(k:ℝ)))^k := by
  simpa [mul_pow] using h 0 Fin.elim0 k z x (by simp) hz hx hp hn

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
