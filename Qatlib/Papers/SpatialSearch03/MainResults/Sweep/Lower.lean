/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.BoxTest
public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.InverseTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A lower-bound criterion without a uniform rate cap

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

/-- At fixed positive success every nonnegative, continuous, decreasing
rate requires time at least a positive constant times f. The constant
and the side threshold are independent of the rate and marked vertex. -/
def RequiresTime (d : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
    ∀ (w : V n d) (γ : ℝ → ℝ) (t : ℝ), Continuous γ → 0 ≤ t →
    AntitoneOn γ (Set.Icc 0 t) → 0 ≤ γ t → p ≤ hit w γ t → f n ≤ C*t

/-- A hopping value above which the state is still close to the
original uniform mode in magnitude. -/
def Threshold (n d : ℕ) [NeZero n] (p R : ℝ) : Prop :=
  0 < R ∧ 4*ThetaSums.latSum1 n d ≤ R ∧ 4*(n:ℝ)^2 ≤ p*(R*(n:ℝ)^d)

/-- Combine the two tests. The low-frequency box absorbs the endpoint
cost of the unbounded reciprocal multiplier. -/
theorem lower_pair [NeZero d] (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ)
    {p R t : ℝ} (ht : 0 ≤ t) (hm : AntitoneOn γ (Set.Icc 0 t)) (hend : 0 ≤ γ t)
    (hp : 0 < p) (hn : 4 ≤ p*(n:ℝ)^d) (hh : p ≤ hit w γ t)
    (hR : Threshold n d p R) {r : ℕ} (hb : r ≤ n)
    (hx : 3 ≤ Real.sqrt ((r:ℝ)^d)*(p/16)) :
    (n:ℝ)^2 + width n d ≤ (boxConstant d r+(16+2*boxConstant d r)/p)*(R*t) := by
  obtain ⟨hu,hr,hs⟩ := hR
  have h1 := box_lower w h ht hm hend hp hn hh hr hu hs hb hx
  have h2 := width_lower w h ht hm hend hp hn hh hr hu hs
  rw [add_mul,div_mul_eq_mul_div]
  refine add_le_add (by linarith) ((le_div_iff₀ hp).mpr ?_)
  linarith

/-- A statement about the two lattice moments implies a time bound
for all monotone schedules at constant success. -/
theorem requires_of_threshold (hd : 0 < d) {f : ℕ → ℝ}
    (h : ∀ p : ℝ, 0 < p → ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∃ R, Threshold n d p R ∧ R*f n ≤ D*((n:ℝ)^2 + width n d)) :
    RequiresTime d f := by
  have : NeZero d := ⟨hd.ne'⟩
  intro p hp
  obtain ⟨D,hD,hx⟩ := h p hp
  obtain ⟨r,_,hr⟩ := test_radius hd hp
  have hb : 0 ≤ boxConstant d r := by unfold boxConstant; positivity
  have hn : Tendsto (fun n : ℕ => p*(n:ℝ)^d) atTop atTop :=
    ((tendsto_pow_atTop hd.ne').comp tendsto_natCast_atTop_atTop).const_mul_atTop hp
  refine ⟨D*(boxConstant d r+(16+2*boxConstant d r)/p),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop r,hn.eventually (eventually_ge_atTop 4),hx]
    with n hnr hnp hst
  intro inst w γ t hg ht hm hend hh
  obtain ⟨R,hR,hf⟩ := hst
  apply le_of_mul_le_mul_left _ hR.1
  refine hf.trans ((mul_le_mul_of_nonneg_left
    (lower_pair w hg ht hm hend hp hnp hh hR hnr hr) hD.le).trans_eq ?_)
  ring

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
