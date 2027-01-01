/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.NoBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Simultaneous failure for initial and full-family heights
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
open scoped Real
variable {u : Test δ} {a b : ℝ} {z : Ambient}
open SourceTermCount
variable {p r : ℕ} {s y M L : ℝ}

/-- For every positive integer order and every proposed
multiplicative constant and additive allowance, all sufficiently
fine scales defeat both (5) and (14). This holds simultaneously
for the two height conventions and every tolerance in the stated
range, while y, yt/ε and the expression in (5) all exceed M. -/
theorem nonuniform (hp : 0 < p) (hC : 0 ≤ C) (hL : 0 ≤ L) (hM : 1 ≤ M) :
    ∀ᶠ s : ℝ in atTop, ∀ hs : 1 ≤ s,
      let hd := (valid hs).1
      let hb := (valid hs).2
      Presented hd hb ∧ ∀ n : ℕ, 0 < n → ∀ ε : ℝ, Accuracy s ε → Fails hd hb n p ε C L M := by
  have hN : 0 ≤ L+(size p:ℝ) := by positivity
  filter_upwards [grows hM,quartic ((C+10)*coefficientCost p) hN] with s hg hq hs
  refine ⟨presented _ _,fun n hn ε he => ?_⟩
  obtain ⟨hy,hr,hc⟩ := hg hs n hn ε he
  have hl := height_scale hs hn
  have h₁ := charge_upper hp hs ((zero_le_one.trans hM).trans hy)
    (he.pos hs) (hM.trans hr) (ratio hs he hl.1 hl.2).2.2
  refine fails_of_small _ _ hp hC hL hM (he.pos hs) he.2 rfl hy hr (hc p hp) ?_
  rw [mul_assoc (C+10)] at hq
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_left h₁ (by positivity)) _) (valid hs).1.le) hq

/-- A single physical instance witnesses the two height failures
both at a fixed tolerance and at an arbitrarily small tolerance.
The algebraic data, time and generators are fixed across these
four tests of this instance. -/
theorem examples (hp : 0 < p) (hC : 0 ≤ C) (hL : 0 ≤ L) (hM : 1 ≤ M)
    {η : ℝ} (hη : 0 < η) :
    ∃ (δ : ℝ) (hd : 0 < δ) (hb : δ ≤ 1) (ε : ℝ),
      0 < ε ∧ ε ≤ η ∧ Presented hd hb ∧
        ∀ n ∈ ([2,3] : List ℕ), Fails hd hb n p (1/16) C L M ∧ Fails hd hb n p ε C L M := by
  obtain ⟨s,hg,hs,hu⟩ := ((nonuniform hp hC hL hM).and
    ((eventually_ge_atTop (1:ℝ)).and (eventually_ge_atTop (1/η)))).exists
  have hv : 0 < s := zero_lt_one.trans_le hs
  refine ⟨spacing s,(valid hs).1,(valid hs).2,1/(16*s^2),by positivity,?_,(hg hs).1,?_⟩
  · have he := (div_le_iff₀ hη).mp hu
    rw [div_le_iff₀ (by positivity)]
    have hx : s ≤ 16*s^2 := by nlinarith
    exact he.trans ((mul_le_mul_of_nonneg_right hx hη.le).trans_eq (mul_comm _ _))
  intro n hn
  have h : 0 < n := by simp at hn; omega
  exact ⟨(hg hs).2 n h _ (endpoints hs).2,(hg hs).2 n h _ (endpoints hs).1⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
