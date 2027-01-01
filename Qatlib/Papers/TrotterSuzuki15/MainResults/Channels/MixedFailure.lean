/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.MixedRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A pointwise obstruction to the estimate from first heights alone
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}
open SourceTermCount

/-- Failure of both proposed counts at a given height and
precision. The ratio and the claimed count may be required
to exceed a freely specified lower threshold. -/
def Miss (p : ℕ) (y ε C L M : ℝ) :=
  let r := sourceSegments p 2 (Trajectory.rowMax rows) y clock ε
  ε ≤ y*clock ∧ 0 < r ∧ M ≤ y*clock/ε ∧ M ≤ charge p y ε ∧
  ∀ xs : List (Gate Space), (∀ G ∈ xs, Legal G) →
    ((xs.length:ℝ) ≤ C*charge p y ε + L ∨ xs.length ≤ r*Wall.size p) →
    ∀ c : ℂ, ‖c‖ = 1 →
      ε < ‖c • evolution clock mixture - product xs mixture‖

/-- A comparison in one precision band rules out every
product at the proposed cost, even with a free global phase. -/
theorem band_failure (hy : 0 < y) (hp : 0 < p) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hM : 1 ≤ M)
    (he : tolerance (n+1) < ε) (hu : ε ≤ tolerance n)
    (hr : M ≤ y*clock/ε) (hh : M ≤ charge p y ε)
    (hx : ((C+10)*(coefficientCost p*dilation y^3)*resolution n^3 +
      (L+(Wall.size p:ℝ)))*spacing (resolution n) < 1/8) :
    Miss p y ε C L M := by
  have he' := (tolerance_pos _).trans he
  have ht : 0 ≤ clock := by linarith [clock_range.1]
  have hc := (zero_le_one.trans hM).trans hh
  have ha : ε ≤ y*clock := by simpa using (le_div_iff₀ he').mp (hM.trans hr)
  have hb : 0 < Trajectory.rowMax rows := by rw [beta];norm_num
  have hp' := Trajectory.segments_pos p (by norm_num : (1:ℝ) ≤ 2) hb hy.le ht he' ha
  refine ⟨ha,hp',hr,hh,fun xs hw ho c h₃ => lt_of_not_ge (fun h₀ => ?_)⟩
  have hN := mixed_lower n xs hw h₃ (h₀.trans hu)
  have hs := zero_lt_one.trans_le (resolution_ge n)
  rw [spacing,← div_eq_mul_one_div,div_lt_iff₀ (by positivity)] at hx
  have hq : (C+10)*charge p y ε ≤
      (C+10)*(coefficientCost p*dilation y^3)*resolution n^3 := by
    rw [mul_assoc (C+10)]
    exact mul_le_mul_of_nonneg_left (mixed_charge hp hy.le he (hM.trans hr)) (by positivity)
  have hsize : 0 ≤ (Wall.size p:ℝ) := Nat.cast_nonneg _
  rcases ho with h|h
  · linarith only [hx,hN,hq,h,hsize,hc]
  have hh' := (rounded hp hy.le he').2
  have h' : (xs.length:ℝ) ≤ (((sourceSegments p 2 (Trajectory.rowMax rows) y clock ε) *
      Wall.size p:ℕ):ℝ) := by exact_mod_cast h
  have hx' := h'.trans hh'
  linarith only [hx,hN,hq,hx',hL,mul_nonneg hC hc]

/-- Both costs fail at every sufficiently small positive
precision, with arbitrary fixed multiplicative and additive
slack. The height may be any fixed positive real number. -/
theorem precision_failure (hy : 0 < y) (hp : 0 < p) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hM : 1 ≤ M) :
    ∃ η > 0, ∀ ε : ℝ, 0 < ε → ε ≤ η → Miss p y ε C L M := by
  obtain ⟨a,ha,hh⟩ := mixed_grows hy hM
  obtain ⟨N,hN⟩ := eventually_atTop.mp (large_resolution.eventually
    (quartic ((C+10)*(coefficientCost p*dilation y^3))
      (add_nonneg hL (Nat.cast_nonneg (Wall.size p)))))
  refine ⟨min a (tolerance N),lt_min ha (tolerance_pos _),fun ε he hu => ?_⟩
  obtain ⟨k,hk,h1,h2⟩ := band he (hu.trans (min_le_right _ _))
  obtain ⟨hr,hq⟩ := hh ε he (hu.trans (min_le_left _ _))
  exact band_failure hy hp hC hL hM h1 h2 hr (hq p hp) (hN k hk)

/-- A single physical representation, a single normalized
input and the actual measured maximum height. All three
first generators act on the exact trajectory. No higher
unclosed product domain is postulated for this state. -/
theorem fixed_instance (hm : 0 < m) (hp : 0 < p) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hM : 1 ≤ M) :
    Fixed ∧ ‖mixture‖ = 1 ∧ mixture ∉ Set.range embed ∧
      (∀ i s, Moves (physical i) (evolution s mixture) (response i s)) ∧
      0 < fixedHeight m ∧ IsGreatest (observed m) (fixedHeight m) ∧
      ∃ η > 0, ∀ ε : ℝ, 0 < ε → ε ≤ η → Miss p (fixedHeight m) ε C L M :=
  ⟨fixed,mixture_norm,infinite,mixture_moves,(max_observed hm).1,(max_observed hm).2,
    precision_failure (max_observed hm).1 hp hC hL hM⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
