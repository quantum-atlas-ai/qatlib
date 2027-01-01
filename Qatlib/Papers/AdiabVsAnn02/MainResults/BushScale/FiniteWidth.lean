/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Short
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A positive gap for bounded terminal thickness
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {K P Q : ℕ → ℕ} {C R T : ℕ → Fin 2} {X Y : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- The local block energy of the selected row stays within a bounded
amount of the actual ground level in a thin window. -/
theorem thin_block (g : Boundary U S X₀ Y₀ X) (e : Packet U S (fun _ => 1) X Y P I J C)
    (ht : Limited U (thickness S)) :
    ∃ M : ℝ, ∀ᶠ n in U, block n (I n) (S n)-energy n (S n) (X n) ≤ M := by
  obtain ⟨r,hr⟩ := (ht.mul (end_thin g e.sites.2.1 ht)).add (limited g.setup.small)
  refine ⟨r+1,?_⟩
  filter_upwards [e.data,hr] with n hn hh
  have hp := (le_abs_self _).trans hh
  have he := hn.low
  have hu := thin_hops hn.pin.band.path (hn.right.trans hn.last.1) (C n)
  unfold thickness at hp
  rw [site] at he
  linarith only [hp,he,hu]

/-- A positive finite limiting thickness permits a single
size-independent comparison of all amplitudes up to the pin. -/
theorem thin_transfer (g : Boundary U S X₀ Y₀ X) (e : Packet U S (fun _ => 1) X Y P I J C)
    (ht : Tendsto (thickness S) U (𝓝 t)) (hp : 0 < t) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ n in U, ∀ k, I n ≤ k → k ≤ J n →
      X n (C n) (I n) ≤ R*X n 1 k := by
  obtain ⟨m,hm⟩ := thin_length g e (limited ht)
  obtain ⟨b,hb⟩ := thin_roots g e.sites.2.1 (limited ht)
  obtain ⟨M,hM⟩ := thin_block g e (limited ht)
  let r := max 1 (M/(t/16))
  have hr : 1 ≤ r := le_max_left _ _
  have hv : M ≤ t/16*r := (div_le_iff₀' (by positivity : 0 < t/16)).mp (le_max_right _ _)
  refine ⟨(max 1 b)^2*r^m,one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_max_left _ _)) (one_le_pow₀ hr),?_⟩
  filter_upwards [hm,hb,hM,ht.eventually (lt_mem_nhds (half_lt_self hp)),e.data]
    with n hn hh he hw hc
  intro k hi hk
  have hl : M ≤ (1-S n)*√(N n)/8*r := by
    apply hv.trans
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hr)
    unfold thickness at hw
    linarith only [hw]
  have hu := hn.2
  have hf := hc.left
  exact short_transfer hc.pin.band hi (hk.trans hc.last.1) he hr hl
    ((le_abs_self _).trans (hh.trans (le_max_right 1 b))) (by omega) (C n)

/-- A bounded limiting thickness, including zero, forces a positive
size-independent gap along the chosen sequence. -/
theorem bounded_width (g : Boundary U S X₀ Y₀ X) (e : Packet U S (fun _ => 1) X Y P I J C)
    (h : Limited U (thickness S)) : Sharp U S (fun _ => 1) := by
  obtain ⟨t,ht⟩ := h.limit
  have hp : 0 ≤ t := ge_of_tendsto ht (g.pair.mono fun _ hn =>
    mul_nonneg (sub_nonneg.mpr hn.stop.le) (sqrt_nonneg _))
  rcases hp.eq_or_lt with rfl|hp
  · exact narrow_lower g e ht
  obtain ⟨r,hr,hx⟩ := thin_transfer g e ht hp
  obtain ⟨m,hm⟩ := thin_length g e h
  have hh : Limited U (fun n => 1*length (P n) (J n)^2/1) := by
    refine ⟨(m:ℝ)^2,?_⟩
    filter_upwards [hm,e.ordered] with n hn hv
    have hl : (P n:ℝ) ≤ J n := by exact_mod_cast hv.1.trans hv.2.1
    rw [one_mul,div_one,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (by unfold length;linarith only [hl]) hn.1 _
  apply e.kinetic (G := fun _ => 1) (end_excess g e) hr hx
    (Eventually.of_forall fun _ => zero_lt_one) hh (lt_min zero_lt_one
      (show 0 < t/8 by positivity))
  · exact g.setup.modes.mono fun _ hn => by
      rw [mul_one]
      exact (min_le_left _ _).trans hn.path.root
  filter_upwards [e.data,ht.eventually (lt_mem_nhds (half_lt_self hp))] with n hn hu
  intro k _ hk
  rw [mul_one]
  apply (min_le_right _ _).trans
  apply le_trans _ (thickness_lower (hk.trans_le hn.last.1) hn.pin.band.path.time.2)
  unfold thickness at hu
  linarith only [hu]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
