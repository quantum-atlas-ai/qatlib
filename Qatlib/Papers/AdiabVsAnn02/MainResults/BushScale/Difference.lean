/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Outer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Control of the absolute excursion on the extended boundary interval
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

private theorem radical_diff (hf : ∀ᶠ n in U, 0 ≤ F n) (hg : ∀ᶠ n in U, 0 ≤ G n)
    (hv : Tendsto (fun n => (√(F n)+√(G n))/D n) U (𝓝 a)) (ha : 0 < a)
    (hh : Limited U (fun n => √(N n)*(F n-G n)/D n)) :
    Limited U (fun n => √(N n)*(√(F n)-√(G n))) := by
  apply Limited.cancel _ hv ha
  apply hh.congr
  filter_upwards [hf,hg] with n h₁ h₂
  rw [← mul_div_assoc,mul_assoc,mul_comm (√(F n)-√(G n)),← sq_sub_sq,
    sq_sqrt h₁,sq_sqrt h₂]

/-- The enlarged interval past the pin retains bounded absolute excursion,
which is stronger than the relative leading coordinate limit. -/
theorem wide_excursion (g : Boundary U S X₀ Y₀ X)
    (ht : Tendsto (thickness S) U atTop) (hi : Soft U S (fun _ => 1) X I)
    (hk : Limited U (fun n => ((K n:ℝ)-I n)/thickness S n)) :
    Limited U (excursion X₀ K) := by
  have hu := wide_outer g ht hi hk
  have he : Limited U (fun n => √(N n)*(pos n (I n)-pos n (K n))/(1-S n)) := by
    apply hk.congr
    filter_upwards [g.pair] with n hn
    have hp := sub_pos.mpr hn.stop
    have hr := sqrt_pos.mpr (size_pos n)
    rw [← grid_difference n (I n) (K n),thickness]
    field_simp
    rw [sq_sqrt (size_pos n).le,mul_comm]
  have hv := end_root_scale g ht (end_position g hi) (end_confined g hi)
  have ha : Tendsto (fun n => (√(pos n (I n))+√(pos n (K n)))/(1-S n)) U (𝓝 (1+1)) := by
    apply (hv.add hu.root).congr'
    exact Eventually.of_forall fun _ => (add_div _ _ _).symm
  have hh := radical_diff (hi.valid.mono fun _ e => (pos_range e).1.le)
    (hu.valid.mono fun _ e => (pos_range e).1.le) ha (by norm_num) he
  have hc := (tendsto_const_nhds (x := 1) |>.sub g.time)
  have hl : Limited U (fun n =>
      √(N n)*((1-pos n (K n))-(1-pos n (I n)))/(1:ℝ)) := by
    apply (he.mul (limited hc)).congr
    filter_upwards [g.pair] with n hn
    rw [div_mul_cancel₀ _ (sub_pos.mpr hn.stop).ne',div_one,sub_sub_sub_cancel_left]
  have hf : Tendsto (fun n => (√(1-pos n (K n))+√(1-pos n (I n)))/(1:ℝ))
      U (𝓝 (1+1)) := by
    have hz := (((tendsto_const_nhds (x := 1)).sub hu.position).sqrt).add
      (((tendsto_const_nhds (x := 1)).sub (end_position g hi)).sqrt)
    simpa only [sub_zero,sqrt_one,div_one] using hz
  have hw := radical_diff (hu.valid.mono fun _ e => sub_nonneg.mpr (pos_range e).2.le)
    (hi.valid.mono fun _ e => sub_nonneg.mpr (pos_range e).2.le) hf (by norm_num) hl
  apply (((end_confined g hi).sub hh).sub ((limited g.small).mul hw)).congr
  filter_upwards with n
  unfold excursion dev
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
