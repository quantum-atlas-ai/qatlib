/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Local
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Sampling
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fitting each fixed scalar trial mesh to a growing physical chain
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}
variable {q : Bool} {B₀ E L μ T K R : ℝ}
variable {D : Grid}
variable {l o : ℕ}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

/-- Exact shift of a physical coordinate by an arbitrary number of sites. -/
theorem point_add (n i j : ℕ) : point n (i+j) = point n i+j*mesh n := by
  induction j with
  | zero => simp
  | succ j he =>
    rw [Nat.add_succ,increment,he,Nat.cast_succ]
    ring

/-- Every physical chain is strictly increasing in the scaled coordinate. -/
theorem point_strict (n : ℕ) : StrictMono (point n) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [increment]
  exact lt_add_of_pos_right _ (mesh_pos _)

/-- Both ends of the growing physical grid eventually lie outside every fixed interval. -/
theorem grid_ends (hU : (U : Filter ℕ) ≤ atTop) (a b : ℝ) :
    ∀ᶠ n in U, point n 0 < a ∧ b < point n n := by
  have hh := (core_zero hU).pow 3
  rw [zero_pow (by decide)] at hh
  have hl := (hh.div_const 2).const_sub 1
  have hu := hh.div_const 2
  rw [zero_div,sub_zero] at hl
  rw [zero_div] at hu
  have ht := ((core_zero hU).const_mul a).add hl
  have hs := ((core_zero hU).const_mul b).add hu
  rw [mul_zero,zero_add] at ht hs
  filter_upwards [ht.eventually (lt_mem_nhds center_in.2),
    hs.eventually (gt_mem_nhds center_in.1)] with n hn hm
  have he : core n^3 = 1/N n := (eq_div_iff (size_pos _).ne').mpr
    (by linarith only [core_cube n])
  have h₁ : pos n 0 = 1-core n^3/2 := by
    rw [pos,he,N,Nat.cast_zero]
    field_simp
    ring
  have h₂ : pos n n = core n^3/2 := by
    rw [pos,he,sub_self];ring
  rw [point,point,h₁,h₂,div_lt_iff₀ (core_pos _),lt_div_iff₀ (core_pos _)]
  change center < a*core n+(1-core n^3/2) at hn
  change b*core n+core n^3/2 < center at hm
  constructor <;> linarith only [hn,hm]

/-- Floor approximation on a positive mesh. -/
theorem approximate (hh : 0 < h) (hx : 0 ≤ x) :
    ∃ i : ℕ, i*h ≤ x ∧ x < i*h+h := by
  have ht := Nat.floor_le (div_nonneg hx hh.le)
  have hu := Nat.lt_floor_add_one (x/h)
  exact ⟨_,(le_div_iff₀ hh).mp ht,by simpa [add_mul] using (div_lt_iff₀ hh).mp hu⟩

/-- A translated integer refinement aligned to within one physical step at
the left endpoint and in the width of each coarse interval. -/
structure Fit (D : Grid) (n l p : ℕ) : Prop where
  /-- Positive subdivision count. -/
  count : 0 < p
  /-- Every active index is a physical layer. -/
  valid : l+p*D.last ≤ n
  /-- One-sided approximation at the left endpoint. -/
  left : point n l ≤ D.start ∧ D.start < point n l+mesh n
  /-- One-sided approximation of each coarse spacing. -/
  width : p*mesh n ≤ D.step ∧ D.step < p*mesh n+mesh n

/-- Every fixed scalar mesh has such integer refinements for all sufficiently
large systems, with no divisibility constraint. -/
theorem fits (hU : (U : Filter ℕ) ≤ atTop) (D : Grid) :
    ∀ᶠ n in U, ∃ l p, Fit D n l p := by
  have hm : Tendsto mesh U (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using! (core_zero hU).pow 2
  filter_upwards [grid_ends hU D.start (D.start+D.last*D.step),
    hm.eventually (gt_mem_nhds D.positive)] with n hn hh
  obtain ⟨l,hl,hu⟩ := approximate (mesh_pos n) (sub_nonneg.mpr hn.1.le)
  obtain ⟨p,hp,hv⟩ := approximate (mesh_pos n) D.positive.le
  have ht : point n l = point n 0+l*mesh n := by simpa using point_add n 0 l
  refine ⟨l,p,?_,?_,⟨by linarith only [ht,hl],by linarith only [ht,hu]⟩,⟨hp,hv⟩⟩
  · by_contra! h
    have he : p = 0 := by omega
    rw [he,Nat.cast_zero,zero_mul,zero_add] at hv
    exact lt_asymm hv hh
  apply (point_strict n).le_iff_le.mp
  rw [point_add,Nat.cast_mul]
  linarith only [ht,hl,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) D.last),hn.2]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
