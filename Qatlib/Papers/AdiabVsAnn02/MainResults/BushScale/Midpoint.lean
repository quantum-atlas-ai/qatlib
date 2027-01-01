/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.SharpTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Control in an interior well with possibly vanishing stiffness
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

/-- Three localized layers impose a bounded trial width cost on the whole interval. -/
theorem span_length (h : Scale U D)
    (hp : Limited U (coord D A P)) (hj : Limited U (coord D A J)) :
    Limited U (fun n => length (P n) (J n)/steps D n) := by
  have he : Limited U (fun n => (1:ℝ)/steps D n) := limited ((fixed U 1).div_top h.many)
  apply ((hp.sub hj).add he).congr
  filter_upwards [h.positive] with n hd
  rw [length,add_div,steps_coord hd A]

/-- The kinetic scale of the interval fits inside one multiple of the full size. -/
theorem span_square (h : Scale U D)
    (hl : Limited U (fun n => length (P n) (J n)/steps D n)) :
    Limited U (fun n => D n*length (P n) (J n)^2/N n) := by
  apply ((hl.pow 2).div tendsto_const_nhds (by norm_num : (0:ℝ) < 5)).congr
  filter_upwards [h.positive] with n hd
  have hn := size_pos n
  have hw := width_pos n hd
  rw [steps]
  field_simp
  linarith only [congrArg (fun v => length (P n) (J n)^2*v) (width_identity n hd)]

/-- Positive limiting position precludes an index outside the physical grid. -/
theorem valid_of_limit (ha : Tendsto (fun n => pos n (I n)) U (𝓝 a)) (hh : 0 < a) :
    ∀ᶠ n in U, I n ≤ n := by
  filter_upwards [ha.eventually (lt_mem_nhds hh)] with n hn
  have he : (0:ℝ) < n-I n+1/2 := (div_pos_iff_of_pos_right (size_pos n)).mp hn
  by_contra! hu
  have ht : (n:ℝ)+1 ≤ I n := by exact_mod_cast hu
  linarith only [ht,he]

/-- The doubled interval is inside the physical grid and has bounded cost. -/
theorem Basin.corridor (h : Basin U S D A X s a) (e : Packet U S D X Y P I J C)
    (hi : Limited U (coord D A I))
    (hl : Limited U (fun n => length (P n) (J n)/steps D n)) :
    Corridor U S D N X I J ((1-s)*span a/2) := by
  have hp := half_pos (mul_pos (sub_pos.mpr h.before) (span_pos h.interior))
  have he : ∀ᶠ n in U, 0 < steps D n :=
    h.scale.positive.mono fun n hd => mul_pos (size_pos n) (width_pos n hd)
  have ht (K : ℕ → ℕ) (hk : ∀ᶠ n in U, K n ∈ Set.Icc (I n) (Beyond I J n)) :
      Limited U (coord D A K) := nearby h.scale hi (e.step_distance he hl hk)
  have hj : ∀ᶠ n in U, Beyond I J n ∈ Set.Icc (I n) (Beyond I J n) :=
    (beyond_start (e.data.mono fun _ v => v.right)).mono fun _ v => ⟨v.2,le_rfl⟩
  have hv := valid_of_limit (h.scale.position h.center (ht _ hj)) h.interior.1
  have hr := (limited (h.scale.position h.center hi)).div
    (tendsto_const_nhds.sub h.time) (sub_pos.mpr h.before)
  refine ⟨hv,Eventually.of_forall size_pos,hp,root_loss h.setup hr,
    e.square (Eventually.of_forall size_pos) (span_square h.scale hl),?_,?_⟩
  · refine ⟨1,?_⟩
    filter_upwards [hv,hj] with n hn hh
    have h₁ : (I n:ℝ) ≤ Beyond I J n := by exact_mod_cast hh.1
    have h₂ : (Beyond I J n:ℝ) ≤ n := by exact_mod_cast hn
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr h₁) (size_pos n).le),div_le_one (size_pos n),N]
    linarith only [h₂,Nat.cast_nonneg (α := ℝ) (I n)]
  intro K B hk
  have hu := (hv.and hk).mono fun _ v => v.2.2.trans v.1
  have hw := h.scale.position h.center (ht K hk)
  exact ⟨h.setup.interior_left hu h.time hw h.interior B,
    h.setup.interior_diff hu h.time hw h.interior B,h.excess hu (ht K hk) B⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
