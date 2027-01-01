/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.ColumnBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Convergence to one positive law for all initial states

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {K L : Matrix V V ℝ}
variable {a b d : ℝ} {x y z : V} {n m t : ℕ} {π : V → ℝ}


namespace Chain

/-- Any fixed excess over the candidate limit must disappear once all entries
are sufficiently close from below. -/
theorem Stochastic.below (h : Stochastic K) (hp : ∀ i j, 0 < (K^t) i j)
    (hb : law K y < b) (x : V) : ∀ᶠ n : ℕ in atTop, (K^n) x y < b := by
  obtain ⟨d,hd,ht⟩ := column (hp · x)
  let a := law K y - d*(b-law K y)
  have ha : a < law K y := sub_lt_self _ (mul_pos hd (sub_pos.mpr hb))
  filter_upwards [h.above ha] with n hn
  have he := h.improve (fun i => (hn i).le) ht
  by_contra! hn'
  have hi : b-law K y < (K^n) x y-a := by linarith
  have he' := mul_lt_mul_of_pos_left hi hd
  unfold a at he he'
  linarith

/-- A single strictly positive power implies the row limits and their full support. -/
theorem Stochastic.mixing (h : Stochastic K) (hp : ∀ i j, 0 < (K^t) i j) :
    Common K (law K) ∧ ∀ y, 0 < law K y := by
  constructor
  · intro x y
    exact tendsto_order.mpr ⟨fun _ hl => (h.above hl).mono fun _ h' => h' x,
      fun _ hu => h.below hp hu x⟩
  · intro y
    obtain ⟨d,hd,ht⟩ := column (hp · y)
    exact hd.trans_le (h.floor_le ht)

variable [Nonempty V]

/-- A common limiting law of stochastic rows has total mass one. -/
theorem Common.total (hc : Common K π) (h : Stochastic K) : ∑ j, π j = 1 := by
  obtain ⟨x⟩ := ‹Nonempty V›
  have ht : Tendsto (fun n : ℕ => ∑ j, (K^n) x j) atTop (nhds (∑ j, π j)) :=
    tendsto_finsetSum _ fun j _ => hc x j
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    ((h.power n).rows x).symm))

/-- The common row limit is unique. -/
theorem Common.unique {ρ : V → ℝ} (h : Common K π) (h' : Common K ρ) : π = ρ := by
  obtain ⟨x⟩ := ‹Nonempty V›
  exact funext fun j => tendsto_nhds_unique (h x j) (h' x j)

/-- The precise equivalence after supplying the missing support requirement in (15). -/
theorem proposition_one (h : Stochastic K) :
    (∃ π : V → ℝ, (∀ i, 0 < π i) ∧ ∑ i, π i = 1 ∧ Common K π) ↔
      Irreducible K ∧ Aperiodic K := by
  constructor
  · rintro ⟨π,hp,_,hc⟩
    exact hc.necessary hp
  · rintro ⟨hi,ha⟩
    obtain ⟨_,ht⟩ := h.primitive hi (fun i => ha i i)
    obtain ⟨hc,hp⟩ := h.mixing ht
    exact ⟨law K,hp,hc.total h,hc⟩

/-- The uncorrected necessity implication is refuted by the original two-state kernel. -/
theorem absorbing :
    Stochastic absorbingKernel ∧ Common absorbingKernel (fun j => if j = 0 then 1 else 0) ∧
    ¬Irreducible absorbingKernel := by
  refine ⟨⟨fun i => (absorbing_kernel_stochastic i).1,
    fun i => (absorbing_kernel_stochastic i).2⟩,common_limit_without_irreducibility.1,?_⟩
  exact fun hi => common_limit_without_irreducibility.2 hi

end Chain

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
