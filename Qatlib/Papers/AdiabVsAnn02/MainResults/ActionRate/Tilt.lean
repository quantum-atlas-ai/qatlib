/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Mesh
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Tilted primitives and their moving grid increments
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

variable {δ : ℝ}

/-- Add a small slope to the integrated phase. The two signs serve opposite comparisons. -/
def shape (q : ℕ) (s δ u : ℝ) := primitive q s u+δ*u

/-- Exponent on the lattice, before choosing the sign or boundary normalization. -/
def profile (q : ℕ) (s δ : ℝ) (n i : ℕ) := (n:ℝ)*shape q s δ (position n i)

/-- Derivative of the tilted primitive. -/
theorem shape_deriv (q : ℕ) (δ : ℝ) (hs : s < 1) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (shape q s δ) (momentum q s u+δ) u := by
  simpa only [mul_one] using! (primitive_deriv q hs hu).add ((hasDerivAt_id' u).const_mul δ)

/-- Continuity in the weight variable on the open interval. -/
theorem shape_cont (q : ℕ) (δ : ℝ) (hs : s < 1) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    ContinuousAt (shape q s δ) u := (shape_deriv q δ hs hu).continuousAt

/-- Moving grid values of the tilted primitive converge. -/
theorem shape_limit (q : ℕ) (δ : ℝ) (hs : s < 1) (hp : u ∈ Set.Ioo (0:ℝ) 1)
    (hu : Tendsto (fun n => position n (I n)) l (𝓝 u)) :
    Tendsto (fun n => shape q s δ (position n (I n))) l (𝓝 (shape q s δ u)) :=
  (shape_cont q δ hs hp).tendsto.comp hu

private theorem exact_step (q : ℕ) (δ : ℝ) (hs : s < 1) (hn : 0 < n)
    (hi : position n i ∈ Set.Ioo (0:ℝ) 1)
    (hj : position n (i+1) ∈ Set.Ioo (0:ℝ) 1) :
    ∃ c ∈ Set.Icc (position n i) (position n (i+1)),
      profile q s δ n (i+1)-profile q s δ n i = momentum q s c+δ := by
  have hd := position_strict hn (Nat.lt_succ_self i)
  have hI : Set.Icc (position n i) (position n (i+1)) ⊆ Set.Ioo (0:ℝ) 1 :=
    fun _ h => ⟨hi.1.trans_le h.1,h.2.trans_lt hj.2⟩
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (shape q s δ) (fun r => momentum q s r+δ) hd
    (fun _ h => (shape_cont q δ hs (hI h)).continuousWithinAt)
    (fun _ h => shape_deriv q δ hs (hI (Set.Ioo_subset_Icc_self h)))
  refine ⟨c,Set.Ioo_subset_Icc_self hc,?_⟩
  rw [he,show position n (i+1)-position n i = 1/(n:ℝ) by rw [position_step,add_sub_cancel_left]]
  simp only [profile,div_div_eq_mul_div,div_one]
  ring

/-- Lattice increments converge to the local forbidden-region slope even
along moving sites and through a zero of momentum. -/
theorem increment (q : ℕ) (δ : ℝ) (hs : s < 1) (hl : l ≤ atTop)
    (hp : u ∈ Set.Ioo (0:ℝ) 1) (hu : Tendsto (fun n => position n (I n)) l (𝓝 u)) :
    Tendsto (fun n => profile q s δ n (I n+1)-profile q s δ n (I n)) l (𝓝 (momentum q s u+δ)) := by
  have hv := right_limit hl hu
  have hh := isOpen_Ioo.mem_nhds hp
  obtain ⟨c,hc⟩ := ActionRate.select (P := fun n c =>
    c ∈ Set.Icc (position n (I n)) (position n (I n+1)) ∧
    profile q s δ n (I n+1)-profile q s δ n (I n) = momentum q s c+δ) (l := l) (by
      filter_upwards [(eventually_ge_atTop 1).filter_mono hl,hu.eventually hh,hv.eventually hh]
        with n hn h₁ h₂
      exact exact_step q δ hs hn h₁ h₂)
  have ht : Tendsto c l (𝓝 u) := tendsto_of_tendsto_of_tendsto_of_le_of_le' hu hv
    (hc.mono fun _ h => h.1.1) (hc.mono fun _ h => h.1.2)
  exact ((((momentum_cont q hs).continuousAt hh).tendsto.comp ht).add_const δ).congr'
    (hc.mono fun _ h => h.2.symm)

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
