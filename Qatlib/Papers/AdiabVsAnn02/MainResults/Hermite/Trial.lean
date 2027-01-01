/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Support
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rayleigh tests on a fixed finite set of modes
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}
variable {A B : Sheet}
variable {H : (ℕ → ℝ) → ℝ}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)
variable {F G : ℕ → ℕ → ℝ}

/-- A certified compact family with unit mass and a uniform limiting
energy upper bound over the required one or two directions. -/
def Sheet.Trial (A : Sheet) (m : ℕ) (q : Bool) (f g : ℕ → ℝ) (E : ℝ) :=
  Short m f ∧ Short m g ∧ ∀ x y, Mode q x y →
    normSq m (x • f+y • g) = 1 ∧ A.hi m (x • f+y • g) ≤ E

private theorem in_segment (h : x^2+y^2 = 1) : x ∈ Set.Icc (-1:ℝ) 1 := by
  apply abs_le.mp
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs]
  linarith only [h,sq_nonneg y]

/-- A varying unit trial direction admits a limiting direction with
the same modal restriction. -/
theorem mode_limit (h : ∀ᶠ n in U, Mode q (X n) (Y n)) :
    ∃ x y, Mode q x y ∧ Tendsto X U (𝓝 x) ∧ Tendsto Y U (𝓝 y) := by
  obtain ⟨x,_,hx⟩ := compact_limit (h.mono fun _ hh => in_segment hh.1)
  obtain ⟨y,_,hy⟩ := compact_limit (h.mono fun _ hh =>
    in_segment (show _+_ = (1:ℝ) from (add_comm _ _).trans hh.1))
  refine ⟨x,y,⟨?_,?_⟩,hx,hy⟩
  · exact tendsto_nhds_unique ((hx.pow 2).add (hy.pow 2))
      (tendsto_const_nhds.congr' (h.mono fun _ hh => hh.1.symm))
  intro hq
  exact tendsto_nhds_unique hy (tendsto_const_nhds.congr'
    (h.mono fun _ hh => (hh.2 hq).symm))

/-- Uniformity over all coefficient pairs follows from finite support and
compactness of the mode set. -/
theorem Sheet.Trial.eventual (ht : A.Trial m q f g E)
    (hU : (U : Filter ℕ) ≤ atTop) (he : E < L) :
    ∀ᶠ n in U, ∀ x y, Mode q x y → mass₁ n (x • f+y • g) = 1 ∧
      A.form n (x • f+y • g) ≤ L := by
  apply all_choices
  intro X
  apply all_choices
  intro Y
  by_cases hv : ∀ᶠ n in U, Mode q (X n) (Y n)
  · obtain ⟨x,y,hm,hx,hy⟩ := mode_limit hv
    have hf (n : ℕ) := ht.1.combo ht.2.1 (X n) (Y n)
    have hh : Rows U (fun n => X n • f+Y n • g) (x • f+y • g) :=
      fun i => (hx.mul_const (f i)).add (hy.mul_const (g i))
    have hl := (hh.exact hU hf A).eventually (gt_mem_nhds ((ht.2.2 _ _ hm).2.trans_lt he))
    filter_upwards [hl,(eventually_ge_atTop m).filter_mono hU] with n hn hp hq
    exact ⟨((hf n).mass (by omega)).trans (ht.2.2 _ _ hq).1,hn.le⟩
  exact (Ultrafilter.eventually_not.mpr hv).mono fun _ h p => (h p).elim

/-- A finite upper trial gives a rigorous upper bound on the
exact unshifted scalar level. -/
theorem Sheet.Trial.upper (ht : A.Trial m q f g E)
    (hs : 0 < A.width) (ha : A.Above a) : energy q a ≤ E := by
  by_contra! hh
  obtain ⟨L,he,hl⟩ := exists_between hh
  have hU := Ultrafilter.of_le (atTop : Filter ℕ)
  exact not_le_of_gt hl (ceiling_bound hU hs ((ht.eventual hU he).mono
    fun _ h => ha.ceiling hs f g h))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
