/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RootDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting all compatible roots at any common energy

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory
open SimpleGraph hiding degree
open scoped Classical
namespace Forest
open Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k v w u z : V}
variable {G A : SimpleGraph V} {r n m R L : ℕ} {p : unitInterval}
variable {a b c d ε δ η σ : ℝ}
open Sparse (degree degree_pos small small_pos small_pow small_limit window)
variable {S D : Finset V} {x y z₀ f g : V → ℝ} {q t B M K C L₀ : ℝ}
variable {E : ℝ}


/-- An admissible approximate mode at one root, with the fixed
potential K and the fixed common energy E. -/
def Compatible (m : ℕ) (G : Sample m) (B E K c : ℝ) (i : Site m) :=
  ∃ x y : Site m → ℝ, Wave G i (reach m) B (widthAt m) E K x y ∧ c ≤ x i

/-- The same choice of the small characteristic root works at every
site at the same energy. A pair of compatible roots has close degrees. -/
theorem narrow (hc : 0 < c) :
    ∀ᶠ m in atTop, ∀ (G : Sample m) (B E K : ℝ), B^2 = degree m →
      |K| * widthAt m^2 ≤ 4 →
      ∀ i j, Compatible m G B E K c i → Compatible m G B E K c j →
        |valence G i-valence G j| ≤ window m := by
  obtain ⟨κ,hk,hu,he⟩ := exclude_band hc
  obtain ⟨t,_,_,hd⟩ := damping hk hu
  filter_upwards [he,hd,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop
      (2*degreeFactor t c))] with m he' hd' hm ht
  rintro G B E K hb hK i j ⟨x,y,h,hx⟩ ⟨f,g,h',hf⟩
  obtain ⟨q,hq⟩ := hd' E (he' h hx)
  have h₁ := h.degree_interval hq hK hc hx hb hm
  have h₂ := h'.degree_interval hq hK hc hf hb hm
  rw [abs_sub_comm] at h₂
  refine (abs_sub_le _ ((E-K)/q*degree m) _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [window,pow_succ _ 4]
  linarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ (m:ℝ)^4 by positivity)]

/-- A small proportion of all marks admit such a local mode,
simultaneously over the rescaled energy and potential. -/
theorem few_modes (hc : 0 < c) :
    ∀ᶠ m in atTop, ∀ (G : Sample m) (B E K : ℝ), B^2 = degree m →
      |K| * widthAt m^2 ≤ 4 → Ready m G a →
      tally (Compatible m G B E K c) < a*nodes m := by
  filter_upwards [narrow hc] with m hm
  intro G B E K hb hk hg
  have ht := hg.dispersed _ (hm G B E K hb hk)
  rwa [Fintype.card_fin] at ht

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
