/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicTimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical ordered gap for any small-gap sequence in the window

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

open Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField (clip clip_dot extend_clip)
variable {J : Set ℝ} {L M R ζ E₀ E₁ : ℝ} {w χ : ℕ → ℝ}
variable {r : ℝ}
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {I J₁ : ℕ → ℕ}
  {X Y : ℕ → ℕ → ℝ} {S T Z A B K₁ K₂ : ℕ → ℝ} {α β γ : ℝ}
open Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
  (margin band nearest nearest_nonneg margin_bounds potential_change)
variable {P : ℕ → Finset ℕ} {F G : ℝ → ℝ}
variable {μ ν p l₀ r₀ : ℝ}
variable {σ D H G₀ W : ℝ} {I₁ I₂ : ℕ → ℕ}
variable {e τ ρ ξ η : ℝ}

/-- Retain the exact physical energy difference in addition to the
information used by the local analysis. -/
structure Physical (U : Ultrafilter ℕ) (q : ℕ) (t κ : ℝ) (S A B : ℕ → ℝ)
    (X Y : ℕ → ℕ → ℝ) : Prop extends Doublet U q t κ S A B X Y where
  equation : ∀ᶠ n in U, B n = A n+smallGap q n (whenAt n t (S n))
  positive : ∀ᶠ n in U, 0 < symGapAt q n (whenAt n t (S n))

/-- In scaled units, a bounded physical gap already suffices here. -/
theorem Candidate.gap (h : Candidate q n t M κ f) (hn : 8 ≤ n) :
    0 < symGapAt q n (whenAt n t κ) ∧ smallGap q n (whenAt n t κ) ∈ Set.Icc 0 (step n^2) := by
  have he := symmetric_positive_at h.mode.2.1 (by omega : 3 ≤ n) h.mode.time.2.le
  have hs : 0 < scale n := by unfold scale; positivity
  refine ⟨he,(mul_pos hs he).le,(mul_le_of_le_one_right hs.le h.small).trans ?_⟩
  unfold scale step
  field_simp
  exact_mod_cast hn

/-- Choose orthogonal real eigenvectors without any continuity assumption
on their signs or on the finite minimizing times. -/
theorem physical (hU : (U : Filter ℕ) ≤ atTop)
    (hp : ∀ᶠ n in U, Candidate q n t M (S n) (X n)) :
    ∃ κ A B Y, Physical U q t κ S A B X Y := by
  obtain ⟨κ,_,hk⟩ := compact_limit (S := S) (hp.mono fun _ h => abs_le.mp h.shift)
  let T := fun n => whenAt n t (S n)
  let A := fun n => Prefactor.level q n (T n) (X n)
  let B := fun n => A n+smallGap q n (T n)
  obtain ⟨Y,hy⟩ := ActionRate.select (hp.mono fun _ h => next_state h.mode)
  have hg := (hp.and ((eventually_ge_atTop 8).filter_mono hU)).mono
    fun _ h => h.1.gap h.2
  have hf : Branch U q t κ S A X :=
    ⟨hU,hk,hp.mono fun n hn =>
      ⟨base_state hn.mode,X n,hn.mode,le_add_of_nonneg_right (sq_nonneg _)⟩⟩
  have hv : Branch U q t κ S B Y := by
    refine ⟨hU,hk,?_⟩
    filter_upwards [hp,hg,hy] with n hn hu he
    exact ⟨he.1,X n,hn.mode,add_le_add_right hu.2.2 (A n)⟩
  refine ⟨κ,A,B,Y,⟨hf,hv,hy.mono fun _ he => he.2,?_⟩,Eventually.of_forall fun _ => rfl,
    hg.mono fun _ he => he.1⟩
  filter_upwards [hg] with n hn
  rw [abs_sub_comm,show B n = A n+smallGap q n (whenAt n t (S n)) from rfl,
    add_sub_cancel_left,abs_of_nonneg hn.2.1]
  exact hn.2.2

/-- Factor the limiting current into the reduced gap and an off-diagonal
probability projection. -/
theorem Physical.factored (h : Physical U q t κ S A B X Y) (hw : Wells q t θ φ)
    (hq : 3 ≤ q) (hm : Median q t (weight θ) (weight φ) c (instantonAction q t θ φ/2)) :
    Tendsto (fun n => 8*reduced n (instantonAction q t θ φ) (symGapAt q n (whenAt n t (S n)))*
      |overlap (grid c n) (X n) (Y n)|) U (𝓝 (kernel q t (weight θ) (weight φ) c)) := by
  obtain ⟨hl,hr,_⟩ := locations hw
  obtain ⟨τ,_,hi⟩ := rounding h.first.large (hl.1.trans hm.inner.1)
  apply (h.measured_limit hw hq hm hi).congr'
  filter_upwards [h.equation,h.positive,h.first.low,h.second.low,
    interior_right h.first.large (hm.inner.2.trans hr.2) hi.point,
    (eventually_ge_atTop 1).filter_mono h.first.large] with n he hp hx hy hk hn
  rw [he] at hy
  exact measured_abs hn hx.toState hy.toState hk.le hp _

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
