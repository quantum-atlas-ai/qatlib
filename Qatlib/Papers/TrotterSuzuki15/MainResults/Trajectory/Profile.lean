/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact maxima in the state-dependent series of Eq. (4)
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


/-- The measured bounds indexed by bracket count. Thus b j is the
paper's β with subscript j+1, and the time interval is the full
physical trajectory, including all the shifted segment starts. -/
def Profile (hs : List (Matrix I I ℂ)) (v : Space I) (t : ℝ) (b : ℕ → ℝ) : Prop :=
  ∀ s ∈ Icc 0 t, ∀ B ∈ hs, ∀ w : List (Matrix I I ℂ), (∀ Y ∈ w, Y ∈ hs) →
    ‖onState (orbit hs.sum v s) (pfNestedCommList (B::w))‖ ≤ b w.length

/-- Finite set of all allowed ordered generator lists with repetitions. -/
def choices {α : Type} (hs : List α) (n : ℕ) : Set (List α) :=
  {w | w.length = n ∧ ∀ Y ∈ w, Y ∈ hs}

/-- At a fixed bracket order only finitely many input words occur. -/
theorem choices_finite {α : Type} (hs : List α) (n : ℕ) : (choices hs n).Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton ([] : List α)).subset
    exact fun w hw => List.length_eq_zero_iff.mp hw.1
  | succ n ih =>
    apply (((hs.finite_toSet).prod ih).image (fun p => p.1::p.2)).subset
    rintro (_|⟨X,xs⟩) ⟨hl,hm⟩
    · simp at hl
    refine ⟨(X,xs),⟨hm X List.mem_cons_self, Nat.succ.inj hl,?_⟩,rfl⟩
    exact fun Y hy => hm Y (List.mem_cons_of_mem _ hy)

/-- The set of all commutator norms sampled in Eq. (4). -/
def samples (hs : List (Matrix I I ℂ)) (v : Space I) (t : ℝ) (j : ℕ) : Set ℝ :=
  ⋃ w ∈ choices hs (j+1),
    (fun s => ‖onState (orbit hs.sum v s) (pfNestedCommList w)‖) '' Icc 0 t

/-- The sampled norms form a compact set at every order. -/
theorem samples_compact (hs : List (Matrix I I ℂ)) (v : Space I) (t : ℝ) (j : ℕ) :
    IsCompact (samples hs v t j) := by
  apply (choices_finite hs (j+1)).isCompact_biUnion
  intro w _
  apply isCompact_Icc.image
  have hc : Continuous (fun s : ℝ => NormedSpace.exp (s • hs.sum)) :=
    continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) hs.sum s).continuousAt
  simp only [orbit,← onState_mul]
  exact ((onState v).continuous.comp (continuous_const.mul hc)).norm

/-- Source β indexed by the number of brackets, with zero for an
empty sample set. The supremum is attained on nonempty input. -/
def beta (hs : List (Matrix I I ℂ)) (v : Space I) (t : ℝ) (j : ℕ) : ℝ :=
  sSup (samples hs v t j)

/-- A nonempty list and nonnegative time ensure that the stated
trajectory maximum occurs at a generator tuple and a physical time. -/
theorem beta_attained (hs : List (Matrix I I ℂ)) (v : Space I) {t : ℝ} (j : ℕ)
    (h : 0 < hs.length) (ht : 0 ≤ t) : beta hs v t j ∈ samples hs v t j := by
  refine (samples_compact hs v t j).sSup_mem ?_
  let X := hs[0]
  have hx : X ∈ hs := List.getElem_mem _
  have hw : List.replicate (j+1) X ∈ choices hs (j+1) := by
    refine ⟨List.length_replicate,fun Y hy => ?_⟩
    exact (List.mem_replicate.mp hy).2.symm ▸ hx
  exact ⟨_,mem_iUnion₂.mpr ⟨_,hw,_,⟨le_rfl,ht⟩,rfl⟩⟩

/-- The exact trajectory maximum bounds every individual measurement. -/
theorem beta_profile (hs : List (Matrix I I ℂ)) (v : Space I) (t : ℝ) :
    Profile hs v t (beta hs v t) := by
  intro s hs' B hb w hw
  apply le_csSup (samples_compact hs v t w.length).bddAbove
  refine mem_iUnion₂.mpr ⟨B::w,⟨rfl,?_⟩,s,hs',rfl⟩
  intro Y hy
  rcases List.mem_cons.mp hy with rfl|hy
  · exact hb
  exact hw _ hy

/-- Every term of the exact profile is nonnegative. -/
theorem beta_nn (hs : List (Matrix I I ℂ)) (v : Space I) (t : ℝ) (j : ℕ) :
    0 ≤ beta hs v t j := by
  rcases (samples hs v t j).eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [beta,he]
  refine le_trans ?_ (le_csSup (samples_compact hs v t j).bddAbove hx)
  obtain ⟨w,_,s,_,rfl⟩ := mem_iUnion₂.mp hx
  exact norm_nonneg _

/-- Any nonnegative profile dominates the exact sampled maximum. -/
theorem Profile.beta_le {hs : List (Matrix I I ℂ)} {v : Space I} {t : ℝ} {b : ℕ → ℝ}
    (h : Profile hs v t b) (j : ℕ) (hb : 0 ≤ b j) : beta hs v t j ≤ b j := by
  rcases (samples hs v t j).eq_empty_or_nonempty with he|hne
  · simpa [beta,he] using hb
  refine csSup_le hne fun x hx => ?_
  obtain ⟨w,⟨hl,hw⟩,s,hs',rfl⟩ := mem_iUnion₂.mp hx
  cases w with
  | nil => simp at hl
  | cons B w =>
    rw [← Nat.succ.inj hl]
    exact h s hs' B (hw _ List.mem_cons_self) w fun Y hy =>
      hw Y (List.mem_cons_of_mem _ hy)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
