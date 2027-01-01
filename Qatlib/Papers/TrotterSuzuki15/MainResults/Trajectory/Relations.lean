/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Structure coefficients and exact trajectory maxima for Eq. (6)
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


variable {J : Type} [Fintype J]

/-- A finite family satisfying Eq. (1) with real coefficients, including
every summand of the simulated Hamiltonian. All proofs work without
requiring linear independence of the family. -/
def Relations (hs : List (Matrix I I ℂ)) (H : J → Matrix I I ℂ)
    (γ : J → J → J → ℝ) : Prop :=
  (∀ X ∈ hs, ∃ i, X = H i) ∧
  ∀ i j, pfComm (H i) (H j) = ∑ a, γ i j a • H a

/-- Row-sum condition on Eq. (1) corresponding to the constant in Eq. (6). -/
def RowBound (γ : J → J → J → ℝ) (B : ℝ) : Prop :=
  ∀ i j, ∑ a, |γ i j a| ≤ B

/-- The full-family reading of the height y. This includes closing
directions even if they are absent from the input sum. -/
def Height (hs : List (Matrix I I ℂ)) (H : J → Matrix I I ℂ)
    (v : Space I) (t y : ℝ) : Prop :=
  ∀ s ∈ Icc 0 t, ∀ i, ‖onState (orbit hs.sum v s) (H i)‖ ≤ y

/-- Actual maximal row sum of the structure constants as in Eq. (6). -/
def rowMax (γ : J → J → J → ℝ) :=
  sSup (Set.range fun p : J × J => ∑ a, |γ p.1 p.2 a|)

/-- Every row is bounded by the computed maximum. -/
theorem rowMax_bound (γ : J → J → J → ℝ) : RowBound γ (rowMax γ) := by
  intro i j
  exact le_csSup (Set.finite_range _).bddAbove ⟨(i,j),rfl⟩

/-- A pair of basis indices attains the maximum when the basis is nonempty. -/
theorem rowMax_attained [Nonempty J] (γ : J → J → J → ℝ) :
    ∃ i j, ∑ a, |γ i j a| = rowMax γ := by
  let f := fun p : J × J => ∑ a, |γ p.1 p.2 a|
  obtain ⟨⟨i,j⟩,he⟩ := (Set.finite_range f).isCompact.sSup_mem (Set.range_nonempty f)
  exact ⟨i,j,he⟩

/-- A supplied upper bound controls the computed row maximum. -/
theorem RowBound.rowMax_le [Nonempty J] {γ : J → J → J → ℝ} {B : ℝ}
    (h : RowBound γ B) : rowMax γ ≤ B := by
  obtain ⟨i,j,he⟩ := rowMax_attained γ
  exact he ▸ h i j

/-- A structure coefficient row sum is nonnegative. -/
theorem rowMax_nn [Nonempty J] (γ : J → J → J → ℝ) : 0 ≤ rowMax γ := by
  obtain ⟨i,j,he⟩ := rowMax_attained γ
  rw [← he]
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Observed norms on the whole closing family and exact time interval. -/
def heights (hs : List (Matrix I I ℂ)) (H : J → Matrix I I ℂ)
    (v : Space I) (t : ℝ) : Set ℝ :=
  ⋃ i, (fun s => ‖onState (orbit hs.sum v s) (H i)‖) '' Icc 0 t

/-- Largest observed closing-family action along the exact trajectory. -/
def heightMax (hs : List (Matrix I I ℂ)) (H : J → Matrix I I ℂ)
    (v : Space I) (t : ℝ) : ℝ :=
  sSup (heights hs H v t)

/-- The finite family and compact time interval yield a compact set
of values for the maximum in the definition of y. -/
theorem heights_compact (hs : List (Matrix I I ℂ)) (H : J → Matrix I I ℂ)
    (v : Space I) (t : ℝ) : IsCompact (heights hs H v t) := by
  apply isCompact_iUnion
  intro i
  apply isCompact_Icc.image
  have hc : Continuous (fun s : ℝ => NormedSpace.exp (s • hs.sum)) :=
    continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) hs.sum s).continuousAt
  simp only [orbit,← onState_mul]
  exact ((onState v).continuous.comp (continuous_const.mul hc)).norm

/-- Every represented generator is bounded by the computed height. -/
theorem heightMax_bound (hs : List (Matrix I I ℂ)) (H : J → Matrix I I ℂ)
    (v : Space I) (t : ℝ) : Height hs H v t (heightMax hs H v t) := by
  intro s ht i
  exact le_csSup (heights_compact hs H v t).bddAbove (mem_iUnion.mpr ⟨i,s,ht,rfl⟩)

/-- The computed height is attained on a generator and time. -/
theorem heightMax_attained [Nonempty J] (hs : List (Matrix I I ℂ)) (H : J → Matrix I I ℂ)
    (v : Space I) {t : ℝ} (ht : 0 ≤ t) :
    ∃ i, ∃ s ∈ Icc 0 t,
      ‖onState (orbit hs.sum v s) (H i)‖ = heightMax hs H v t := by
  have hn : (heights hs H v t).Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty J›
    exact ⟨_,mem_iUnion.mpr ⟨i,0,⟨le_rfl,ht⟩,rfl⟩⟩
  exact mem_iUnion.mp ((heights_compact hs H v t).sSup_mem hn)

/-- The sampled height is nonnegative for nonnegative physical time. -/
theorem heightMax_nn [Nonempty J] (hs : List (Matrix I I ℂ)) (H : J → Matrix I I ℂ)
    (v : Space I) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ heightMax hs H v t := by
  obtain ⟨i,s,_,he⟩ := heightMax_attained hs H v ht
  rw [← he]
  exact norm_nonneg _

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
