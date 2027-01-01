/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Flow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The same physical Suzuki block on an invariant domain and on finite charts
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- A single physical Suzuki block with real pulse scales. The
common time parameter is left free until execution. -/
def block (hs : List (Flow D)) : ℕ → List (Flow D)
  | 0 => hs.map (Flow.scale (1/2)) ++ hs.reverse.map (Flow.scale (1/2))
  | k+1 =>
    let w := block hs k
    let a := w.map (Flow.scale (recursiveSuzukiScale k))
    let b := w.map (Flow.scale (1-4*recursiveSuzukiScale k))
    a ++ a ++ b ++ a ++ a

/-- The physical block has the length used in Eqs. (4) and (14). -/
theorem block_length (hs : List (Flow D)) (k : ℕ) :
    (block hs k).length = 2*hs.length*5^k := by
  induction k with
  | zero => simp [block]; omega
  | succ k ih =>
    simp only [block,List.length_append,List.length_map,ih,pow_succ]
    ring

/-- A fractional pulse of a summand may have either sign. -/
def Fraction (hs : List (Flow D)) (g : Flow D) :=
  ∃ f ∈ hs, ∃ a : ℝ, |a| < 1 ∧ g = f.scale a

/-- Further scaling by at most one in magnitude preserves the
fractional pulse condition. -/
theorem Fraction.rescale {hs : List (Flow D)} {g : Flow D} (h : Fraction hs g)
    {a : ℝ} (ha : |a| ≤ 1) : Fraction hs (g.scale a) := by
  obtain ⟨f,hf,b,hb,rfl⟩ := h
  exact ⟨f,hf,a*b,by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans_lt hb,Flow.scale_scale a b f⟩

/-- Every gate in the recursively constructed block is a fractional
real-time pulse of an actual input term. -/
theorem block_fraction (hs : List (Flow D)) (k : ℕ) :
    ∀ g ∈ block hs k, Fraction hs g := by
  induction k with
  | zero =>
    intro g hg
    rw [block,List.mem_append] at hg
    rcases hg with hg|hg <;> obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    · exact ⟨f,hf,1/2,by norm_num,rfl⟩
    exact ⟨f,List.mem_reverse.mp hf,1/2,by norm_num,rfl⟩
  | succ k ih =>
    obtain ⟨hl,hr⟩ := recursiveSuzukiScale_bounds k
    have ha : |recursiveSuzukiScale k| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
    have hb : |1-4*recursiveSuzukiScale k| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
    have scaled {a : ℝ} (h : |a| ≤ 1) {g : Flow D}
        (hg : g ∈ (block hs k).map (Flow.scale a)) : Fraction hs g := by
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
      exact (ih f hf).rescale h
    intro g hg
    simp only [block,List.mem_append] at hg
    rcases hg with (((h|h)|h)|h)|h
    · exact scaled ha h
    · exact scaled ha h
    · exact scaled hb h
    · exact scaled ha h
    exact scaled ha h

/-- Finite-coordinate compression preserves all pulse weights. -/
theorem Chart.matrix_smul (C : Chart D) (a : ℝ) (A : Operator D) :
    C.matrix (a • A) = a • C.matrix A := by
  apply Matrix.toLin'.injective
  have h := map_smul (Matrix.toLin'.toLinearMap.restrictScalars ℝ) a (C.matrix A)
  change Matrix.toLin' (a • C.matrix A) = a • Matrix.toLin' (C.matrix A) at h
  rw [h]
  apply LinearMap.ext
  intro v
  simp only [Matrix.toLin'_apply,Chart.matrix,LinearMap.toMatrix'_mulVec,
    LinearMap.comp_apply,LinearMap.smul_apply]
  exact map_smul (C.encode.restrictScalars ℝ) a _

/-- A matrix compression of the domain block gives exactly the
library generator list at every depth. -/
theorem block_matrix (hs : List (Flow D)) (k : ℕ) (C : Chart D) :
    ((block hs k).map Flow.gen).map C.matrix =
      recursiveSuzukiGenerators ((hs.map Flow.gen).map C.matrix) k := by
  have he (w : List (Flow D)) (u : ℝ) :
      ((w.map (Flow.scale u)).map Flow.gen).map C.matrix =
        ((w.map Flow.gen).map C.matrix).map (fun A => u • A) := by
    simp only [List.map_map,Function.comp_def,Flow.scale,C.matrix_smul]
  induction k with
  | zero => simp only [block,List.map_append,he,List.map_reverse,recursiveSuzukiGenerators]
  | succ k ih => simp only [block,List.map_append,he,ih,recursiveSuzukiGenerators]

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
