/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Products
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A physical Suzuki list without domain-preserving substeps

We study the fixed-state version of the product estimate (5) in [TrotterSuzuki15].
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory DomainFlow
open UniformSpace Filter Set
open scoped Topology InnerProductSpace

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {U : ℝ → Gate (Completion D)}
variable {A B X Y : Operator D} {v w : D} {z : ℝ → D} {t x y a b C M h : ℝ}
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- A physical pulse is defined on the completion. Only its derivative
at the origin is required on the chosen algebraic domain. -/
structure Pulse (D : Type) [NormedAddCommGroup D] [NormedSpace ℂ D] where
  /-- Algebraic generator. -/
  gen : Operator D
  /-- Physical unitary group, including its realization away from the domain. -/
  act : ℝ → Gate (Completion D)
  /-- Agreement at infinitesimal time. -/
  law : Generated gen act

/-- Time scaling uses the supplied group itself, including for negative times. -/
def Pulse.scale (a : ℝ) (p : Pulse D) : Pulse D where
  gen := a • p.gen
  act s := p.act (a*s)
  law := by
    refine ⟨?_,?_,?_⟩
    · intro v
      rw [mul_zero,p.law.zero]
    · intro s t v
      rw [mul_add,p.law.add]
    · intro v
      have hd := (p.law.origin v).scomp_of_eq (0:ℝ)
        ((hasDerivAt_id' (0:ℝ)).const_mul a) (mul_zero a).symm
      simpa only [Function.comp_def,mul_one,LinearMap.smul_apply,Completion.coe_smul] using! hd

/-- One order-2(k+1) pass of the recursive product. -/
def pass (ps : List (Pulse D)) : ℕ → List (Pulse D)
  | 0 => ps.map (Pulse.scale (1/2)) ++ ps.reverse.map (Pulse.scale (1/2))
  | k+1 =>
    let w := pass ps k
    let a := w.map (Pulse.scale (recursiveSuzukiScale k))
    let b := w.map (Pulse.scale (1-4*recursiveSuzukiScale k))
    a ++ a ++ b ++ a ++ a

/-- The recursion keeps the exact count in the main theorem. -/
theorem pass_length (ps : List (Pulse D)) (k : ℕ) :
    (pass ps k).length = 2*ps.length*5^k := by
  induction k with
  | zero => simp [pass]; omega
  | succ k ih =>
    simp only [pass,List.length_append,List.length_map,ih,pow_succ]
    ring

/-- Matrix coordinates of the generators retain the prescribed
order and every signed scalar of the exact physical recursion. -/
theorem pass_matrix (ps : List (Pulse D)) (k : ℕ) (C : Chart D) :
    ((pass ps k).map Pulse.gen).map C.matrix =
      recursiveSuzukiGenerators ((ps.map Pulse.gen).map C.matrix) k := by
  have he (w : List (Pulse D)) (u : ℝ) :
      ((w.map (Pulse.scale u)).map Pulse.gen).map C.matrix =
        ((w.map Pulse.gen).map C.matrix).map (fun A => u • A) := by
    simp only [List.map_map,Function.comp_def,Pulse.scale,C.matrix_smul]
  induction k with
  | zero => simp only [pass,List.map_append,he,List.map_reverse,recursiveSuzukiGenerators]
  | succ k ih => simp only [pass,List.map_append,he,ih,recursiveSuzukiGenerators]

/-- Composition of real pulse scales uses the original realization. -/
theorem Pulse.twice (a b : ℝ) (p : Pulse D) :
    Pulse.scale a (Pulse.scale b p) = Pulse.scale (a*b) p := by
  simp only [Pulse.scale,smul_smul,mul_left_comm b a,mul_assoc]

/-- Every executed pulse is a signed-time use of one of the input
groups, with the same realization as in the supplied data. -/
theorem pass_member (ps : List (Pulse D)) (k : ℕ) (q : Pulse D) (h : q ∈ pass ps k) :
    ∃ p ∈ ps, ∃ a : ℝ, q = Pulse.scale a p := by
  induction k generalizing q with
  | zero =>
    simp only [pass,List.mem_append,List.mem_map,List.mem_reverse,or_self] at h
    obtain ⟨p,hp,rfl⟩ := h
    exact ⟨p,hp,1/2,rfl⟩
  | succ k ih =>
    have hs {a : ℝ} (hw : q ∈ (pass ps k).map (Pulse.scale a)) :
        ∃ p ∈ ps, ∃ b : ℝ, q = Pulse.scale b p := by
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hw
      obtain ⟨g,hg,c,rfl⟩ := ih _ hf
      exact ⟨g,hg,a*c,Pulse.twice ..⟩
    simp only [pass,List.mem_append] at h
    rcases h with (((h|h)|h)|h)|h <;> exact hs h

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
