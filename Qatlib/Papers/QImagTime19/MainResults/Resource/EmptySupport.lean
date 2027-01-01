/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.Resource.Synthesis

/-!
# An empty QITE support can still carry a phase

The empty subsystem has dimension one. Its lifted operator is a
scalar unitary. To preserve the exact matrix on a nonempty physical
register, apply that phase to an explicitly identified existing wire.
A register of width zero admits only the empty native program.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.EmptySupport

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open LocalSupport

variable {N : ℕ}
open Synthesis

variable {S : Finset (Fin N)} {V : Matrix (Reg N) (Reg N) ℂ}

/-- An empty subsystem gives a scalar of unit modulus on the entire register. -/
theorem scalar (hV : LocalUnitary (splitSites (∅ : Finset (Fin N))) V) :
    ∃ a : ℂ, a * star a = 1 ∧ V = a • (1 : Matrix (Reg N) (Reg N) ℂ) := by
  obtain ⟨U,hU,rfl⟩ := hV
  let D := (∅ : Finset (Fin N)) → Bool
  let z : D := fun _ => false
  let a := U z z
  have hz (x : D) : x = z := by
    funext i
    exact (Finset.notMem_empty i.val i.property).elim
  have he : U = a • (1 : Matrix D D ℂ) := by
    ext i j
    rw [hz i,hz j,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
  rw [he, Matrix.mem_unitaryGroup_iff,star_smul,star_one,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,smul_smul] at hU
  have ha : a * star a = 1 := by
    have h := congrArg (fun A => A z z) hU
    simpa [Matrix.smul_apply] using h
  refine ⟨a,ha,?_⟩
  rw [he,← lift_one (splitSites (∅ : Finset (Fin N)))]
  ext x y
  simp only [lift,Matrix.of_apply,Matrix.smul_apply]
  split <;> simp

/-- A scalar one-wire gate gives exactly the same global phase on every input. -/
theorem phase_matrix (i : Fin N) (a : ℂ) :
    wireGate N i (a • (1 : Matrix Bool Bool ℂ)) = a • (1 : Matrix (Reg N) (Reg N) ℂ) := by
  rw [← wireGate_one N i]
  ext x y
  rw [Matrix.smul_apply,wireGate_apply,wireGate_apply,Matrix.smul_apply]
  split <;> simp

/-- A single unary instruction implements any phase on an empty support,
using an existing wire and no CNOT gates. -/
theorem empty_step (i : Fin N) (hV : LocalUnitary (splitSites (∅ : Finset (Fin N))) V) :
    ∃ gs : List (ReflectionGate N),
      Implements V gs ∧ Inside {i} gs ∧ gs.length = 1 ∧ cnots gs = 0 := by
  obtain ⟨a,ha,h⟩ := scalar hV
  let A := a • (1 : Matrix Bool Bool ℂ)
  have hu : A ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have ha' : star a * a = 1 := (mul_comm _ _).trans ha
    simp only [A,star_smul,star_one,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      smul_smul,ha',one_smul]
  refine ⟨[.inl (i,A)],⟨?_,?_⟩,?_,rfl,rfl⟩
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact hu
  · rw [reflectionProgramMatrix,reflectionProgramMatrix,Matrix.one_mul,reflectionGateMatrix,
      h,phase_matrix]
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact Finset.Subset.refl _

/-- The wire available for the scalar-only special case is explicitly named. -/
def physical (i : Fin N) (S : Finset (Fin N)) : Finset (Fin N) :=
  if S.Nonempty then S else {i}

/-- A local update has a legal exact program with no added work wires.
For empty support only, one existing physical site carries the phase. -/
theorem compile (i : Fin N) (hV : LocalUnitary (splitSites S) V) :
    ∃ gs : List (ReflectionGate N), Implements V gs ∧ Inside (physical i S) gs ∧
      gs.length ≤ gateBudget S.card ∧ (S = ∅ → gs.length = 1 ∧ cnots gs = 0) := by
  by_cases hs : S.Nonempty
  · obtain ⟨gs,hg,hi,hb⟩ := on_sites hs hV
    rw [physical,ite_eq_left hs]
    exact ⟨gs,hg,hi,hb,fun he => (hs.ne_empty he).elim⟩
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs
    obtain ⟨gs,hg,hi,hb,hc⟩ := empty_step i hV
    rw [physical,ite_eq_right hs]
    exact ⟨gs,hg,hi,hb.trans_le (gateBudget_pos _),fun _ => ⟨hb,hc⟩⟩

/-- With no physical wire the native gate alphabet can realize only identity. -/
theorem zero_width (A : Matrix (Reg 0) (Reg 0) ℂ) :
    (∃ gs : List (ReflectionGate 0), Implements A gs) ↔ A = 1 := by
  constructor
  · rintro ⟨gs,_,h⟩
    cases gs with
    | nil => exact h.symm
    | cons g gs =>
      rcases g with ⟨i,_⟩ | ⟨i,_⟩ <;> exact Fin.elim0 i
  · rintro rfl
    exact ⟨[],by simp [Implements,reflectionLegal,reflectionProgramMatrix]⟩

end Qatlib.Papers.QImagTime19.MainResults.Resource.EmptySupport
