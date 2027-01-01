/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Three fixed physical groups in one Heisenberg algebra
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}

/-- Three fixed real Lie directions on the full algebraic
domain. They do not depend on an initialization index or precision. -/
def generator (i : Fin 3) : Module.End ℂ Domain :=
  stack (fun n => basis (width n) i)

/-- The matching three fixed physical one-parameter groups. -/
def physical (i : Fin 3) : ℝ → Gate Space :=
  action (fun n => groups (pos n) i)

/-- The generator of the target motion. -/
def total : Module.End ℂ Domain := stack (fun n => fieldOp (width n))

/-- A single target evolution, with the same observation time
in every channel. -/
def evolution : ℝ → Gate Space := action (fun _ => target)

/-- Each global physical generator acts on a one-channel input
by its corresponding prescribed operator. -/
theorem generator_at (i : Fin 3) (f : Domain) (n : ℕ) :
    generator i f n = basis (width n) i (f n) := rfl

/-- The intended target generator really is the sum of the
two active directions on the common algebraic domain. -/
theorem sum_eq : generator 0 + generator 1 = total := by
  apply LinearMap.ext
  intro w
  apply DFinsupp.ext
  intro n
  change (forward (width n) + backward (width n)) (w n) = fieldOp (width n) (w n)
  rw [Wall.sum]

/-- The same structure constants apply simultaneously in
every component of the infinite-dimensional Hilbert space. -/
theorem bracket_eq (i j : Fin 3) :
    generator i * generator j - generator j * generator i =
      ∑ k, rows i j k • generator k := by
  apply LinearMap.ext
  intro w
  apply DFinsupp.ext
  intro n
  rw [Fin.sum_univ_three]
  have hh := congrArg (fun A : Operator (Test (width n)) => A (w n)) (table (width n) i j)
  rw [Fin.sum_univ_three] at hh
  exact hh

/-- The finite coefficient test for a real family of endomorphisms. -/
theorem criterion {T : Type} [AddCommGroup T] [Module ℂ T] (H : Fin 3 → Module.End ℂ T)
    (h : ∀ c : Fin 3 → ℝ, ∑ i, c i • H i = 0 → ∀ i, c i = 0) :
    LinearIndependent ℝ H := Fintype.linearIndependent_iff.mpr h

/-- Linear independence follows on just one component. -/
theorem real_basis : LinearIndependent ℝ generator := by
  refine criterion generator ?_
  intro c hc
  apply (Fintype.linearIndependent_iff.mp (independent (pos 0) (small 0))) c
  rw [Fin.sum_univ_three] at hc ⊢
  apply LinearMap.ext
  intro w
  have h := congrArg (fun A : Module.End ℂ Domain => A (DFinsupp.single 0 w) 0) hc
  change c 0 • generator 0 (DFinsupp.single 0 w) 0 + c 1 • generator 1 (DFinsupp.single 0 w) 0 +
    c 2 • generator 2 (DFinsupp.single 0 w) 0 = (0 : Test (width 0)) at h
  rw [generator_at,generator_at,generator_at,DFinsupp.single_eq_same] at h
  exact h

/-- The three actual groups realize these directions with
skew-adjoint generators on the physical Hilbert space. -/
theorem realized (i : Fin 3) :
    Presents (generator i) (physical i) ∧ SkewAdjoint (physical i) :=
  ⟨presents (fun n => basis_realized (pos n) i),
    skew_adjoint (fun n => basis_realized (pos n) i)⟩

/-- The target realizes the algebraic sum with a skew-adjoint
ambient generator. -/
theorem target_data : Presents (generator 0 + generator 1) evolution ∧ SkewAdjoint evolution := by
  rw [sum_eq]
  have h (n : ℕ) : Realizes (fieldOp (width n)) target := by
    rw [← Wall.sum]
    exact target_realizes _
  exact ⟨presents h,skew_adjoint h⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
