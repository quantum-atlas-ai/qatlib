/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GenHidShift05.ShiftPgm.SolutionBlocks

/-!
# Fixed-source Fourier blocks of the queried state

[ChildsVanDam2007HiddenShift], fixed arXiv preprint pp. 4–5, Eqs. (6)–(9).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Matrix

namespace Qatlib.Papers.GenHidShift05.ShiftPgm.FourierTarget

open OraclePreparation (Address)
open FourierDensity
open SolutionBlocks
open Qatlib.Foundations.PureStateMath (Normalized)
open Qatlib.Papers.GenHidShift05.MainResults (boxDot solCount)

/-- The actual copy-register Fourier unitary gives all entries of Eq. (6) and the uniform
marginal for every common frequency block. -/
def SourceFourierBlocks : Prop :=
  ∀ (M N : ℕ) (_ : NeZero M) (_ : NeZero N)
    (A : Type) (_ : AddGroup A) (_ : Fintype A) (_ : DecidableEq A)
    (s : ZMod N) (f : Address M N → A),
    (∀ (b : ℕ) (hb : b+1<M) (x : ZMod N),
      f (⟨b, by omega⟩, x) = f (⟨b+1,hb⟩, x+s)) →
    Function.Injective (fun x => f (⟨0, NeZero.pos M⟩,x)) →
    ∀ k : ℕ,
      copyMatrix k (secondFourier (M:=M) (N:=N)) ∈ Matrix.unitaryGroup (Fin k → Address M N) ℂ ∧
      (∀ p q : Fin k → Address M N,
        fourierCopies f k p q =
          if (fun i => (p i).2) = (fun i => (q i).2) then
            (((M : ℂ) * N) ^ k)⁻¹ *
              ZMod.stdAddChar (s * (boxDot N M k (fun i => (p i).2) (fun i => (p i).1) -
                boxDot N M k (fun i => (q i).2) (fun i => (q i).1))) else 0) ∧
      (∀ x : Fin k → ZMod N,
        (∑ b : Fin k → Fin M, fourierCopies f k (fun i => (b i,x i)) (fun i => (b i,x i))) =
          ((N : ℂ)^k)⁻¹)

/-- The exact conditional entries come from the independently prepared oracle state. -/
theorem source_fourier_blocks : SourceFourierBlocks := by
  intro M N _ _ A _ _ _ s f step inj k
  exact ⟨copyFourier_unitary k, fourierCopies_apply s f step inj k,
    fourierCopies_frequency s f step inj k⟩

/-- The true fibre vectors and the Eq. (9) matrix built from the same physical query tape. -/
def SourceMatrixFibres : Prop :=
  (∀ (M N k : ℕ) (x : Fin k → ZMod N) (w : ZMod N),
    (0 < solCount N M k x w → Normalized (solutionVector (M:=M) x w)) ∧
    (solCount N M k x w = 0 → solutionVector (M:=M) x w = 0)) ∧
  (∀ (M N : ℕ) (_ : NeZero M) (_ : NeZero N)
    (A : Type) (_ : AddGroup A) (_ : Fintype A) (_ : DecidableEq A)
    (s : ZMod N) (f : Address M N → A),
    (∀ (b : ℕ) (hb : b+1<M) (x : ZMod N),
      f (⟨b, by omega⟩, x) = f (⟨b+1,hb⟩, x+s)) →
    Function.Injective (fun x => f (⟨0, NeZero.pos M⟩,x)) →
    ∀ k : ℕ, fourierCopies f k = solutionExpansion (M:=M) (k:=k) s)

/-- The physical Eq. (9) expansion uses the exact nonempty and empty fibre vectors. -/
theorem source_matrix_fibres : SourceMatrixFibres := by
  refine ⟨?_, ?_⟩
  · intro M N k x w
    exact ⟨solutionVector_normalized x w, solutionVector_eq_zero x w⟩
  · intro M N _ _ A _ _ _ s f step inj k
    exact fourierCopies_eq_solutionExpansion s f step inj

end Qatlib.Papers.GenHidShift05.ShiftPgm.FourierTarget
