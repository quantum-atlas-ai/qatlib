/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Reversal.Symmetry

@[expose] public section

/-!
# An exact two-block reduction for every intermediate SDP variable
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Reversal

open Finset Matrix
open scoped ComplexOrder
open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Papers.OrderedSearch06.LaurentDefs

variable {n : ℕ}

/-- Real symmetric matrices of the stated size. -/
abbrev SymmetricBlock (n : ℕ) :=
  {M : Matrix (Fin n) (Fin n) ℂ // IsRealSymmetric M}

/-- The ambient space after averaging and before imposing the trace and
matching constraints or the positive semidefinite cone. -/
abbrev Reduced (n : ℕ) :=
  {M : Matrix (Fin n) (Fin n) ℂ //
    IsRealSymmetric M ∧ counteridentity n * M * counteridentity n = M}

/-- Each of the two diagonal blocks is real symmetric. -/
theorem real_parts (X : Reduced n) :
    IsRealSymmetric (plus X.val) ∧ IsRealSymmetric (minus X.val) := by
  have h := (forward_real X.val).mp X.property.1
  rw [split_blocks X.property.2] at h
  exact (blocks_real (n := n) _ _).mp h

/-- Reconstructing two real symmetric blocks gives exactly the
required symmetry on the original space. -/
theorem real_reconstruct (A : SymmetricBlock ((n+1)/2)) (B : SymmetricBlock (n/2)) :
    IsRealSymmetric (backward (blocks (n := n) A.val B.val)) := by
  rw [forward_real,recover]
  exact (blocks_real (n := n) _ _).mpr ⟨A.property,B.property⟩

/-- This is a bijection of ambient variables, so the two blocks
introduce no duplicates or implicit equality constraints. -/
def coordinates (n : ℕ) :
    Reduced n ≃ SymmetricBlock ((n+1)/2) × SymmetricBlock (n/2) where
  toFun X := (⟨plus X.val,(real_parts X).1⟩,⟨minus X.val,(real_parts X).2⟩)
  invFun z := ⟨backward (blocks z.1.val z.2.val),real_reconstruct z.1 z.2,
      unsplit z.1.val z.2.val⟩
  left_inv X := by
    apply Subtype.ext
    change backward (blocks (n := n) (plus X.val) (minus X.val)) = X.val
    rw [← split_blocks X.property.2,reconstruct]
  right_inv z := by
    apply Prod.ext <;> apply Subtype.ext
    · change plus (backward (blocks (n := n) z.1.val z.2.val)) = z.1.val
      rw [plus,recover]
      rfl
    · change minus (backward (blocks (n := n) z.1.val z.2.val)) = z.2.val
      rw [minus,recover]
      rfl

/-- One full PSD test is equivalent to the two smaller tests. -/
theorem psd_iff {M : Matrix (Fin n) (Fin n) ℂ}
    (h : counteridentity n * M * counteridentity n = M) :
    M.PosSemidef ↔ (plus M).PosSemidef ∧ (minus M).PosSemidef := by
  rw [forward_psd,split_blocks h]
  exact posSemidef_fromBlocks_zero _ _

/-- All stages use the same two fixed subspaces. Recombination retains
the endpoints, traces and every alternating diagonal identity. -/
theorem reduced_iff (n k : ℕ) :
    PaperSDP n k ↔ ∃ A : ℕ → SymmetricBlock ((n+1)/2), ∃ B : ℕ → SymmetricBlock (n/2),
      (∀ t, (A t).val.PosSemidef ∧ (B t).val.PosSemidef) ∧
      SolvesPaperSDP n k (fun t => backward (blocks (A t).val (B t).val)) := by
  refine ⟨?_,fun ⟨_,_,_,h⟩ => ⟨_,h⟩⟩
  rintro ⟨Q,hQ⟩
  obtain ⟨hs,hj⟩ := solvesPaperSDP_jsym n k Q hQ
  let X (t : ℕ) : Reduced n := ⟨jsymPart n (Q t),hs.2.1 t,hj t⟩
  refine ⟨fun t => (coordinates n (X t)).1,fun t => (coordinates n (X t)).2,
    fun t => (psd_iff (hj t)).mp (hs.1 t),?_⟩
  have he (t : ℕ) : backward (blocks (n := n) (coordinates n (X t)).1.val
      (coordinates n (X t)).2.val) = jsymPart n (Q t) :=
    congrArg Subtype.val ((coordinates n).symm_apply_apply (X t))
  simp_rw [he]
  exact hs

end Qatlib.Papers.OrderedSearch06.MainResults.Reversal
