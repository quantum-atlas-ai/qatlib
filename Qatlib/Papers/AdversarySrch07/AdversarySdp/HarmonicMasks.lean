/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.HarmonicCorners
public import Qatlib.Papers.AdversarySrch07.AdversarySdp.CircleMaskNorm
import Qatlib.Foundations.Operator.Matrices.MatrixAlgebra.ComplexToReal.RealSpectralNorm
import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.GeneralAdversaryIteration
import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.TensorOperatorNorm
import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

/-!
# The four half Hilbert blocks of each source query mask

Reindex the actual complex query mask of [ChildsLee2008], Section 5.1, first by the
query's two cyclic halves and then by the two oriented ends of each half. Each exchange
has two nonzero positions, yielding four normalized half Hilbert blocks. At an odd size,
one middle coordinate in each cyclic half gives two zero rows and two zero columns.
-/

set_option autoImplicit false
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator Kronecker
open Matrix
open Qatlib.Papers.AdversarySrch07.MainResults (ospDelta)
open Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound (toeplitz)
open Qatlib.Papers.AdversarySrch07.MainResults (circleAddressEquiv)
open Qatlib.Concepts.AdversaryBounds.AdvDuality (norm_submatrix_supported)
open Qatlib.Concepts.ReferenceError.RefTraceError (l2_norm_kronecker)
open Qatlib.Foundations.MatrixAlgebra.ComplexToReal (norm_complexify_symmetric)

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

/-- The Euclidean operator norm of the real harmonic Toeplitz matrix is exactly the norm of
one complex normalized half Hilbert block, including the odd-size zero padding. -/
theorem harmonic_toeplitz_norm_eq (n : ℕ) :
    ‖toeplitz n (harmonicWeight n)‖ = ‖Real.pi⁻¹ • halfHilbert (n / 2)‖ := by
  let T := toeplitz n (harmonicWeight n)
  let A := T.map Complex.ofRealHom
  have hT : T.IsHermitian := Matrix.IsHermitian.ext fun i j => by
    simpa only [star_trivial] using harmonic_toeplitz_symmetric n j i
  have hA : A.IsHermitian := Matrix.IsHermitian.ext fun i j => by
    change star (Complex.ofReal (T j i)) = Complex.ofReal (T i j)
    rw [show T j i = T i j from harmonic_toeplitz_symmetric n j i]
    simp
  have hinj : Function.Injective (endAddress n) := by
    intro x y h
    exact Sum.inl.inj ((cornerEquiv n).injective (show cornerEquiv n (.inl x) = cornerEquiv n (.inl y) from h))
  have hz (y : Fin n) (hy : ¬ ∃ p, endAddress n p = y) (z : Fin n) : A y z = 0 := by
    obtain ⟨p, rfl⟩ := (cornerEquiv n).surjective y
    cases p with
    | inl p => exact (hy ⟨p, rfl⟩).elim
    | inr t =>
      change (toeplitz n (harmonicWeight n) (cornerAddress n (.inr t)) z : ℂ) = 0
      rw [harmonic_middle_row_zero]; rfl
  have hblocks : A.submatrix (endAddress n) (endAddress n) =
      (Real.pi⁻¹ • halfHilbert (n / 2)) ⊗ₖ (Equiv.swap false true).permMatrix ℂ := by
    ext p q
    exact congrFun (congrFun (harmonic_toeplitz_blocks n) (.inl p)) (.inl q)
  calc
    ‖T‖ = ‖A‖ := (norm_complexify_symmetric hT).symm
    _ = ‖A.submatrix (endAddress n) (endAddress n)‖ :=
      (norm_submatrix_supported _ hinj A hA hz).symm
    _ = _ := by rw [hblocks, l2_norm_kronecker, Matrix.permMatrix_l2_opNorm_eq, mul_one]

/-- The Section 5.1 reciprocal-distance weights satisfy the actual Toeplitz norm constraint. -/
theorem harmonic_toeplitz_contraction (n : ℕ) : ‖toeplitz n (harmonicWeight n)‖ ≤ 1 := by
  rw [harmonic_toeplitz_norm_eq]
  exact normalized_half_hilbert_le_one _

/-- Reindex a cyclic input by its oriented end, optional middle index, and query half. -/
def maskCornerEquiv (n : ℕ) (j : Fin (2 * n)) :
    ((Fin (n / 2) × Bool) ⊕ Fin (n % 2)) × Bool ≃ Fin (2 * n) :=
  (((cornerEquiv n).prodCongr (Equiv.refl Bool)).trans circleAddressEquiv).trans (circleShift j).symm

/-- Each genuine Hadamard-masked witness is permutation-equivalent to four copies of
`Z_(n/2) / π` at the two exchanges, with the middle coordinates zero. -/
theorem harmonic_mask_four_corners (n : ℕ) (hn : 0 < n) (j : Fin (2 * n)) :
    (((cyclicWeights n (harmonicWeight n)).map Complex.ofRealHom) ⊙ ospDelta n j).submatrix
      (maskCornerEquiv n j) (maskCornerEquiv n j) =
      Matrix.fromBlocks ((Real.pi⁻¹ • halfHilbert (n / 2)) ⊗ₖ (Equiv.swap false true).permMatrix ℂ)
        0 0 (0 : Matrix (Fin (n % 2)) (Fin (n % 2)) ℂ) ⊗ₖ (Equiv.swap false true).permMatrix ℂ := by
  rw [← harmonic_toeplitz_blocks]
  ext p q
  change (cyclicWeights n (harmonicWeight n) _ _ : ℂ) * ospDelta n j _ _ = _
  have h := cyclic_weights_mask_shift n hn (harmonicWeight n) j
    (cornerEquiv n p.1, p.2) (cornerEquiv n q.1, q.2)
  rw [show (cyclicWeights n (harmonicWeight n) (maskCornerEquiv n j p) (maskCornerEquiv n j q) : ℂ) *
      ospDelta n j (maskCornerEquiv n j p) (maskCornerEquiv n j q) = _ from h]
  rcases p with ⟨u,b⟩; rcases q with ⟨v,c⟩
  cases b <;> cases c <;> simp [Equiv.Perm.permMatrix]

/-- In an actual query mask, both the row and the column at each reindexed middle label vanish. -/
theorem harmonic_mask_middle_zero {n : ℕ} (hn : 0 < n) (j : Fin (2 * n))
    (t : Fin (n % 2)) (b : Bool) (x : Fin (2 * n)) :
    let M := ((cyclicWeights n (harmonicWeight n)).map Complex.ofRealHom) ⊙ ospDelta n j
    let u := maskCornerEquiv n j (.inr t, b)
    M u x = 0 ∧ M x u = 0 := by
  obtain ⟨z, rfl⟩ := (maskCornerEquiv n j).surjective x
  have blocks := harmonic_mask_four_corners n hn j
  have row := congrFun (congrFun blocks (.inr t, b)) z
  have col := congrFun (congrFun blocks z) (.inr t, b)
  rcases z with ⟨q,c⟩
  cases q <;> exact ⟨row.trans (by simp [Matrix.fromBlocks]), col.trans (by simp [Matrix.fromBlocks])⟩

/-- Each remaining row has a nonzero entry in the opposite end of the opposite query half. -/
theorem harmonic_mask_end_nonzero {n : ℕ} (hn : 0 < n) (j : Fin (2 * n))
    (i : Fin (n / 2)) (b c : Bool) :
    let M := ((cyclicWeights n (harmonicWeight n)).map Complex.ofRealHom) ⊙ ospDelta n j
    ∃ y, M (maskCornerEquiv n j (.inl (i,b),c)) y ≠ 0 := by
  have hi := i.isLt
  let k : Fin (n / 2) := ⟨0, by omega⟩
  let v : ((Fin (n / 2) × Bool) ⊕ Fin (n % 2)) × Bool := (.inl (k,!b), !c)
  refine ⟨maskCornerEquiv n j v, ?_⟩
  have entry := congrFun (congrFun (harmonic_mask_four_corners n hn j) (.inl (i,b),c)) v
  apply ne_of_eq_of_ne entry
  have hden : (i.val : ℂ) + 1 ≠ 0 := by exact_mod_cast (show i.val + 1 ≠ 0 by omega)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  cases b <;> cases c <;>
    simp [v, k, Matrix.fromBlocks, Equiv.Perm.permMatrix, Matrix.smul_apply, halfHilbert,
      Nat.sub_pos_of_lt hi, Complex.real_smul, hden, hpi]

/-- At odd list sizes there are two middle input labels, one in each half of the query mask. -/
theorem odd_middle_count (m : ℕ) : Fintype.card (Fin ((2 * m + 1) % 2) × Bool) = 2 := by
  simp

/-- The norm of every original masked matrix equals the norm of a single normalized block. -/
theorem harmonic_mask_norm_eq {n : ℕ} (hn : 0 < n) (j : Fin (2 * n)) :
    ‖((cyclicWeights n (harmonicWeight n)).map Complex.ofRealHom) ⊙ ospDelta n j‖ =
      ‖Real.pi⁻¹ • halfHilbert (n / 2)‖ :=
  (cyclic_weights_mask_norm n hn _ j).trans (harmonic_toeplitz_norm_eq n)

/-- The actual query-masked witness is a contraction for every source coordinate. -/
theorem harmonic_mask_contraction (n : ℕ) (hn : 0 < n) (j : Fin (2 * n)) :
    ‖((cyclicWeights n (harmonicWeight n)).map Complex.ofRealHom) ⊙ ospDelta n j‖ ≤ 1 := by
  rw [cyclic_weights_mask_norm n hn]
  exact harmonic_toeplitz_contraction n

end Qatlib.Papers.AdversarySrch07.AdversarySdp
