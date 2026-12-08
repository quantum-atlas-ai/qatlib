/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryPropagationIndex

@[expose] public section

/-!
# The physical matrix elements in the gamma basis

The columns in [AharonovEtAl2007Adiabatic], §4.3, are the
actual physical history vectors. Their adjoint and forward
embeddings give the legal-space compression in Claim 4.4.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The inclusion of the indexed computational basis of legal words into the lattice basis. -/
def legalEmbed {n R : ℕ} (hn : 0 < n) : Matrix (Basis n R) (HistoryCoord n R) ℂ :=
  fun w a => if w = legalWord (R := R) hn a then 1 else 0

/-- The physical columns of the original input-labelled history states. -/
def gammaEmbed {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R) :
    Matrix (Basis n R) (HistoryCoord n R) ℂ :=
  fun w a => geometryGamma hn C a.1 a.2 w

/-- Distinct indices name distinct legal physical computational words. -/
private theorem legal_word_injective {n R : ℕ} (hn : 0 < n) : Function.Injective (legalWord (R := R) hn) :=
  fun _ _ h => (legalWordEquiv hn).injective (Subtype.ext h)

/-- The physical gamma columns factor through the legal computational inclusion. -/
theorem gamma_embed_eq {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R) :
    gammaEmbed hn C = legalEmbed (R := R) hn * gammaCoords C := by
  classical
  ext w b
  change geometryGamma hn C b.1 b.2 w = (legalEmbed (R := R) hn * gammaCoords C) w b
  by_cases hw : LegalShape (shapeOf w)
  · obtain ⟨a, ha⟩ := (legalWordEquiv hn).surjective ⟨w, hw⟩
    have he : legalWord (R := R) hn a = w := congrArg Subtype.val ha
    rw [← he, gamma_coord_entry, Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [legalEmbed]
    · intro j _ hj
      have hne : legalWord (R := R) hn a ≠ legalWord (R := R) hn j := fun h => hj ((legal_word_injective hn h).symm)
      simp [legalEmbed, hne]
    · simp
  · have hs : shapeOf w ≠ clockShape b.1 := by
      intro he
      apply hw
      rw [he]
      exact clock_shape_legal hn b.1
    rw [geometry_gamma_sector hn C b.1 b.2 w hs, Matrix.mul_apply]
    symm
    apply Finset.sum_eq_zero
    intro a _
    have hne : w ≠ legalWord (R := R) hn a := by
      intro h
      apply hw
      rw [h]
      exact (legalWordEquiv hn a).prop
    simp [legalEmbed, hne]

/-- The left legal adjoint selects the row at the chosen physical word. -/
private theorem legal_embed_left {n R : ℕ} {ι : Type*} (hn : 0 < n)
    (M : Matrix (Basis n R) ι ℂ) (a : HistoryCoord n R) (b : ι) :
    ((legalEmbed (R := R) hn)ᴴ * M) a b = M (legalWord (R := R) hn a) b := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (legalWord (R := R) hn a)]
  · simp [Matrix.conjTranspose_apply, legalEmbed]
  · intro j _ hj
    simp [Matrix.conjTranspose_apply, legalEmbed, hj]
  · simp

/-- The right legal inclusion selects the column at the chosen physical word. -/
private theorem legal_embed_right {n R : ℕ} {ι : Type*} (hn : 0 < n)
    (M : Matrix ι (Basis n R) ℂ) (a : ι) (b : HistoryCoord n R) :
    (M * legalEmbed (R := R) hn) a b = M a (legalWord (R := R) hn b) := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (legalWord (R := R) hn b)]
  · simp [legalEmbed]
  · intro j _ hj
    simp [legalEmbed, hj]
  · simp

/-- The gamma columns are an isometric embedding into the full physical Hilbert space. -/
theorem gamma_embed_isometry {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R) :
    (gammaEmbed hn C)ᴴ * gammaEmbed hn C = 1 := by
  classical
  have he : (legalEmbed (R := R) hn)ᴴ * legalEmbed (R := R) hn = 1 := by
    ext a b
    rw [legal_embed_left]
    have hh : legalWord (R := R) hn a = legalWord (R := R) hn b ↔ a = b := (legal_word_injective hn).eq_iff
    simp [legalEmbed, Matrix.one_apply, hh]
  have hg := (Matrix.mem_unitaryGroup_iff').mp (gamma_coords_unitary C)
  rw [Matrix.star_eq_conjTranspose] at hg
  rw [gamma_embed_eq, Matrix.conjTranspose_mul]
  calc
    _ = (gammaCoords C)ᴴ * ((legalEmbed (R := R) hn)ᴴ * legalEmbed (R := R) hn) * gammaCoords C := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [he, Matrix.mul_one, hg]

/-- The coordinate formula is exactly the compression by the physical gamma columns. -/
theorem gamma_compression_physical {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R)
    (H : Hamiltonian (Basis n R)) :
    (gammaEmbed hn C)ᴴ * H.mat * gammaEmbed hn C = gammaCompression hn C H := by
  have he : (legalEmbed (R := R) hn)ᴴ * H.mat * legalEmbed (R := R) hn = H.mat.submatrix (legalWord (R := R) hn) (legalWord (R := R) hn) := by
    ext a b
    exact (legal_embed_right hn _ a b).trans (legal_embed_left hn H.mat a (legalWord (R := R) hn b))
  unfold gammaCompression
  rw [gamma_embed_eq, Matrix.conjTranspose_mul, ← he]
  simp only [Matrix.mul_assoc]

/-- The full physical gamma matrix elements in Claim 4.4 are exactly the fixed-input path edge. -/
theorem physical_propagation_gamma_entry {n R : ℕ} (h : 2 ≤ n) (C : ArrangedCircuit n R)
    (l : Fin (clockLength n R)) (t u : Fin (clockLength n R + 1)) (x y : CompBasis n) :
    let E := gammaEmbed (Nat.lt_of_lt_of_le (by decide : 0 < 2) h) C
    (Eᴴ * (propagationAt h C l).mat * E) (t, x) (u, y) =
      if x = y then pathEdge l.castSucc l.succ t u else 0 := by
  intro E
  rw [gamma_compression_physical]
  exact propagation_at_gamma_entry h C l t u x y

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
