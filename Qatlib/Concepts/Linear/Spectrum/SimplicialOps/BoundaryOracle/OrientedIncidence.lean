/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Access.BlockEncoding.EncodingCore.PrepareUnitary
public import Qatlib.Concepts.Linear.Access.BlockEncoding.EncodingCore.AncillaErrorLaws
public import Mathlib.Data.Fintype.Powerset

/-!
# Oriented boundary incidence and its finite block encoding

Vertex toggles on the full occupancy basis supply a unitary selection family.
Compressing the sum between adjacent permitted grades retains exactly the
oriented deletions. Equal coefficient preparation gives a block encoding
at a distinguished clean selector label, with scale equal to the number
of available vertices. The allowed-face predicate is an input.
-/

@[expose] public section

namespace Qatlib.Concepts.SimplicialOps.BoundaryOracle

open Matrix
open Qatlib.Concepts.BlockEncoding (BlockEncoding)
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.PureStateMath (Ket permMatrix permMatrix_unitary)
open scoped BigOperators Matrix.Norms.L2Operator

variable {V : Type*} [LinearOrder V]

/-- A valid face address has the requested occupancy grade and passes membership. -/
abbrev FaceAddress (allowed : Finset V → Bool) (grade : ℕ) :=
  {s : Finset V // allowed s = true ∧ s.card = grade}

/-- Toggle a single vertex of the occupancy register. -/
def toggleVertex (v : V) (face : Finset V) : Finset V :=
  if v ∈ face then face.erase v else insert v face

/-- Toggling the same vertex twice restores the occupancy register. -/
theorem toggle_vertex_involutive (v : V) : Function.Involutive (toggleVertex v) := by
  intro s
  by_cases hs : v ∈ s
  · simp [toggleVertex, hs, Finset.insert_erase hs]
  · simp [toggleVertex, hs]

/-- The sign of deleting a vertex is the parity of the number of preceding vertices present. -/
def orientationSign (v : V) (face : Finset V) : ℂ :=
  if (face.filter (· < v)).card % 2 = 0 then 1 else -1

variable [Fintype V]

omit [LinearOrder V] in
/-- The full occupancy basis has one address for each bit string on the vertex set. -/
theorem occupancy_basis_card : Fintype.card (Finset V) = 2 ^ Fintype.card V :=
  Fintype.card_finset

/-- A signed toggle is the permutation of the occupancy register after applying orientation signs. -/
noncomputable def signedToggle (v : V) : Matrix (Finset V) (Finset V) ℂ :=
  permMatrix (toggleVertex v) * diagonal (orientationSign v)

/-- Each signed toggle acts unitarily on the full finite occupancy register. -/
theorem signed_toggle_unitary (v : V) : signedToggle v ∈ unitaryGroup (Finset V) ℂ := by
  apply mul_mem (permMatrix_unitary (toggle_vertex_involutive v))
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext s
  by_cases hs : (s.filter (· < v)).card % 2 = 0 <;> simp [orientationSign, hs]

/-- Embed permitted face addresses in the complete occupancy register. -/
def faceInsertion (allowed : Finset V → Bool) (grade : ℕ) :
    Matrix (Finset V) (FaceAddress allowed grade) ℂ :=
  Matrix.of fun full face => if full = face.val then 1 else 0

/-- The valid-address embedding preserves the inner product. -/
theorem face_insertion_isometry (allowed : Finset V → Bool) (grade : ℕ) :
    IsIsometry (faceInsertion allowed grade) := by
  classical
  change (faceInsertion allowed grade)ᴴ * faceInsertion allowed grade = 1
  ext a b
  by_cases h : a = b
  · subst b
    simp [faceInsertion, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_ite]
  · have hv : a.val ≠ b.val := fun e => h (Subtype.ext e)
    simp [faceInsertion, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_ite,
      h, Ne.symm hv]

/-- The grade-`q+1` boundary is the signed-toggle sum compressed to the permitted grades. -/
noncomputable def orientedBoundary (allowed : Finset V → Bool) (q : ℕ) :
    Matrix (FaceAddress allowed q) (FaceAddress allowed (q + 1)) ℂ :=
  (faceInsertion allowed q)ᴴ * (∑ v : V, signedToggle v) * faceInsertion allowed (q + 1)

/-- Place the boundary on the full occupancy basis and assign zero to all unselected addresses. -/
noncomputable def guardedBoundary (allowed : Finset V → Bool) (q : ℕ) :
    Matrix (Finset V) (Finset V) ℂ :=
  faceInsertion allowed q * orientedBoundary allowed q * (faceInsertion allowed (q + 1))ᴴ

/-- A column that fails the membership or grade guard vanishes on the full occupancy basis. -/
theorem guarded_boundary_invalid_column (allowed : Finset V → Bool) (q : ℕ)
    (lower upper : Finset V) (h : ¬ (allowed upper = true ∧ upper.card = q + 1)) :
    guardedBoundary allowed q lower upper = 0 := by
  have hz (s : FaceAddress allowed (q + 1)) : faceInsertion allowed (q + 1) upper s = 0 := by
    have hn : upper ≠ s.val := fun he => h (he ▸ s.property)
    simp [faceInsertion, hn]
  rw [guardedBoundary, Matrix.mul_apply]
  simp [Matrix.conjTranspose_apply, hz]

/-- A boundary entry is the alternating sum over vertex deletions producing its row. -/
theorem oriented_boundary_entry (allowed : Finset V → Bool) (q : ℕ)
    (lower : FaceAddress allowed q) (upper : FaceAddress allowed (q + 1)) :
    orientedBoundary allowed q lower upper =
      ∑ v ∈ upper.val, if lower.val = upper.val.erase v then orientationSign v upper.val else 0 := by
  classical
  have hs (M : Matrix (Finset V) (Finset V) ℂ) :
      ((faceInsertion allowed q)ᴴ * M * faceInsertion allowed (q + 1)) lower upper =
        M lower.val upper.val := by
    rw [Matrix.mul_assoc]
    simp [faceInsertion, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_ite]
  rw [orientedBoundary, hs, Matrix.sum_apply]
  have hzero (v : V) (h : v ∉ upper.val) : signedToggle v lower.val upper.val = 0 := by
    simp only [signedToggle, Matrix.mul_diagonal, permMatrix, Matrix.of_apply]
    have hv : toggleVertex v upper.val ≠ lower.val := by
      intro he
      rw [toggleVertex, ite_eq_right h] at he
      have hc := congrArg Finset.card he
      rw [Finset.card_insert_of_notMem h, upper.property.2, lower.property.2] at hc
      omega
    simp [Ne.symm hv]
  calc
    _ = ∑ v ∈ upper.val, signedToggle v lower.val upper.val :=
      (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hzero v hv).symm
    _ = _ := Finset.sum_congr rfl fun v hv => by
      simp [signedToggle, Matrix.mul_diagonal, permMatrix, toggleVertex, hv, ite_mul]

/-- Every nonzero boundary entry arises from erasing one of the vertices of its column. -/
theorem boundary_entry_support (allowed : Finset V → Bool) (q : ℕ)
    (lower : FaceAddress allowed q) (upper : FaceAddress allowed (q + 1))
    (h : orientedBoundary allowed q lower upper ≠ 0) :
    ∃ v ∈ upper.val, lower.val = upper.val.erase v := by
  by_contra hn
  apply h
  rw [oriented_boundary_entry]
  exact Finset.sum_eq_zero (fun v hv => ite_eq_right (fun he => hn ⟨v, hv, he⟩))

/-- Each boundary column has at most one nonzero entry per deletable vertex. -/
theorem boundary_column_sparsity (allowed : Finset V → Bool) (q : ℕ)
    (upper : FaceAddress allowed (q + 1)) :
    (Finset.univ.filter (fun lower => orientedBoundary allowed q lower upper ≠ 0)).card ≤ q + 1 := by
  classical
  let active := Finset.univ.filter (fun lower => orientedBoundary allowed q lower upper ≠ 0)
  have hsub : active.image Subtype.val ⊆ upper.val.image (fun v => upper.val.erase v) := by
    intro f hf
    obtain ⟨low, hl, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨v, hv, he⟩ := boundary_entry_support allowed q low upper (Finset.mem_filter.mp hl).2
    exact Finset.mem_image.mpr ⟨v, hv, he.symm⟩
  change active.card ≤ q + 1
  rw [← upper.property.2, ← Finset.card_image_of_injective active Subtype.val_injective]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Every row has at most one nonzero entry per vertex outside the row face. -/
theorem boundary_row_sparsity (allowed : Finset V → Bool) (q : ℕ)
    (lower : FaceAddress allowed q) :
    (Finset.univ.filter (fun upper => orientedBoundary allowed q lower upper ≠ 0)).card ≤
      Fintype.card V - q := by
  classical
  let active := Finset.univ.filter (fun upper => orientedBoundary allowed q lower upper ≠ 0)
  have hsub : active.image Subtype.val ⊆ (lower.valᶜ).image (fun v => insert v lower.val) := by
    intro f hf
    obtain ⟨upper, hu, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨v, hv, he⟩ := boundary_entry_support allowed q lower upper (Finset.mem_filter.mp hu).2
    have hnot : v ∉ lower.val := by rw [he]; exact Finset.notMem_erase v upper.val
    exact Finset.mem_image.mpr ⟨v, Finset.mem_compl.mpr hnot, by rw [he, Finset.insert_erase hv]⟩
  change active.card ≤ Fintype.card V - q
  calc
    active.card = (active.image Subtype.val).card :=
      (Finset.card_image_of_injective active Subtype.val_injective).symm
    _ ≤ (lower.valᶜ).card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    _ = Fintype.card V - q := by rw [Finset.card_compl, lower.property.2]

/-- Select each signed toggle with the same positive coefficient. -/
noncomputable def boundaryUnitary (clean : V) :
    Matrix (V × Finset V) (V × Finset V) ℂ :=
  coefficientLCUUnitary (fun _ => 1) signedToggle clean

/-- Encode a valid face address with the selector at its distinguished clean label. -/
noncomputable def boundaryFrame (allowed : Finset V → Bool) (q : ℕ) (clean : V) :
    Matrix (V × Finset V) (FaceAddress allowed q) ℂ :=
  prepareLift (Ket clean) * faceInsertion allowed q

/-- The selected unitary exactly block encodes the boundary with vertex-count scale. -/
theorem boundary_block_encoding (allowed : Finset V → Bool) (q : ℕ) (clean : V) :
    BlockEncoding (orientedBoundary allowed q) (boundaryUnitary clean)
      (boundaryFrame allowed q clean) (boundaryFrame allowed (q + 1) clean)
      (Fintype.card V : ℝ) 0 := by
  let E := prepareLift (I := Finset V) (Ket clean)
  have hE : IsIsometry E := by
    apply prepareLift_isIsometry
    simp [Ket]
  have hmass : coefficientMass (fun _ : V => (1 : ℂ)) = (Fintype.card V : ℝ) := by
    simp [coefficientMass]
  have hpos : 0 < (Fintype.card V : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨clean⟩)
  have h := coefficientLCUUnitary_blockEncoding (fun _ : V => 1) signedToggle clean
    (hmass.symm ▸ hpos) signed_toggle_unitary
  rw [hmass] at h
  have hExact : ∑ v : V, signedToggle v = (Fintype.card V : ℝ) • compress E (boundaryUnitary clean) E := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [one_smul, E, boundaryUnitary] using h.error_le
  refine ⟨h.unitary,
    Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul hE (face_insertion_isometry allowed q),
    Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul hE (face_insertion_isometry allowed (q + 1)),
    hpos, le_rfl, ?_⟩
  have hcompress :
      compress (boundaryFrame allowed q clean) (boundaryUnitary clean) (boundaryFrame allowed (q + 1) clean) =
      (faceInsertion allowed q)ᴴ * compress E (boundaryUnitary clean) E * faceInsertion allowed (q + 1) := by
    simp [boundaryFrame, compress, E, Matrix.mul_assoc]
  rw [hcompress, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hExact, ← orientedBoundary, sub_self, norm_zero]

/-- The compressed boundary is a contraction, and the adjoint word encodes its adjoint
with the same scale and the frames exchanged. -/
theorem boundary_encoding_norm_and_adjoint (allowed : Finset V → Bool) (q : ℕ) (clean : V) :
    ‖compress (boundaryFrame allowed q clean) (boundaryUnitary clean)
      (boundaryFrame allowed (q + 1) clean)‖ ≤ 1 ∧
    BlockEncoding (orientedBoundary allowed q)ᴴ (boundaryUnitary clean)ᴴ
      (boundaryFrame allowed (q + 1) clean) (boundaryFrame allowed q clean)
      (Fintype.card V : ℝ) 0 := by
  have h := boundary_block_encoding allowed q clean
  exact ⟨(compress_norm_le h.left_isometry h.right_isometry _).trans (unitary_norm_le_one h.unitary),
    Qatlib.Concepts.BlockEncoding.Encoding.BlockEncoding.adjoint h⟩

end Qatlib.Concepts.SimplicialOps.BoundaryOracle
