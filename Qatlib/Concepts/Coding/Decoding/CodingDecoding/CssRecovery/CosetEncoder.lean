/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Coding.Decoding.CodingDecoding.CssRecovery.ExhaustiveDecoder
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.PauliAlgebra.CliffordTableauConstructionDefs

/-!
# CSS encoding by coherent binary cosets

An encoding chart consists of an injective binary map from logical and
uniform registers, a binary left inverse, and the CSS check relations.
Two CNOT words compute the output label and erase the input registers.
With a uniform superposition on the auxiliary register, the resulting
columns are orthonormal code vectors. Preparation uses one Hadamard per
uniform-register wire.
-/

@[expose] public section

namespace Qatlib.Concepts.CodingDecoding.CssRecovery

open Qatlib.Concepts.CodingDecoding.CssRecovery
open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.ErrorCorrection.Recovery
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliAlgebra (regVecEquiv)
open scoped Matrix

variable {n p q k r : ℕ}

/-- Binary coordinates for disjoint CSS cosets. The forward map lands in the Z kernel
and every X check translates only the uniform register. -/
structure CosetCoordinates (c : CssData (Fin n) (Fin p) (Fin q)) (k r : ℕ) where
  /-- The binary map from the logical and uniform register to the physical register. -/
  forward : Matrix (Fin n) (Fin (k + r)) (ZMod 2)
  /-- A left inverse used to reset the input registers coherently. -/
  backward : Matrix (Fin (k + r)) (Fin n) (ZMod 2)
  /-- The inverse recovers every input label. -/
  leftInverse : backward * forward = 1
  /-- Every forward label has zero Z-check parity. -/
  zKernel : c.hZ * forward = 0
  /-- Each X-check row is the image of a shift on the uniform register. -/
  xRows : ∀ i, ∃ u : Bits r, forward *ᵥ Fin.append (0 : Bits k) u = c.hX i

/-- Split a binary register into the logical and uniform registers. -/
private def splitRegister (k r : ℕ) : Bits (k + r) ≃ₗ[ZMod 2] Bits k × Bits r where
  toFun v := (fun i => v (Fin.castAdd r i), fun i => v (Fin.natAdd k i))
  invFun x := Fin.append x.1 x.2
  left_inv v := by
    funext i
    exact Fin.addCases (fun j => by simp) (fun j => by simp) i
  right_inv x := Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every CSS check pair admits binary coordinates for all its logical qubits.
Choose a complement to the X-row space inside the Z kernel, then extend the
inverse of the resulting injective coordinate map to the physical register. -/
theorem exists_cosetCoordinates (c : CssData (Fin n) (Fin p) (Fin q)) :
    Nonempty (CosetCoordinates c c.encodedQubits c.hX.rank) := by
  classical
  let _ : Field (ZMod 2) := @ZMod.instField 2 ⟨Nat.prime_two⟩
  let K := LinearMap.ker c.hZ.mulVecLin
  let R := LinearMap.range c.hXᵀ.mulVecLin
  have horth : c.hZ * c.hXᵀ = 0 := by
    simpa using congrArg Matrix.transpose c.hcompat
  have hRK : R ≤ K := by
    rintro _ ⟨v, rfl⟩
    change c.hZ *ᵥ (c.hXᵀ *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, horth, Matrix.zero_mulVec]
  let U := R.comap K.subtype
  obtain ⟨L, hUL⟩ := U.exists_isCompl
  have hu : Module.finrank (ZMod 2) U = c.hX.rank := by
    rw [show Module.finrank (ZMod 2) U = c.hXᵀ.rank from
      (Submodule.comapSubtypeEquivOfLe hRK).finrank_eq, Matrix.rank_transpose]
  have hk : Module.finrank (ZMod 2) K + c.hZ.rank = n := by
    have hnull := c.hZ.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull
    change c.hZ.rank + Module.finrank (ZMod 2) K = n at hnull
    rw [Nat.add_comm, hnull]
  have hl : Module.finrank (ZMod 2) L = c.encodedQubits := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hUL
    rw [hu] at hsum
    simp only [CssData.encodedQubits, Fintype.card_fin]
    omega
  let _ : Module.Free (ZMod 2) L := Module.Free.of_divisionRing (ZMod 2) L
  let _ : Module.Free (ZMod 2) U := Module.Free.of_divisionRing (ZMod 2) U
  let eL := (Module.finBasisOfFinrankEq (R := ZMod 2) (M := L) hl).equivFun.symm
  let eU := (Module.finBasisOfFinrankEq (R := ZMod 2) (M := U) hu).equivFun.symm
  let e := (splitRegister c.encodedQubits c.hX.rank).trans
    ((eL.prodCongr eU).trans (L.prodEquivOfIsCompl U hUL.symm))
  let f := K.subtype.comp e.toLinearMap
  have hf : Function.Injective f := K.subtype_injective.comp e.injective
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨⟨LinearMap.toMatrix' f, LinearMap.toMatrix' g, ?_, ?_, ?_⟩⟩
  · apply Matrix.toLin'.injective
    simpa only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one] using hg
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', map_zero]
    apply LinearMap.ext
    intro v
    change c.hZ.mulVecLin (e v).val = 0
    exact (e v).property
  · intro i
    have hr : c.hX i ∈ R := by
      refine ⟨Pi.single i 1, ?_⟩
      change c.hXᵀ *ᵥ Pi.single i 1 = c.hX i
      rw [Matrix.mulVec_single_one]
      rfl
    let x : K := ⟨c.hX i, hRK hr⟩
    let u : U := ⟨x, hr⟩
    refine ⟨eU.symm u, ?_⟩
    rw [LinearMap.toMatrix'_mulVec]
    change ((L.prodEquivOfIsCompl U hUL.symm)
      ((eL.prodCongr eU) ((splitRegister _ _) (Fin.append 0 (eU.symm u)))) : K).val = _
    have hs : (splitRegister c.encodedQubits c.hX.rank)
        (Fin.append 0 (eU.symm u)) = (0, eU.symm u) := by
      change (splitRegister c.encodedQubits c.hX.rank)
        ((splitRegister c.encodedQubits c.hX.rank).symm (0, eU.symm u)) = _
      exact (splitRegister c.encodedQubits c.hX.rank).apply_symm_apply _
    rw [hs]
    simp [u, x]

/-- The physical label of a logical string and a uniform-register string. -/
def cosetLabel {c : CssData (Fin n) (Fin p) (Fin q)} (d : CosetCoordinates c k r)
    (x : Bits k × Bits r) : Bits n :=
  d.forward *ᵥ Fin.append x.1 x.2

/-- Distinct pairs of input labels have distinct physical labels. -/
theorem cosetLabel_injective {c : CssData (Fin n) (Fin p) (Fin q)}
    (d : CosetCoordinates c k r) : Function.Injective (cosetLabel d) := by
  intro a b h
  have h' := congrArg (d.backward *ᵥ ·) h
  simp only [cosetLabel, Matrix.mulVec_mulVec, d.leftInverse, Matrix.one_mulVec] at h'
  exact Prod.ext
    (funext fun i => by simpa using congrFun h' (Fin.castAdd r i))
    (funext fun i => by simpa using congrFun h' (Fin.natAdd k i))

/-- Execute the forward CNOT sweep into a blank output, followed by the inverse sweep
from the output into the input registers. Both input registers are reset on every basis label. -/
theorem cosetEncoder_run {c : CssData (Fin n) (Fin p) (Fin q)}
    (d : CosetCoordinates c k r) (x : Bits k × Bits r) :
    parityRun (checkWord d.backward)
      (parityRun (checkWord d.forward) (Fin.append x.1 x.2, 0)).swap = (cosetLabel d x, 0) := by
  simp [parity_run, circuitCheck_checkWord, cosetLabel, Matrix.mulVec_mulVec,
    d.leftInverse, binary_add_self]

/-- The two CNOT sweeps cost at most twice the size of the rectangular binary map. -/
theorem cosetEncoder_cnot_le {c : CssData (Fin n) (Fin p) (Fin q)}
    (d : CosetCoordinates c k r) :
    (checkWord d.forward).length + (checkWord d.backward).length ≤ 2 * n * (k + r) := by
  have h {s t : ℕ} (A : Matrix (Fin s) (Fin t) (ZMod 2)) :
      (checkWord A).length ≤ s * t := by
    rw [length_checkWord]
    calc
      _ ≤ ∑ _ : Fin s, t := Finset.sum_le_sum fun j _ => by
        simpa [bitWeight] using
          (Finset.card_filter_le (s := (Finset.univ : Finset (Fin t))) (p := fun i => A j i ≠ 0))
      _ = s * t := by simp
  calc
    _ ≤ n * (k + r) + (k + r) * n := Nat.add_le_add (h _) (h _)
    _ = _ := by rw [mul_comm (k + r) n, two_mul, add_mul]

/-- The normalized common amplitude of the uniform register. -/
noncomputable def uniformAmplitude (r : ℕ) : ℂ :=
  ((Real.sqrt (Fintype.card (Bits r)))⁻¹ : ℝ)

/-- The uniform preparation has squared Euclidean norm one. -/
theorem uniformAmplitude_norm (r : ℕ) :
    (Fintype.card (Bits r) : ℂ) * (star (uniformAmplitude r) * uniformAmplitude r) = 1 := by
  have h : (0 : ℝ) < (Fintype.card (Bits r) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Bits r))
  have hs := Real.sq_sqrt h.le
  simp only [uniformAmplitude, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_eq_one]
  field_simp [ne_of_gt (Real.sqrt_pos.2 h)]
  nlinarith

/-- Applying the transversal Hadamards to zero prepares exactly the uniform amplitudes
used by the encoder. -/
theorem basisHad_zero_column (z : Bits r) : basisHad r z 0 = uniformAmplitude r := by
  have hzero : regVecEquiv.symm (0 : Bits r) = ZeroStr r := by
    ext i
    rfl
  change HadamardN r (regVecEquiv.symm z) (regVecEquiv.symm 0) = _
  rw [hzero, hadamardN_apply_zero_right, uniformAmplitude]
  have hs (s : ℕ) : Real.sqrt ((2 : ℝ) ^ s) = Real.sqrt 2 ^ s := by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  simp [ZMod.card, Nat.cast_pow, hs, inv_pow]

/-- The Hadamard layer and both CNOT sweeps together cost at most this many gates.
All blank registers are computational zero inputs and no measurement is used. -/
theorem cosetEncoder_gate_le {c : CssData (Fin n) (Fin p) (Fin q)}
    (d : CosetCoordinates c k r) :
    r + (checkWord d.forward).length + (checkWord d.backward).length ≤ r + 2 * n * (k + r) := by
  rw [add_assoc]
  exact Nat.add_le_add_left (cosetEncoder_cnot_le d) r

/-- The coherent encoder column sums the equally weighted basis labels after the two sweeps. -/
noncomputable def cosetColumn {c : CssData (Fin n) (Fin p) (Fin q)} (d : CosetCoordinates c k r)
    (x : Bits k) (y : Bits n) : ℂ :=
  ∑ z : Bits r, if y = cosetLabel d (x, z) then uniformAmplitude r else 0

/-- Linear extension of the two executed CNOT sweeps after the Hadamard layer
gives the encoder column, with the input registers returned to zero. -/
theorem cosetColumn_eq_circuit {c : CssData (Fin n) (Fin p) (Fin q)}
    (d : CosetCoordinates c k r) (x : Bits k) (y : Bits n) :
    cosetColumn d x y = ∑ z : Bits r,
      if (y, 0) = parityRun (checkWord d.backward)
        (parityRun (checkWord d.forward) (Fin.append x z, 0)).swap
      then basisHad r z 0 else 0 := by
  unfold cosetColumn
  apply Finset.sum_congr rfl
  intro z _
  rw [cosetEncoder_run d (x, z), basisHad_zero_column]
  simp

/-- Each column has the same amplitude on its entire coset and vanishes elsewhere. -/
theorem cosetColumn_apply {c : CssData (Fin n) (Fin p) (Fin q)}
    (d : CosetCoordinates c k r) (x : Bits k) (y : Bits n) :
    cosetColumn d x y = if ∃ z, y = cosetLabel d (x, z) then uniformAmplitude r else 0 := by
  classical
  by_cases h : ∃ z, y = cosetLabel d (x, z)
  · obtain ⟨z, hz⟩ := h
    rw [ite_eq_left ⟨z, hz⟩, cosetColumn, Finset.sum_eq_single z, ite_eq_left hz]
    · intro w _ hw
      refine ite_eq_right fun h' => hw ?_
      exact congrArg Prod.snd (cosetLabel_injective d (h'.symm.trans hz))
    · simp
  · rw [ite_eq_right h, cosetColumn]
    exact Finset.sum_eq_zero fun z _ => ite_eq_right (fun hz => h ⟨z, hz⟩)

/-- The coset columns land in the joint fixed space of all CSS checks. -/
theorem cosetColumn_mem_codespace {c : CssData (Fin n) (Fin p) (Fin q)}
    (d : CosetCoordinates c k r) (x : Bits k) : cosetColumn d x ∈ cssCodespace c := by
  classical
  rw [mem_cssCodespace_iff']
  constructor
  · intro i
    obtain ⟨a, ha⟩ := d.xRows i
    have shift (u : Bits r) :
        cosetLabel d (x, u + a) = cosetLabel d (x, u) + c.hX i := by
      rw [cosetLabel, show Fin.append x (u + a) = Fin.append x u + Fin.append (0 : Bits k) a by
        ext j
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp,
        Matrix.mulVec_add, ha]
      rfl
    ext y
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (y + c.hX i)]
    · have hy : y = y + c.hX i + c.hX i := by rw [add_assoc, binary_add_self, add_zero]
      have hcosets : (∃ z, y + c.hX i = cosetLabel d (x, z)) ↔
          ∃ z, y = cosetLabel d (x, z) := by
        constructor
        · rintro ⟨u, hu⟩
          exact ⟨u + a, by rw [shift, ← hu, add_assoc, binary_add_self, add_zero]⟩
        · rintro ⟨u, hu⟩
          exact ⟨u + a, by rw [shift, ← hu]⟩
      simp only [cssPauliX, Matrix.of_apply, ite_eq_left hy, one_mul, cosetColumn_apply, hcosets]
    · intro z _ hz
      have hne : y ≠ z + c.hX i := by
        intro h
        apply hz
        rw [h, add_assoc, binary_add_self, add_zero]
      simp [cssPauliX, hne]
    · simp
  · intro j
    ext y
    rw [cssPauliZ, Matrix.mulVec_diagonal, cosetColumn_apply]
    split_ifs with h
    · obtain ⟨z, rfl⟩ := h
      have hzero : c.hZ *ᵥ cosetLabel d (x, z) = 0 := by
        rw [cosetLabel, Matrix.mulVec_mulVec, d.zKernel, Matrix.zero_mulVec]
      have hj : bitDot (c.hZ j) (cosetLabel d (x, z)) = 0 := congrFun hzero j
      simp [hj, phaseOfBit]
    · simp

/-- The input logical labels index orthonormal columns in the physical Euclidean space. -/
theorem cosetColumn_orthonormal {c : CssData (Fin n) (Fin p) (Fin q)}
    (d : CosetCoordinates c k r) (x x' : Bits k) :
    coeffInner (cosetColumn d x) (cosetColumn d x') = if x = x' then 1 else 0 := by
  classical
  rw [coeffInner]
  by_cases h : x = x'
  · subst x'
    have hsub : Finset.univ.image (fun z : Bits r => cosetLabel d (x, z)) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [ite_eq_left rfl, ← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ hab =>
        congrArg Prod.snd (cosetLabel_injective d hab))]
      calc
        _ = ∑ _ : Bits r, star (uniformAmplitude r) * uniformAmplitude r := by
          apply Finset.sum_congr rfl
          intro z _
          rw [cosetColumn_apply, ite_eq_left ⟨z, rfl⟩]
        _ = 1 := by
          simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            using uniformAmplitude_norm r
    · intro y _ hy
      have hn : ¬ ∃ z, y = cosetLabel d (x, z) := by
        rintro ⟨z, rfl⟩
        exact hy (Finset.mem_image_of_mem _ (Finset.mem_univ z))
      simp [cosetColumn_apply, hn]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : ∃ z, y = cosetLabel d (x, z)
    · obtain ⟨z, hz⟩ := hy
      have hy' : ¬ ∃ w, y = cosetLabel d (x', w) := by
        rintro ⟨w, hw⟩
        exact h (congrArg Prod.fst (cosetLabel_injective d (hz.symm.trans hw)))
      simp [cosetColumn_apply, hy']
    · simp [cosetColumn_apply, hy]

/-- At the CSS logical dimension the orthonormal coset columns span the entire codespace. -/
@[no_expose] noncomputable def cosetEncoding {c : CssData (Fin n) (Fin p) (Fin q)}
    (d : CosetCoordinates c c.encodedQubits r) : CssEncoding c c.encodedQubits where
  enc := cosetColumn d
  mem_codespace := cosetColumn_mem_codespace d
  orthonormal := cosetColumn_orthonormal d
  spans := by
    classical
    let L := (WithLp.linearEquiv 2 ℂ (Bits n → ℂ)).symm
    have ho : Orthonormal ℂ (fun x => L (cosetColumn d x)) := by
      rw [orthonormal_iff_ite]
      intro i j
      change (∑ a, cosetColumn d j a * star (cosetColumn d i a)) = _
      simpa only [coeffInner, mul_comm] using cosetColumn_orthonormal d i j
    have hi : LinearIndependent ℂ (cosetColumn d) := by
      simpa [Function.comp_def, L] using ho.linearIndependent.map' L.symm.toLinearMap
        (LinearMap.ker_eq_bot.mpr L.symm.injective)
    have hle : Submodule.span ℂ (Set.range (cosetColumn d)) ≤ cssCodespace c := by
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact cosetColumn_mem_codespace d x
    have heq := Submodule.eq_of_le_of_finrank_le hle (by
      rw [finrank_span_eq_card hi, cssCodespace_finrank]
      simp)
    intro v hv
    rwa [heq]

/-- The matrix acting coherently on a logical register in the chosen finite indexing. -/
noncomputable def cosetEncodingMatrix {c : CssData (Fin n) (Fin p) (Fin q)} {l : ℕ}
    (d : CosetCoordinates c k r) (e : Fin l ≃ Bits k) : Matrix (Bits n) (Fin l) ℂ :=
  fun x j => cosetColumn d (e j) x

/-- The coherent encoding matrix is an isometry in the finite channel interface. -/
theorem cosetEncodingMatrix_isometry {c : CssData (Fin n) (Fin p) (Fin q)} {l : ℕ}
    (d : CosetCoordinates c k r) (e : Fin l ≃ Bits k) :
    (cssEmbedding (cosetEncodingMatrix d e))ᴴ * cssEmbedding (cosetEncodingMatrix d e) = 1 := by
  let V := cosetEncodingMatrix d e
  have hGram : Vᴴ * V = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    change coeffInner (cosetColumn d (e i)) (cosetColumn d (e j)) = _
    simp [cosetColumn_orthonormal, Matrix.one_apply]
  let a := dataIndex n
  let b := Equiv.refl (Fin l)
  have htranspose : (Matrix.reindexLinearEquiv ℂ ℂ a b V)ᴴ =
      Matrix.reindexLinearEquiv ℂ ℂ b a Vᴴ := Matrix.conjTranspose_reindex a b V
  change (Matrix.reindexLinearEquiv ℂ ℂ a b V)ᴴ * Matrix.reindexLinearEquiv ℂ ℂ a b V = 1
  rw [htranspose, Matrix.reindexLinearEquiv_mul, hGram, Matrix.reindexLinearEquiv_one]

end Qatlib.Concepts.CodingDecoding.CssRecovery
