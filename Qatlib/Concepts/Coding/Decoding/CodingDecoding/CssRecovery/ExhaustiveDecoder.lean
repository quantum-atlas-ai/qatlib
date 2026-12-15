/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Coding.Decoding.CodingDecoding.CssRecovery.CheckWords
public import Qatlib.Concepts.Coding.Codes.ErrorCorrection.Recovery.CssNoise
import Mathlib.Data.List.MinMax
import Mathlib.Tactic.Ring

/-!
# Executable minimum-weight CSS decoding

The decoder exhaustively scans the binary Pauli labels and minimizes joint
support among labels satisfying both parity checks. Its cost counts candidate
visits in a direct scan. Exact recovery applies to the span of bounded-weight
Paulis on encoded inputs with any finite reference.
-/

@[expose] public section

namespace Qatlib.Concepts.CodingDecoding.CssRecovery

open Qatlib.Concepts.CodingDecoding.CssRecovery
open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.ErrorCorrection.Recovery
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Foundations.PureStateMath
open scoped Matrix

variable {n p q : ℕ}

/-- Enumerate all phase-free Pauli strings, branching over I, X, Z and XZ at each wire. -/
def pauliCandidates : (n : ℕ) → List (PauliLabel (Fin n))
  | 0 => [0]
  | n + 1 => (pauliCandidates n).flatMap fun e =>
      [(Fin.cons 0 e.1, Fin.cons 0 e.2), (Fin.cons 1 e.1, Fin.cons 0 e.2),
        (Fin.cons 0 e.1, Fin.cons 1 e.2), (Fin.cons 1 e.1, Fin.cons 1 e.2)]

/-- The exhaustive enumeration visits every phase-free Pauli. -/
theorem mem_pauliCandidates (e : PauliLabel (Fin n)) : e ∈ pauliCandidates n := by
  induction n with
  | zero =>
    have : e = 0 := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    simp [this, pauliCandidates]
  | succ n ih =>
    rw [pauliCandidates, List.mem_flatMap]
    refine ⟨(Fin.tail e.1, Fin.tail e.2), ih _, ?_⟩
    have hb : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have he : (Fin.cons (e.1 0) (Fin.tail e.1), Fin.cons (e.2 0) (Fin.tail e.2)) = e :=
      Prod.ext (Fin.cons_self_tail e.1) (Fin.cons_self_tail e.2)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hb (e.1 0) with hx | hx <;> rcases hb (e.2 0) with hz | hz <;> rw [hx, hz] at he
    · exact Or.inl he.symm
    · exact Or.inr (Or.inr (Or.inl he.symm))
    · exact Or.inr (Or.inl he.symm)
    · exact Or.inr (Or.inr (Or.inr he.symm))

/-- The enumeration visits exactly four possibilities per qubit. -/
theorem length_pauliCandidates (n : ℕ) : (pauliCandidates n).length = 4 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pauliCandidates, List.length_flatMap, pow_succ, ← ih]
    induction pauliCandidates n with
    | nil => rfl
    | cons e es _ => simp [Nat.add_mul, Nat.add_comm]

/-- Find a lightest syndrome-compatible candidate, returning zero for an unreachable syndrome. -/
def exhaustiveCorrection (c : CssData (Fin n) (Fin p) (Fin q)) (η : Bits p × Bits q) :
    PauliLabel (Fin n) :=
  (((pauliCandidates n).filter fun e => pauliSyndrome c e == η).argmin
    fun e => pauliWeight e.1 e.2).getD 0

/-- The finite scan computes a compatible correction of no greater weight than any witness. -/
theorem exhaustiveCorrection_spec (c : CssData (Fin n) (Fin p) (Fin q))
    (e : PauliLabel (Fin n)) :
    let r := exhaustiveCorrection c (pauliSyndrome c e)
    pauliSyndrome c r = pauliSyndrome c e ∧ pauliWeight r.1 r.2 ≤ pauliWeight e.1 e.2 := by
  let L := (pauliCandidates n).filter fun a => pauliSyndrome c a == pauliSyndrome c e
  let w : PauliLabel (Fin n) → ℕ := fun a => pauliWeight a.1 a.2
  have he : e ∈ L := by simp [L, mem_pauliCandidates]
  cases h : L.argmin w with
  | none =>
    rw [List.argmin_eq_none] at h
    simp [h] at he
  | some b =>
    change pauliSyndrome c ((L.argmin w).getD 0) = pauliSyndrome c e ∧
      w ((L.argmin w).getD 0) ≤ w e
    rw [h]
    have hmem : b ∈ L.argmin w := by simp [h]
    have hm := List.argmin_mem hmem
    exact ⟨by simpa [L] using (List.mem_filter.mp hm).2,
      List.le_of_mem_argmin he hmem⟩

/-- Use the finite scan as a recovery program, charging one candidate visit per label. -/
def exhaustiveProgram (c : CssData (Fin n) (Fin p) (Fin q)) : RecoveryProgram c where
  corr := exhaustiveCorrection c
  decodeTime := fun _ => (pauliCandidates n).length

/-- The scan's candidate-visit bound is independent of the measured syndrome. -/
theorem exhaustiveProgram_visits (c : CssData (Fin n) (Fin p) (Fin q)) (η : Bits p × Bits q) :
    (exhaustiveProgram c).decodeTime η = 4 ^ n :=
  length_pauliCandidates n

/-- Work of the direct scan in a dense unit-cost model. A visit charges a row dot
product and a syndrome comparison for each check. The minimum scan charges up to
two weight evaluations and one comparison for each compatible candidate. -/
def exhaustiveScanWork (c : CssData (Fin n) (Fin p) (Fin q)) (η : Bits p × Bits q) : ℕ :=
  let candidates := pauliCandidates n
  candidates.length * (1 + (p + q) * (2 * n + 1)) +
    (candidates.filter fun e => pauliSyndrome c e == η).length * (1 + 2 * (3 * n))

/-- The dense scan uses at most the same fixed amount of work per candidate for
every syndrome. This count starts with the enumerated candidates and charges
binary arithmetic and natural-number counters at unit cost. -/
theorem exhaustiveScanWork_le (c : CssData (Fin n) (Fin p) (Fin q))
    (η : Bits p × Bits q) :
    exhaustiveScanWork c η ≤ 4 ^ n * (2 + (p + q) * (2 * n + 1) + 6 * n) := by
  unfold exhaustiveScanWork
  have h := List.length_filter_le (p := fun e => pauliSyndrome c e == η) (pauliCandidates n)
  calc
    _ ≤ (pauliCandidates n).length * (1 + (p + q) * (2 * n + 1)) +
        (pauliCandidates n).length * (1 + 2 * (3 * n)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
    _ = _ := by rw [length_pauliCandidates]; ring

/-- At distance at least `2t + 1`, the actual finite scan leaves only stabilizer residuals. -/
theorem exhaustiveProgram_corrects (c : CssData (Fin n) (Fin p) (Fin q)) (t : ℕ)
    (hd : ((2 * t + 1 : ℕ) : ℕ∞) ≤ cssDistance c) : CorrectsUpTo (exhaustiveProgram c) t := by
  intro e he
  obtain ⟨hs, hw⟩ := exhaustiveCorrection_spec c e
  let r := exhaustiveCorrection c (pauliSyndrome c e)
  change pauliWeight r.1 r.2 ≤ pauliWeight e.1 e.2 at hw
  have hx := congrArg Prod.fst hs
  have hz := congrArg Prod.snd hs
  apply isStabilizerLabel_of_syndrome_zero c t
  · change (c.hX *ᵥ (e.2 + r.2), c.hZ *ᵥ (e.1 + r.1)) = (0, 0)
    change c.hX *ᵥ r.2 = c.hX *ᵥ e.2 at hx
    change c.hZ *ᵥ r.1 = c.hZ *ᵥ e.1 at hz
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hx, hz, binary_add_self, binary_add_self]
  · change pauliWeight (e.1 + r.1) (e.2 + r.2) ≤ 2 * t
    simpa only [two_mul] using
      (pauliWeight_add_le e.1 r.1 e.2 r.2).trans (Nat.add_le_add he (hw.trans he))
  · exact hd

/-- The recovery map executes compiled extraction, conjugates by the selected Pauli, and
forgets the measured label. -/
@[no_expose] noncomputable def compiledRecovery (c : CssData (Fin n) (Fin p) (Fin q)) :
    Operator (Fintype.card (Bits n)) →ₗ[ℂ] Operator (Fintype.card (Bits n)) :=
  ∑ η, (conjBranch (cssIndexed (exhaustiveCorrection c η))).comp
    ((compiledExtraction c).branch η)

/-- Compiled recovery realizes the complete CSS Kraus family for the executable decoder. -/
theorem compiledRecovery_eq_krausMap (c : CssData (Fin n) (Fin p) (Fin q)) :
    compiledRecovery c = krausMap (cssKraus c (exhaustiveProgram c)) := by
  rw [compiledRecovery, krausMap]
  apply Fintype.sum_equiv (Fintype.equivFin (Bits p × Bits q))
  intro η
  rw [compiledExtraction_branch, conjBranch_comp]
  change conjBranch (_ * _) =
    conjBranch (Matrix.reindexAlgEquiv ℂ ℂ (dataIndex n)
      (cssBranch c (exhaustiveProgram c) ((Fintype.equivFin (Bits p × Bits q)).symm
        (Fintype.equivFin (Bits p × Bits q) η))))
  rw [Equiv.symm_apply_apply, cssBranch, map_mul]
  rfl

/-- The compiled recovery is completely positive and trace preserving on every input. -/
theorem compiledRecovery_is_channel (c : CssData (Fin n) (Fin p) (Fin q)) :
    ∃ C : QuantumChannel (Fintype.card (Bits n)) (Fintype.card (Bits n)),
      C.map = compiledRecovery c :=
  ⟨krausChannel (cssKraus c (exhaustiveProgram c)) (cssKraus_comp c _),
    (compiledRecovery_eq_krausMap c).symm⟩

/-- Compiled recovery restores every encoded operator jointly with any finite reference
against trace-preserving noise in the span of Pauli errors of weight at most `t`. -/
theorem compiledRecovery_corrects_reference {l k ref : ℕ}
    (c : CssData (Fin n) (Fin p) (Fin q)) (t : ℕ)
    (hd : ((2 * t + 1 : ℕ) : ℕ∞) ≤ cssDistance c)
    (V : Matrix (Bits n) (Fin l) ℂ) (hV : ∀ j, (fun i => V i j) ∈ cssCodespace c)
    (hIso : (cssEmbedding V)ᴴ * cssEmbedding V = 1)
    (K : Fin k → Operator (Fintype.card (Bits n))) (hK : KrausComplete K)
    (hspan : ∀ i, K i ∈ Submodule.span ℂ
      {A | ∃ e : PauliLabel (Fin n), pauliWeight e.1 e.2 ≤ t ∧ A = cssIndexed e})
    (A : Matrix (Fin l × Fin ref) (Fin l × Fin ref) ℂ) :
    tensorLeft (compiledRecovery c)
      (tensorLeft (krausMap K) (tensorLeft (conjBranch (cssEmbedding V)) A)) =
        tensorLeft (conjBranch (cssEmbedding V)) A := by
  rw [compiledRecovery_eq_krausMap]
  exact css_ref c _ t (exhaustiveProgram_corrects c t hd) V hV hIso K hK hspan A

/-- Applying the reindexed operator of a Pauli and then its adjoint preserves the norm. -/
theorem cssIndexed_star_mul_self (e : PauliLabel (Fin n)) :
    (cssIndexed e)ᴴ * cssIndexed e = 1 := by
  change (Matrix.reindexAlgEquiv ℂ ℂ (dataIndex n) (cssError e))ᴴ *
    Matrix.reindexAlgEquiv ℂ ℂ (dataIndex n) (cssError e) = 1
  rw [show (Matrix.reindexAlgEquiv ℂ ℂ (dataIndex n) (cssError e))ᴴ =
      Matrix.reindexAlgEquiv ℂ ℂ (dataIndex n) (cssError e)ᴴ from
    Matrix.conjTranspose_reindex _ _ _,
    ← map_mul, ← map_one (Matrix.reindexAlgEquiv ℂ ℂ (dataIndex n))]
  congr 1
  rw [cssError, Matrix.conjTranspose_mul, (cssPauliX_isHermitian e.1).eq,
    (cssPauliZ_isHermitian e.2).eq, Matrix.mul_assoc, ← Matrix.mul_assoc (cssPauliX e.1),
    cssPauliX_self_mul, Matrix.one_mul, cssPauliZ_self_mul]

/-- Every bounded-weight Pauli is corrected on the whole joint data-reference operator. -/
theorem compiledRecovery_corrects_pauli {l ref : ℕ}
    (c : CssData (Fin n) (Fin p) (Fin q)) (t : ℕ)
    (hd : ((2 * t + 1 : ℕ) : ℕ∞) ≤ cssDistance c)
    (V : Matrix (Bits n) (Fin l) ℂ) (hV : ∀ j, (fun i => V i j) ∈ cssCodespace c)
    (hIso : (cssEmbedding V)ᴴ * cssEmbedding V = 1)
    (e : PauliLabel (Fin n)) (he : pauliWeight e.1 e.2 ≤ t)
    (A : Matrix (Fin l × Fin ref) (Fin l × Fin ref) ℂ) :
    tensorLeft (compiledRecovery c)
      (tensorLeft (conjBranch (cssIndexed e)) (tensorLeft (conjBranch (cssEmbedding V)) A)) =
        tensorLeft (conjBranch (cssEmbedding V)) A := by
  let K : Fin 1 → Operator (Fintype.card (Bits n)) := fun _ => cssIndexed e
  have hK : KrausComplete K := by
    simpa [KrausComplete, K] using cssIndexed_star_mul_self e
  have hspan (i : Fin 1) : K i ∈ Submodule.span ℂ
      {A | ∃ f : PauliLabel (Fin n), pauliWeight f.1 f.2 ≤ t ∧ A = cssIndexed f} :=
    Submodule.subset_span ⟨e, he, rfl⟩
  simpa [krausMap, K] using compiledRecovery_corrects_reference c t hd V hV hIso K hK hspan A

/-- The recovery gate ledger counts actual extraction gates and one Pauli per nonidentity
wire. For a true syndrome of a weight-`t` error the correction adds at most `t` gates. -/
theorem recoveryGateCount_le (c : CssData (Fin n) (Fin p) (Fin q))
    (e : PauliLabel (Fin n)) (t : ℕ) (he : pauliWeight e.1 e.2 ≤ t) :
    extractionGateCount c + correctionGates (exhaustiveCorrection c (pauliSyndrome c e)) ≤
      extractionGateCount c + t :=
  Nat.add_le_add_left ((exhaustiveCorrection_spec c e).2.trans he) _

end Qatlib.Concepts.CodingDecoding.CssRecovery
