/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.SdpForm.Basic
import Qatlib.Concepts.Query.Oracles.OrderedOracle.TiSdpBridge.Theorem9SDPCharacterizationTransport
import Qatlib.Concepts.Query.Oracles.OrderedOracle.TiSdpBridge.LaurentCayleyTransport
import Mathlib.Tactic.Linarith

/-!
# Source endpoint constraints for exact ordered search

For the translation-invariant exact query model of [ChildsLandahlParrilo2007],
Theorems 1 and 3, this module connects the symmetric integer coefficient sequence and
the prescribed terminal Gram matrix `I/N` to the normalized library program.
The statements are uniform in the query count and database size.
-/

@[expose] public section

namespace Qatlib.Papers.OrderedSearch06.SdpForm

open Matrix
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Papers.OrderedSearch06.LaurentDefs
open Qatlib.Papers.OrderedSearch06.SdpForm
open scoped ComplexOrder

/-- Real, symmetric integer coefficients supported on the source Laurent window.
The zeroth coefficient is the unit-circle average used for normalization in Theorem 1. -/
def IntegerLaurentProgram (N k : ℕ) : Prop :=
  ∃ q : ℕ → ℤ → ℝ,
    (∀ t j, q t (-j) = q t j) ∧
    (∀ t j, N ≤ j.natAbs → q t j = 0) ∧
    (∀ j, q 0 j = (paperHermite N j).re) ∧
    (∀ j, q k j = if j = 0 then 1 else 0) ∧
    (∀ t ∈ Finset.Icc 0 k, q t 0 = 1) ∧
    (∀ t ∈ Finset.Icc 1 k, ∀ z : ℂ, z ^ N = (-1 : ℂ) ^ t →
      paperLaurent N (fun j => (q t j : ℂ)) z =
        paperLaurent N (fun j => (q (t - 1) j : ℂ)) z) ∧
    (∀ t ∈ Finset.Icc 0 k, PaperNonnegative N (fun j => (q t j : ℂ)))

/-- Extends the nonnegative-index coefficients by reflection and zero outside the degree bound. -/
def integerCoefficients {N : ℕ} (c : Fin N → ℝ) (j : ℤ) : ℝ :=
  if h : j.natAbs < N then c ⟨j.natAbs, h⟩ else 0

/-- Extension by reflection leaves the nonnegative coefficients unchanged. -/
private theorem integerCoefficients_nat {N : ℕ} (c : Fin N → ℝ) (i : Fin N) :
    integerCoefficients c (i.val : ℤ) = c i := by
  simp [integerCoefficients, i.isLt]

/-- Restriction to nonnegative indices and symmetric extension recover supported coefficients. -/
private theorem integerCoefficients_restrict {N : ℕ} (q : ℤ → ℝ)
    (hs : ∀ j, q (-j) = q j) (hb : ∀ j : ℤ, N ≤ j.natAbs → q j = 0) (j : ℤ) :
    integerCoefficients (fun i : Fin N => q (i.val : ℤ)) j = q j := by
  unfold integerCoefficients
  split
  · change q (j.natAbs : ℤ) = q j
    by_cases hj : 0 ≤ j
    · rw [show (j.natAbs : ℤ) = j by omega]
    · rw [show (j.natAbs : ℤ) = -j by omega, hs]
  · exact (hb j (by omega)).symm

/-- Real symmetric extension agrees with the library's complex Laurent coefficient. -/
private theorem ofReal_integerCoefficients {N : ℕ} (c : Fin N → ℝ) (j : ℤ) :
    (integerCoefficients c j : ℂ) = complexLaurentCoefficient (fun i => (c i : ℂ)) j := by
  unfold integerCoefficients complexLaurentCoefficient
  split_ifs <;> simp

/-- The integer-index representation and finite-vector representation have the same evaluation. -/
private theorem integer_eval {N : ℕ} (c : Fin N → ℝ) (z : ℂ) :
    paperLaurent N (fun j => (integerCoefficients c j : ℂ)) z = laurentEval c z := by
  simp only [ofReal_integerCoefficients, paperLaurent_coeff_eval, complexLaurentEval_ofReal]

/-- A nonnegative real symmetric Laurent evaluation is real on the unit circle. -/
private theorem integer_eval_im {N : ℕ} (c : Fin N → ℝ)
    (hn : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ (laurentEval c z).re)
    (z : ℂ) (hz : ‖z‖ = 1) : (laurentEval c z).im = 0 := by
  have hnonneg : complexLaurentNonnegative (fun i => (c i : ℂ)) := by
    constructor
    · rw [← ofReal_integerCoefficients, Complex.ofReal_im]
    · simpa only [complexLaurentEval_ofReal] using hn
  obtain ⟨A, hA, hc⟩ := (lemma1_laurentNonnegative_iff_psdGram N _).1 hnonneg
  rw [← complexLaurentEval_ofReal, complexLaurentEval_eq_matrixLaurent_of_genTrace _ _ hc]
  exact (matrixLaurent_real_nonneg_of_posSemidef A hA hz).1

/-- The finite Fejér coefficients extend to the Hermite coefficients at every integer. -/
private theorem integer_fejer {N : ℕ} (j : ℤ) :
    integerCoefficients (fejerCoeffs N) j = (paperHermite N j).re := by
  unfold integerCoefficients paperHermite
  by_cases hj : j.natAbs < N
  · have ha : |j| < (N : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hj
    rw [dite_eq_left hj, ite_eq_left ha]
    change fejerCoeffs N ⟨j.natAbs, hj⟩ =
      (((N : ℝ) - ((|j| : ℤ) : ℝ)) / (N : ℝ) : ℂ).re
    rw [fejerCoeffs, ← Int.natCast_natAbs, Int.cast_natCast]
    simp only [← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
  · have ha : ¬ |j| < (N : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hj
    rw [dite_eq_right hj, ite_eq_right ha, Complex.zero_re]

/-- The integer-index source program is equivalent to the normalized finite Laurent program. -/
theorem integer_laurent_iff_exact (N k : ℕ) [NeZero N] :
    IntegerLaurentProgram N k ↔ exactTIProgram N k := by
  constructor
  · rintro ⟨q, hs, hb, hstart, hend, hm, hmatch, hnn⟩
    let c (t : ℕ) (i : Fin N) := q t (i.val : ℤ)
    have he (t : ℕ) (z : ℂ) :
        paperLaurent N (fun j => (q t j : ℂ)) z = laurentEval (c t) z := by
      rw [← integer_eval]
      simp only [c, integerCoefficients_restrict _ (hs t) (hb t)]
    refine ⟨c, ?_, ?_, hm, ?_, ?_⟩
    · funext i
      simpa only [c, integerCoefficients_nat] using
        (hstart (i.val : ℤ)).trans (integer_fejer (N := N) (i.val : ℤ)).symm
    · refine ⟨by simpa [c] using hend 0, ?_⟩
      intro i hi
      have hne : (i.val : ℤ) ≠ 0 := by
        change 0 < i.val at hi
        omega
      change q k (i.val : ℤ) = 0
      rw [hend, ite_eq_right hne]
    · intro t ht z hz
      simpa only [he] using hmatch t ht z hz
    · intro t ht z hz
      simpa only [he] using (hnn t ht).2 z hz
  · rintro ⟨c, hstart, hend, hm, hmatch, hnn⟩
    refine ⟨fun t => integerCoefficients (c t), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t j
      simp [integerCoefficients]
    · intro t j hj
      exact dite_eq_right (not_lt.mpr hj)
    · intro j
      change integerCoefficients (c 0) j = _
      rw [hstart, integer_fejer]
    · intro j
      change integerCoefficients (c k) j = _
      by_cases hj : j = 0
      · subst j
        simpa using (integerCoefficients_nat (c k) (0 : Fin N)).trans hend.1
      · rw [ite_eq_right hj]
        unfold integerCoefficients
        split
        · apply hend.2
          change 0 < j.natAbs
          omega
        · rfl
    · intro t ht
      exact (integerCoefficients_nat (c t) (0 : Fin N)).trans (hm t ht)
    · intro t ht z hz
      simpa only [integer_eval] using hmatch t ht z hz
    · intro t ht
      constructor
      · intro z hz
        rw [integer_eval]
        exact integer_eval_im (c t) (hnn t ht) z hz
      · intro z hz
        rw [integer_eval]
        exact hnn t ht z hz

/-- The normalized identity and the constant Laurent polynomial have identical coefficients. -/
private theorem identity_trace {N : ℕ} [NeZero N] (j : ℤ) :
    genTrace ((N : ℂ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ)) j =
      if j = 0 then 1 else 0 := by
  classical
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, genTrace_diagonal]
  by_cases hj : j = 0
  · simp only [hj, ite_true, Pi.smul_apply, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast NeZero.ne N)
  · simp [hj]

/-- Taking generalized traces of a source SDP gives a real symmetric integer Laurent program. -/
private theorem paper_sdp_to_integer (N k : ℕ) [NeZero N] (h : PaperSDP N k) :
    IntegerLaurentProgram N k := by
  obtain ⟨Q, hps, hreal, hstart, htr, hend, hmatch⟩ := h
  have hQ0 : Q 0 = (N : ℂ)⁻¹ • Matrix.of (fun _ _ : Fin N => (1 : ℂ)) := by
    ext i j
    simpa using hstart i j
  have hre (t : ℕ) (j : ℤ) : ((genTrace (Q t) j).re : ℂ) = genTrace (Q t) j := by
    apply Complex.ext
    · simp
    · have h := genTrace_neg_of_isHermitian (Q t) (hps t).isHermitian j
      rw [genTrace_neg_eq_of_transpose_eq _ (hreal t).1] at h
      have him := congrArg Complex.im h
      change (genTrace (Q t) j).im = (starRingEnd ℂ (genTrace (Q t) j)).im at him
      rw [Complex.conj_im] at him
      rw [Complex.ofReal_im]
      linarith
  have he (t : ℕ) (z : ℂ) :
      paperLaurent N (fun j => ((genTrace (Q t) j).re : ℂ)) z = matrixLaurent (Q t) z := by
    simp only [paperLaurent, matrixLaurent, hre]
  refine ⟨fun t j => (genTrace (Q t) j).re, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t j
    change (genTrace (Q t) (-j)).re = _
    rw [genTrace_neg_eq_of_transpose_eq _ (hreal t).1]
  · intro t j hj
    change (genTrace (Q t) j).re = _
    rw [genTrace_eq_zero_of_natAbs_ge _ j hj, Complex.zero_re]
  · intro j
    change (genTrace (Q 0) j).re = _
    rw [hQ0, genTrace_onesDiv]
    unfold paperHermite
    split_ifs <;> simp
  · intro j
    change (genTrace (Q k) j).re = _
    rw [hend, identity_trace]
    split_ifs <;> simp
  · intro t ht
    change (genTrace (Q t) 0).re = _
    rw [genTrace_zero, htr t ht, Complex.one_re]
  · intro t ht z hz
    rw [he, he]
    apply (matrixLaurent_root_matching_iff (NeZero.pos N) t _ _).2 _ z hz
    refine ⟨?_, ?_⟩
    · rw [htr t (by simp only [Finset.mem_Icc] at ht ⊢; omega)]
      rw [htr (t - 1) (by simp only [Finset.mem_Icc] at ht ⊢; omega)]
    · intro j hj hjN
      exact hmatch t ht (j : ℤ) (by simp only [Finset.mem_Ioo]; exact_mod_cast And.intro hj hjN)
  · intro t _
    constructor
    · intro z hz
      rw [he]
      exact (matrixLaurent_real_nonneg_of_posSemidef _ (hps t) hz).1
    · intro z hz
      rw [he]
      exact (matrixLaurent_real_nonneg_of_posSemidef _ (hps t) hz).2

/-- A source Laurent witness yields real symmetric Gram matrices with the specified
initial and terminal matrices, including the case when both stages coincide. -/
private theorem integer_to_paper_sdp (N k : ℕ) [NeZero N] (h : IntegerLaurentProgram N k) :
    PaperSDP N k := by
  classical
  obtain ⟨q, hs, hb, hstart, hend, hm, hmatch, hnn⟩ := h
  let E : Matrix (Fin N) (Fin N) ℂ := (N : ℂ)⁻¹ • Matrix.of (fun _ _ => (1 : ℂ))
  let I : Matrix (Fin N) (Fin N) ℂ := (N : ℂ)⁻¹ • 1
  have hEapply (i j : Fin N) : E i j = (N : ℂ)⁻¹ := by simp [E]
  have hEps : E.PosSemidef := by
    have hE : E = gramOuter (tiDirichletVec N) := by
      ext i j
      rw [hEapply, tiDirichletVec_gram]
    rw [hE]
    exact gramOuter_posSemidef _
  have hI_diag : I = Matrix.diagonal (fun _ => (N : ℂ)⁻¹) := by
    ext i j
    by_cases hij : i = j <;> simp [I, hij]
  have hI_ps : I.PosSemidef := by
    rw [hI_diag, Matrix.posSemidef_diagonal_iff]
    intro i
    have h : 0 ≤ Complex.ofReal ((N : ℝ)⁻¹) :=
      Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg N))
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using h
  have hEreal : IsRealSymmetric E := by
    constructor
    · ext i j
      simp only [Matrix.transpose_apply, hEapply]
    · intro i j
      rw [hEapply]
      simp [Complex.inv_im]
  have hIreal : IsRealSymmetric I := by
    rw [hI_diag]
    constructor
    · simp
    · intro i j
      by_cases hij : i = j <;> simp [hij, Complex.inv_im]
  have hEcoef (j : ℤ) : genTrace E j = (q 0 j : ℂ) := by
    rw [hstart, show genTrace E j = paperHermite N j by
      unfold E paperHermite
      rw [genTrace_onesDiv]
      split_ifs <;> simp]
    unfold paperHermite
    split_ifs <;> simp
  have hIcoef (j : ℤ) : genTrace I j = (q k j : ℂ) := by
    rw [identity_trace, hend]
    split_ifs <;> simp
  have hzero (hk : k = 0) : E = I := by
    have hN : N = 1 := by
      by_contra hne
      have hNpos := NeZero.pos N
      have hNgt : 1 < N := by omega
      have hlast := hend 1
      rw [hk] at hlast
      have he := (hstart 1).symm.trans hlast
      have hlt : |(1 : ℤ)| < (N : ℤ) := by exact_mod_cast hNgt
      unfold paperHermite at he
      rw [ite_eq_left hlt] at he
      have hNr : (1 : ℝ) < N := by exact_mod_cast hNgt
      have he' : ((N : ℝ) - 1) / (N : ℝ) = 0 := by exact_mod_cast he
      exact (ne_of_gt (div_pos (sub_pos.mpr hNr) (by linarith))) he'
    ext i j
    have hij : i = j := Fin.ext (by omega)
    simp [hEapply, hI_diag, hij]
  have hex (t : ℕ) (ht : t ∈ Finset.Icc 0 k) :
      ∃ A : Matrix (Fin N) (Fin N) ℂ,
        A.PosSemidef ∧ IsRealSymmetric A ∧ ∀ j, genTrace A j = (q t j : ℂ) := by
    let c (i : Fin N) := q t (i.val : ℤ)
    have hc (j : ℤ) : complexLaurentCoefficient (fun i : Fin N => (c i : ℂ)) j = (q t j : ℂ) :=
      (ofReal_integerCoefficients c j).symm.trans
        (congrArg Complex.ofReal (integerCoefficients_restrict (q t) (hs t) (hb t) j))
    have hnonneg : complexLaurentNonnegative (fun i : Fin N => (c i : ℂ)) := by
      constructor
      · rw [hc, Complex.ofReal_im]
      · intro z hz
        simpa only [← paperLaurent_coeff_eval, hc] using (hnn t ht).2 z hz
    obtain ⟨A, hps, hr, hcoef⟩ := lemma2_real_symmetric_gram N _ hnonneg (by intro j; rw [hc, hc, hs])
    exact ⟨A, hps, hr, fun j => (hcoef j).trans (hc j)⟩
  let Q (t : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
    if t = 0 then E else if t = k then I else
      if ht : t ∈ Finset.Icc 0 k then Classical.choose (hex t ht) else 0
  have hproperties (t : ℕ) : (Q t).PosSemidef ∧ IsRealSymmetric (Q t) ∧
      (t ∈ Finset.Icc 0 k → ∀ j, genTrace (Q t) j = (q t j : ℂ)) := by
    by_cases ht0 : t = 0
    · subst t
      simp only [Q, ite_eq_left rfl]
      exact ⟨hEps, hEreal, fun _ => hEcoef⟩
    by_cases htk : t = k
    · subst t
      simp only [Q, ite_eq_right ht0]
      exact ⟨hI_ps, hIreal, fun _ => hIcoef⟩
    by_cases ht : t ∈ Finset.Icc 0 k
    · obtain ⟨hps, hreal, hc⟩ := Classical.choose_spec (hex t ht)
      simp only [Q, ite_eq_right ht0, ite_eq_right htk, dite_eq_left ht]
      exact ⟨hps, hreal, fun _ => hc⟩
    · simp only [Q, ite_eq_right ht0, ite_eq_right htk, dite_eq_right ht]
      exact ⟨Matrix.PosSemidef.zero, by simp [IsRealSymmetric], fun h => (ht h).elim⟩
  have he (t : ℕ) (ht : t ∈ Finset.Icc 0 k) (z : ℂ) :
      matrixLaurent (Q t) z = paperLaurent N (fun j => (q t j : ℂ)) z := by
    simp only [matrixLaurent, paperLaurent, (hproperties t).2.2 ht]
  refine ⟨Q, fun t => (hproperties t).1, fun t => (hproperties t).2.1, ?_, ?_, ?_, ?_⟩
  · intro i j
    simpa only [Q, ite_eq_left rfl] using hEapply i j
  · intro t ht
    rw [← genTrace_zero, (hproperties t).2.2 ht, hm t ht, Complex.ofReal_one]
  · by_cases hk : k = 0
    · simpa [Q, hk] using hzero hk
    · simp [Q, hk, I]
  · intro t ht j hj
    have ht' : t ∈ Finset.Icc 0 k := by simp only [Finset.mem_Icc] at ht ⊢; omega
    have hp : t - 1 ∈ Finset.Icc 0 k := by simp only [Finset.mem_Icc] at ht ⊢; omega
    have hroot (z : ℂ) (hz : z ^ N = (-1 : ℂ) ^ t) :
        matrixLaurent (Q t) z = matrixLaurent (Q (t - 1)) z := by
      rw [he t ht', he (t - 1) hp]
      exact hmatch t ht z hz
    have hm' := ((matrixLaurent_root_matching_iff (NeZero.pos N) t _ _).mp hroot).2
    simp only [Finset.mem_Ioo] at hj
    obtain ⟨hjpos, hjtop⟩ := hj
    have hcast : (j.toNat : ℤ) = j := by omega
    simpa only [hcast] using hm' j.toNat (by omega) (by omega)

/-- The source SDP, with real symmetric matrices and terminal matrix `I/N`, is feasible
exactly when its integer-index Laurent program exists. -/
theorem paper_sdp_iff_integer_laurent (N k : ℕ) [NeZero N] :
    PaperSDP N k ↔ IntegerLaurentProgram N k :=
  ⟨paper_sdp_to_integer N k, integer_to_paper_sdp N k⟩

/-- The specified terminal matrix and the library's zero-error terminal Gram constraint
give equivalent feasibility problems. -/
theorem paper_sdp_iff_exact_feasible (N k : ℕ) [NeZero N] :
    PaperSDP N k ↔ tiSDPFeasible N k 0 :=
  (paper_sdp_iff_integer_laurent N k).trans
    ((integer_laurent_iff_exact N k).trans (theorem3_laurentProgram_iff_sdp N k))

/-- Theorem 3 with the source's SDP endpoint, for exact translation-invariant query algorithms. -/
theorem invariant_algorithm_iff_paper_sdp (N k : ℕ) [NeZero N] :
    PaperInvariantAlgorithm N k ↔ PaperSDP N k :=
  (theorem1_algorithm_iff_laurentProgram N k).trans
    ((integer_laurent_iff_exact N k).symm.trans (paper_sdp_iff_integer_laurent N k).symm)

end Qatlib.Papers.OrderedSearch06.SdpForm
