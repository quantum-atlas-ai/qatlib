/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Access.BlockEncoding.Basic
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockReadout
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeCompression
public import Qatlib.Papers.AdiabEquiv04.MainResults.FullClockNorm

@[expose] public section

/-!
# Norm of the unpenalized three-local Hamiltonian

For [AharonovEtAl2007Adiabatic], printed pp. 17–19, remove the
weighted illegal-clock penalty from the physical three-local path.
Each moving term is a contractive masked bit flip. The remaining
Hamiltonian has norm at most n + 2L, and this bounds its cross terms
between the legal-clock space and its orthogonal complement.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace
open Qatlib.Papers.AdiabEquiv04.MainResults.Model
open Qatlib.Concepts.BlockEncoding.Encoding (unitary_norm_le_one)

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- A coordinate projection is contractive in the Euclidean operator norm. -/
private theorem projector_norm_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Prop) [DecidablePred P] : ‖basisProj P‖ ≤ 1 := by
  have he : basisProj P = diagonal (fun x => if P x then (1 : ℂ) else 0) := by
    ext x y
    by_cases h : x = y <;> simp [basisProj, h]
  rw [he, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro x
  split_ifs <;> norm_num

/-- The physical one-clock-bit propagation uses the masked clock permutation. -/
theorem source_forward_three_masked {n L : ℕ} (U : Matrix (CompBasis n) (CompBasis n) ℂ)
    (l : Fin L) :
    sourceForwardThree U l = maskedClockFlip l (fun c => c l = 1) (fun c => c l = 0) U := by
  classical
  ext x y
  rw [masked_clock_flip_entry l _ _ U (fun _ h => h) (fun _ h => h)]
  simp only [sourceForwardThree, localClockPairOp, clockPairOp, ClockSpectatorsAgree, ite_and]

/-- Each source three-local propagation block has norm at most four. -/
theorem source_prop_three_norm {n L : ℕ} (hL : 2 ≤ L) (l : Fin L) (g : TwoQubitGate n) :
    ‖(sourcePropThree hL (gateMatrix g) l).mat‖ ≤ 4 := by
  let P := basisProj (liftClock n L (prevPattern n L hL l))
  let Q := basisProj (liftClock n L (nextPattern n L hL l))
  let F := sourceForwardThree (gateMatrix g) l
  have hp : ‖P‖ ≤ 1 := projector_norm_le _
  have hq : ‖Q‖ ≤ 1 := projector_norm_le _
  have hf : ‖F‖ ≤ 1 := by
    dsimp only [F]
    rw [source_forward_three_masked]
    exact masked_clock_flip_norm_le _ _ _ _ (unitary_norm_le_one (gate_matrix_unitary g))
  have ha := norm_add_le P Q
  have hb := norm_sub_le (P + Q) F
  have hc := norm_sub_le (P + Q - F) Fᴴ
  rw [Matrix.l2_opNorm_conjTranspose] at hc
  change ‖P + Q - F - Fᴴ‖ ≤ 4
  linarith

/-- The unpenalized path in Lemma 3.17 has norm at most n + 2L. -/
theorem source_three_unpenalized_norm {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    ‖(sourcePathThree n L hL gates 0 s).mat‖ ≤ (n : ℝ) + 2 * L := by
  let S := ∑ l : Fin L, (sourcePropThree hL (gateMatrix (gates l)) l).mat
  let A := Hclockinit n L hL + Hinput n L hL
  let B := (1 / 2 : ℂ) • S + Hinput n L hL
  have hS : ‖S‖ ≤ 4 * (L : ℝ) := by
    calc
      _ ≤ ∑ l : Fin L, ‖(sourcePropThree hL (gateMatrix (gates l)) l).mat‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin L, (4 : ℝ) := Finset.sum_le_sum fun l _ => source_prop_three_norm hL l (gates l)
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have ht : ‖Hclockinit n L hL‖ ≤ 1 := projector_norm_le _
  have hi := input_penalty_norm_le n L hL
  have hA : ‖A‖ ≤ (n : ℝ) + 2 * L := by
    dsimp only [A]
    linarith [norm_add_le (Hclockinit n L hL) (Hinput n L hL), show (2 : ℝ) ≤ L by exact_mod_cast hL]
  have hhalf : ‖(1 / 2 : ℂ) • S‖ ≤ (2 : ℝ) * L := by
    rw [norm_smul]
    norm_num
    linarith
  have hB : ‖B‖ ≤ (n : ℝ) + 2 * L := by
    dsimp only [B]
    linarith [norm_add_le ((1 / 2 : ℂ) • S) (Hinput n L hL)]
  have path_eq : (sourcePathThree n L hL gates 0 s).mat = (↑(1 - s) : ℂ) • A + (s : ℂ) • B := by
    simp [sourcePathThree, Hinit3, sourceFinalThree, Hamiltonian.path, Hamiltonian.add,
      Hamiltonian.realSmul, Jclock, A, B, S]
  rw [path_eq]
  calc
    _ ≤ (1 - s) * ‖A‖ + s * ‖B‖ := by
      simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs₀,
        abs_of_nonneg (sub_nonneg.mpr hs₁)] using norm_add_le ((↑(1 - s) : ℂ) • A) ((s : ℂ) • B)
    _ ≤ (1 - s) * ((n : ℝ) + 2 * L) + s * ((n : ℝ) + 2 * L) :=
      add_le_add (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hs₁))
        (mul_le_mul_of_nonneg_left hB hs₀)
    _ = _ := by ring

/-- Equality of the physical matrices identifies the Hamiltonians. -/
private theorem hamiltonian_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Hamiltonian ι) (h : A.mat = B.mat) : A = B := by
  cases A
  cases B
  simp_all

/-- The exact physical path splits into the unpenalized path and the illegal-clock penalty. -/
theorem source_three_add_penalty {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (J s : ℝ) :
    (sourcePathThree n L hL gates 0 s).add (Jclock n L hL J) = sourcePathThree n L hL gates J s := by
  apply hamiltonian_eq
  ext x y
  simp only [sourcePathThree, Hinit3, sourceFinalThree, Hamiltonian.path, Hamiltonian.add,
    Hamiltonian.realSmul, Jclock, Matrix.add_apply, Matrix.smul_apply,
    Complex.ofReal_zero, zero_smul, add_zero, Complex.real_smul, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_one]
  ring

/-- The Euclidean operator norm bounds all absolute real matrix elements of a bilinear form. -/
theorem absolute_rayleigh_cross_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (x y : Vector ι) :
    |((star x) ⬝ᵥ (A *ᵥ y)).re| ≤ ‖A‖ * Real.sqrt (normSq x) * Real.sqrt (normSq y) := by
  let u : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 y
  let z : EuclideanSpace ℂ ι := WithLp.toLp 2 (A *ᵥ y)
  have hm : ‖z‖ ≤ ‖A‖ * ‖v‖ := A.l2_opNorm_mulVec v
  have hs (a : Vector ι) : ‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ = Real.sqrt (normSq a) := by
    simp [EuclideanSpace.norm_eq, normSq, Complex.normSq_eq_norm_sq]
  have he : ⟪u, z⟫_ℂ = (star x) ⬝ᵥ (A *ᵥ y) := by
    simp only [u, z, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  calc
    _ ≤ ‖⟪u, z⟫_ℂ‖ := he ▸ Complex.abs_re_le_norm _
    _ ≤ ‖u‖ * ‖z‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖A‖ * ‖v‖) := mul_le_mul_of_nonneg_left hm (norm_nonneg _)
    _ = _ := by rw [show ‖u‖ = _ from hs x, show ‖v‖ = _ from hs y]; ring

end Qatlib.Papers.AdiabEquiv04.MainResults
