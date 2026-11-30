/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ManyBodyFermi97.MainResults.FourStepSynthesis
public import Qatlib.Papers.ManyBodyFermi97.MainResults.ExchangeSign
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Ordered-register antisymmetrization

[AbramsLloyd1997], Section III, uses sorting and uncomputation to remove permutation
records coherently. Here the records are permutation registers and the sorting passes act
as reversible basis relabelings. The normalized Step II input is the uniform rank state.
Step III uses the finite relabeling provided by the rank-space model. The proof concerns
whole-register semantics. A decomposition into elementary qubit gates is outside this model.

[Fixed preprint](https://arxiv.org/abs/quant-ph/9703054v1)
-/

@[expose] public section

namespace Qatlib.Papers.ManyBodyFermi97.MainResults.SortingAntisymmetry

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.ManyBodyFermi97.MainResults
open scoped Classical BigOperators Matrix

local notation "Ket" => Qatlib.Foundations.PureStateMath.Ket

/-- Particle configurations with three permutation registers for B, C and the sorting record. -/
abbrev Registers (n m : ℕ) :=
  (Fin n → Fin m) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n)

/-- Sort B into the scratch record, applying the same reindexing to A and C. -/
def sortRegisters (n m : ℕ) : Registers n m ≃ Registers n m where
  toFun x := (x.1 ∘ ⇑(x.2.1⁻¹), x.2.2.2, x.2.2.1 * x.2.1⁻¹, x.2.1)
  invFun x := (x.1 ∘ ⇑x.2.2.2, x.2.2.2, x.2.2.1 * x.2.2.2, x.2.1)
  left_inv := by
    rintro ⟨a, b, c, record⟩
    simp [Function.comp_def, mul_assoc]
  right_inv := by
    rintro ⟨a, b, c, record⟩
    simp [Function.comp_def, mul_assoc]

/-- Undo the relabeling of B alone, returning the scratch register to its initial value. -/
def restoreB (n m : ℕ) : Registers n m ≃ Registers n m where
  toFun x := (x.1, x.2.2.2, x.2.2.1, x.2.1)
  invFun x := (x.1, x.2.2.2, x.2.2.1, x.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Uncompute B using C, which contains the inverse of the original permutation. -/
def clearB (n m : ℕ) : Registers n m ≃ Registers n m where
  toFun x := (x.1, x.2.1 * x.2.2.1, x.2.2.1, x.2.2.2)
  invFun x := (x.1, x.2.1 * x.2.2.1⁻¹, x.2.2.1, x.2.2.2)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]

/-- Uncompute C by composing it with the permutation that sorts A. This is the net
effect of sorting A and C, clearing C, and restoring A. -/
noncomputable def clearC (n m : ℕ) : Registers n m ≃ Registers n m where
  toFun x := (x.1, x.2.1, x.2.2.1 * Tuple.sort x.1, x.2.2.2)
  invFun x := (x.1, x.2.1, x.2.2.1 * (Tuple.sort x.1)⁻¹, x.2.2.2)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]

/-- The complete reversible routing of Step IV, with the exchange phase applied separately. -/
noncomputable def sortAndClear (n m : ℕ) : Registers n m ≃ Registers n m :=
  (sortRegisters n m).trans ((restoreB n m).trans ((clearB n m).trans (clearC n m)))

/-- A strictly increasing input lets the sorting permutation recover the inverse
of the applied permutation. -/
theorem sort_permuted {n m : ℕ} {a : Fin n → Fin m} (ha : StrictMono a)
    (σ : Equiv.Perm (Fin n)) : Tuple.sort (a ∘ ⇑σ) = σ⁻¹ := by
  symm
  apply Tuple.eq_sort_iff.mpr
  constructor
  · simpa [Function.comp_def] using ha.monotone
  · intro i j hij he
    have h : a i = a j := by simpa [Function.comp_def] using he
    exact (hij.ne (ha.injective h)).elim

/-- The signed branch leaves precisely the inverse-permuted input in A and clears
all three auxiliary registers. -/
theorem sortAndClear_branch {n m : ℕ} {a : Fin n → Fin m}
    (ha : StrictMono a) (σ : Equiv.Perm (Fin n)) :
    sortAndClear n m (a, σ, 1, 1) = (a ∘ ⇑(σ⁻¹), 1, 1, 1) := by
  change (a ∘ ⇑σ⁻¹, σ * (1 * σ⁻¹), (1 * σ⁻¹) * Tuple.sort (a ∘ ⇑σ⁻¹), 1) = _
  rw [sort_permuted ha σ⁻¹, inv_inv, one_mul, mul_inv_cancel, inv_mul_cancel]

/-- The exchange phase obtained from the sorting record is unchanged by inversion. -/
theorem parity_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    SignedOrbit.parity σ⁻¹ = SignedOrbit.parity σ := by
  change (((Equiv.Perm.sign σ⁻¹ : ℤˣ) : ℤ) : ℂ) = _
  rw [map_inv]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    simp [SignedOrbit.parity, h]

/-- The initialized A basis state, with B prepared in the uniform rank state and
then relabeled to permutations by the Step III matrix. -/
noncomputable def preparedRegisters {n m : ℕ} (a : Fin n → Fin m) :
    QState (Registers n m) :=
  ∑ σ : Equiv.Perm (Fin n),
    (FourStepSynthesis.stepThreeMatrix n *ᵥ FourStepSynthesis.stepTwoState n) σ •
      Ket (a, σ, 1, 1)

/-- Pull amplitudes back along a reversible basis relabeling. -/
noncomputable def relabel {I : Type*} (e : I ≃ I) (ψ : QState I) : QState I :=
  fun x => ψ (e.symm x)

/-- A reversible basis relabeling transports each basis state to its forward image. -/
theorem relabel_ket {I : Type*} [DecidableEq I] (e : I ≃ I) (x : I) :
    relabel e (Ket x) = Ket (e x) := by
  funext y
  simp only [relabel, Qatlib.Foundations.PureStateMath.Ket, e.symm_apply_eq]

/-- The complete transformation, giving the exchange sign to the sorted branch and
then restoring B and uncomputing B and C. -/
noncomputable def applySortAndClear {n m : ℕ} (ψ : QState (Registers n m)) :
    QState (Registers n m) :=
  relabel ((restoreB n m).trans ((clearB n m).trans (clearC n m))) (fun x =>
    SignedOrbit.parity x.2.2.2 * relabel (sortRegisters n m) ψ x)

/-- Apply the four-step preparation to a particle configuration in the computational basis. -/
noncomputable def antisymmetrize {n m : ℕ} (a : Fin n → Fin m) : QState (Registers n m) :=
  applySortAndClear (preparedRegisters a)

/-- The exchange phase is diagonal, so a basis branch receives its own sign before cleanup. -/
private theorem phase_ket {I : Type*} [DecidableEq I] (phase : I → ℂ) (x : I) (y : I) :
    phase y * Ket x y = phase x * Ket x y := by
  by_cases h : y = x <;> simp [Qatlib.Foundations.PureStateMath.Ket, h]

/-- The four steps produce the normalized signed orbit on A, with B, C and the
sorting record returned to their initial values. -/
theorem antisymmetrize_ordered {n m : ℕ} {a : Fin n → Fin m}
    (ha : StrictMono a) (x : Registers n m) :
    antisymmetrize a x = SignedOrbit.corrected a x.1 * Ket (1, 1, 1) x.2 := by
  classical
  let e := (restoreB n m).trans ((clearB n m).trans (clearC n m))
  have hroute (σ : Equiv.Perm (Fin n)) :
      e (sortRegisters n m (a, σ, 1, 1)) = (a ∘ ⇑(σ⁻¹), 1, 1, 1) :=
    sortAndClear_branch ha σ
  simp only [antisymmetrize, applySortAndClear, preparedRegisters, relabel, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, FourStepSynthesis.stepThreeMatrix_apply, FourStepSynthesis.stepTwoState,
    Finset.mul_sum]
  change (∑ σ : Equiv.Perm (Fin n), SignedOrbit.parity (e.symm x).2.2.2 *
    (FourStepSynthesis.stepTwoAmp n * relabel (sortRegisters n m) (Ket (a, σ, 1, 1)) (e.symm x)))
    = _
  have hterm (σ : Equiv.Perm (Fin n)) :
      SignedOrbit.parity (e.symm x).2.2.2 *
        (FourStepSynthesis.stepTwoAmp n *
          relabel (sortRegisters n m) (Ket (a, σ, 1, 1)) (e.symm x)) =
      FourStepSynthesis.stepTwoAmp n * SignedOrbit.parity σ⁻¹ *
        Ket (a ∘ ⇑(σ⁻¹), 1, 1, 1) x := by
    let z := sortRegisters n m (a, σ, 1, 1)
    have hs := congrFun (relabel_ket (sortRegisters n m) (a, σ, 1, 1)) (e.symm x)
    have he := congrFun (relabel_ket e z) x
    calc
      _ = FourStepSynthesis.stepTwoAmp n *
            (SignedOrbit.parity (e.symm x).2.2.2 * Ket z (e.symm x)) := by
        rw [hs, mul_left_comm]
      _ = FourStepSynthesis.stepTwoAmp n * SignedOrbit.parity σ * Ket (e z) x := by
        rw [phase_ket (fun y : Registers n m => SignedOrbit.parity y.2.2.2) z (e.symm x)]
        change _ * (SignedOrbit.parity σ * relabel e (Ket z) x) = _
        rw [he, mul_assoc]
      _ = _ := by rw [show e z = _ from hroute σ, parity_inv]
  simp only [hterm]
  let f (σ : Equiv.Perm (Fin n)) := FourStepSynthesis.stepTwoAmp n * SignedOrbit.parity σ *
    Ket (a ∘ ⇑σ, 1, 1, 1) x
  change ∑ σ, f σ⁻¹ = _
  have hinv : (∑ σ, f σ⁻¹) = ∑ σ, f σ :=
    Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) f
  rw [hinv]
  unfold SignedOrbit.corrected SignedOrbit.raw
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rcases x with ⟨y, b, c, s⟩
  by_cases hy : y = a ∘ ⇑σ <;> by_cases haux : (b, c, s) = (1, 1, 1) <;>
    simp [f, Qatlib.Foundations.PureStateMath.Ket, SignedOrbit.permuted, FourStepSynthesis.stepTwoAmp, hy, haux,
      Prod.mk.injEq]

/-- A recorded swap decomposition gives the phase used on its prepared branch. -/
theorem sorting_record_phase {n m : ℕ} (a : Fin n → Fin m) (σ : Equiv.Perm (Fin n))
    (swaps : List (Equiv.Perm (Fin n))) (hswap : ∀ g ∈ swaps, g.IsSwap)
    (hprod : swaps.prod = σ) :
    SignedOrbit.parity (sortRegisters n m (a, σ, 1, 1)).2.2.2 = (-1 : ℂ) ^ swaps.length := by
  change SignedOrbit.parity σ = _
  rw [← hprod, ExchangeSign.parity_prod_swaps swaps hswap]

/-- The same reversible transformation acts on a coherent superposition of ordered
inputs, keeping their complex coefficients and returning the auxiliary registers clean. -/
theorem antisymmetrize_superposition {n m : ℕ} (inputs : Finset (Fin n → Fin m))
    (hordered : ∀ a ∈ inputs, StrictMono a) (coeff : (Fin n → Fin m) → ℂ)
    (x : Registers n m) :
    applySortAndClear (∑ a ∈ inputs, coeff a • preparedRegisters a) x =
      (∑ a ∈ inputs, coeff a * SignedOrbit.corrected a x.1) * Ket (1, 1, 1) x.2 := by
  simp only [applySortAndClear, relabel, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [mul_left_comm]
  change coeff a * antisymmetrize a x = _
  rw [antisymmetrize_ordered (hordered a ha) x, mul_assoc]

end Qatlib.Papers.ManyBodyFermi97.MainResults.SortingAntisymmetry
