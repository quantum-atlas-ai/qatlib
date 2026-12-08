/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPropagation
public import Qatlib.Papers.AdiabEquiv04.MainResults.FullClockNorm
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.EigenRayleigh

@[expose] public section

/-!
# Positive propagation terms for the physical clock

The moving term in [AharonovEtAl2007Adiabatic], Eqs. (5) and (6),
is the tensor of the computational gate and a clock-bit permutation,
restricted between the before and after patterns. With the spectator
identities, the full propagation term is the Gram matrix of the difference
between the after configuration and the result of the restricted gate.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators
open Qatlib.Foundations.PureStateMath (TensorGate tensorGate_apply tensorGate_unitary)
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Flipping the changed coordinate transforms the after-clock
predicate into the before-clock predicate. -/
theorem previous_pattern_flip_iff {n L : ℕ} (hL : 2 ≤ L) (l : Fin L) (c : ClockBasis L) :
    prevPattern n L hL l (flipClock l c) ↔ nextPattern n L hL l c := by
  have hkeep (i : Fin L) (hi : i ≠ l) : flipClock l c i = c i := by
    change (if i = l then (c i).rev else c i) = _
    rw [ite_eq_right hi]
  have ht : flipClock l c l = 0 ↔ c l = 1 := by
    change (if l = l then (c l).rev else c l) = 0 ↔ _
    rw [ite_eq_left rfl]
    generalize c l = b
    fin_cases b <;> decide
  unfold prevPattern nextPattern
  split
  next hzero =>
    have hz : (⟨0, by omega⟩ : Fin L) = l := Fin.ext hzero.symm
    have hne : (⟨1, by omega⟩ : Fin L) ≠ l := fun h => by
      have := congrArg Fin.val h
      simp_all
    simp only [hz, hkeep _ hne, ht]
  next hzero =>
    split
    next hlast =>
      have hz : (⟨L - 1, by omega⟩ : Fin L) = l := Fin.ext hlast.symm
      have hne : (⟨L - 2, by omega⟩ : Fin L) ≠ l := fun h => by
        have he := congrArg Fin.val h
        change L - 2 = l.val at he
        omega
      simp only [hz, hkeep _ hne, ht]
    next hlast =>
      have hm : (⟨l.val - 1, by omega⟩ : Fin L) ≠ l := fun h => by
        have he := congrArg Fin.val h
        change l.val - 1 = l.val at he
        omega
      have hp : (⟨l.val + 1, by omega⟩ : Fin L) ≠ l := fun h => by
        have he := congrArg Fin.val h
        change l.val + 1 = l.val at he
        omega
      simp only [hkeep _ hm, hkeep _ hp, ht]

/-- The source's before pattern has the changed clock bit zero. -/
private theorem propagation_before_bit {n L : ℕ} (hL : 2 ≤ L) (l : Fin L)
    (c : ClockBasis L) (h : prevPattern n L hL l c) : c l = 0 := by
  unfold prevPattern at h
  split at h
  next h0 =>
    have he : (⟨0, by omega⟩ : Fin L) = l := Fin.ext h0.symm
    exact he ▸ h.1
  next =>
    split at h
    next hl =>
      have he : (⟨L - 1, by omega⟩ : Fin L) = l := Fin.ext hl.symm
      exact he ▸ h.2
    next => exact h.2.1

/-- The source's after pattern has the changed clock bit one. -/
private theorem propagation_after_bit {n L : ℕ} (hL : 2 ≤ L) (l : Fin L)
    (c : ClockBasis L) (h : nextPattern n L hL l c) : c l = 1 := by
  unfold nextPattern at h
  split at h
  next h0 =>
    have he : (⟨0, by omega⟩ : Fin L) = l := Fin.ext h0.symm
    exact he ▸ h.1
  next =>
    split at h
    next hl =>
      have he : (⟨L - 1, by omega⟩ : Fin L) = l := Fin.ext hl.symm
      exact he ▸ h.2
    next => exact h.2.1

/-- Left multiplication by a coordinate projection truncates the rows. -/
private theorem basis_projection_left {I : Type} [Fintype I] [DecidableEq I]
    (P : I → Prop) [DecidablePred P] (A : Matrix I I ℂ) (x y : I) :
    (basisProj P * A) x y = if P x then A x y else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · by_cases h : P x <;> simp [basisProj, h]
  · intro z _ hz
    simp [basisProj, Ne.symm hz]
  · simp

/-- Right multiplication by a coordinate projection truncates the columns. -/
private theorem basis_projection_right {I : Type} [Fintype I] [DecidableEq I]
    (P : I → Prop) [DecidablePred P] (A : Matrix I I ℂ) (x y : I) :
    (A * basisProj P) x y = if P y then A x y else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · by_cases h : P y <;> simp [basisProj, h]
  · intro z _ hz
    simp [basisProj, hz]
  · simp

/-- A coordinate projection is idempotent. -/
private theorem basis_projection_mul_self {I : Type} [Fintype I] [DecidableEq I]
    (P : I → Prop) [DecidablePred P] : basisProj P * basisProj P = basisProj P := by
  ext x y
  rw [basis_projection_left]
  by_cases h : P x <;> simp [basisProj, h]

/-- The linear residual for a propagation step, with the before-step
amplitudes moved to the after-step pattern by the actual source gate. -/
def sourcePropDifference {n L : ℕ} (hL : 2 ≤ L) (U : Matrix (CompBasis n) (CompBasis n) ℂ)
    (l : Fin L) : Matrix (TotalBasis n L) (TotalBasis n L) ℂ :=
  basisProj (liftClock n L (nextPattern n L hL l)) -
    localClockPairOp l (nextPattern n L hL l) (prevPattern n L hL l) U

/-- Each physical propagation term is the Gram matrix of its linear
residual when the applied computational gate is unitary. -/
theorem source_prop_eq_gram {n L : ℕ} (hL : 2 ≤ L) (U : Matrix (CompBasis n) (CompBasis n) ℂ)
    (hU : U ∈ unitaryGroup (CompBasis n) ℂ) (l : Fin L) :
    (sourceProp hL U l).mat = (sourcePropDifference hL U l)ᴴ * sourcePropDifference hL U l := by
  classical
  let p := prevPattern n L hL l
  let q := nextPattern n L hL l
  let P := basisProj (liftClock n L p)
  let Q := basisProj (liftClock n L q)
  let F := localClockPairOp l q p U
  let S := (flipClock l).permMatrix ℂ
  let V := TensorGate U S
  have hS : S ∈ unitaryGroup (ClockBasis L) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change ((flipClock l).permMatrix ℂ)ᴴ * (flipClock l).permMatrix ℂ = 1
    rw [conjTranspose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]
  have hV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp (tensorGate_unitary hU hS)
  have hP : P * P = P := basis_projection_mul_self _
  have hQ : Q * Q = Q := basis_projection_mul_self _
  have hPstar : Pᴴ = P := (basisProj_isHermitian _).eq
  have hQstar : Qᴴ = Q := (basisProj_isHermitian _).eq
  have hQV : Q * V = V * P := by
    ext x y
    change (basisProj (liftClock n L q) * V) x y =
      (V * basisProj (liftClock n L p)) x y
    rw [basis_projection_left, basis_projection_right]
    by_cases hh : flipClock l x.2 = y.2
    · have he : p y.2 ↔ q x.2 := hh ▸ previous_pattern_flip_iff (n := n) hL l x.2
      simp only [liftClock, he]
    · have hSxy : S x.2 y.2 = 0 := by
        simp [S, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hh]
      have hVxy : V x y = 0 := by
        change TensorGate U S (x.1, x.2) (y.1, y.2) = 0
        rw [tensorGate_apply, hSxy, mul_zero]
      simp only [hVxy, ite_self]
  have hMask : F = Q * V * P := by
    change F = maskedClockFlip l q p U
    ext x y
    rw [masked_clock_flip_entry l q p U (propagation_after_bit hL l) (propagation_before_bit hL l)]
    simp only [F, localClockPairOp, ClockSpectatorsAgree, clockPairOp, ite_and]
  have hF : F = V * P := by rw [hMask, hQV, mul_assoc, hP]
  have hQF : Q * F = F := by rw [hF, ← mul_assoc, hQV, mul_assoc, hP]
  have hFQ : Fᴴ * Q = Fᴴ := by
    simpa only [conjTranspose_mul, hQstar] using congrArg Matrix.conjTranspose hQF
  have hFF : Fᴴ * F = P := by
    rw [hF, conjTranspose_mul, hPstar, mul_assoc, ← mul_assoc (Vᴴ) V, hV,
      one_mul, hP]
  change P + Q - F - Fᴴ = (Q - F)ᴴ * (Q - F)
  rw [conjTranspose_sub, hQstar, sub_mul, mul_sub, mul_sub, hQ, hQF, hFQ, hFF]
  abel

/-- Zero propagation energy is exactly vanishing of the residual
on the vector, and every propagation energy is nonnegative. -/
theorem source_prop_rayleigh_eq_normSq {n L : ℕ} (hL : 2 ≤ L)
    (U : Matrix (CompBasis n) (CompBasis n) ℂ)
    (hU : U ∈ unitaryGroup (CompBasis n) ℂ) (l : Fin L) (v : Vector (TotalBasis n L)) :
    rayleigh (sourceProp hL U l).mat v = normSq (sourcePropDifference hL U l *ᵥ v) := by
  rw [source_prop_eq_gram hL U hU l, rayleigh, ← mulVec_mulVec,
    dotProduct_star_mulVec_left, ← normSq_eq_re_dotProduct]
  rfl

/-- A vector has zero squared coordinate norm precisely when it is zero. -/
theorem vector_zero_of_normSq_zero {I : Type} [Fintype I] (v : Vector I)
    (h : normSq v = 0) : v = 0 := by
  funext i
  apply Complex.normSq_eq_zero.mp
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (v i))).1
    h i (Finset.mem_univ i)

end Qatlib.Papers.AdiabEquiv04.MainResults
