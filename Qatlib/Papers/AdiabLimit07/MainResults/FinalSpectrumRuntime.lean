/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Mathlib.Data.Finset.Max
public import Qatlib.Papers.AdiabLimit07.MainResults.ExponentialTime
public import Qatlib.Papers.AdiabLimit07.MainResults.HadamardDriver

@[expose] public section

/-!
# Runtime bound from the final Hamiltonian spectrum

[IoannouMosca2008], §2.2, bounds the probability flowing out of the uniform initial
state when the final Hamiltonian has two eigenvalues. Conjugation by the register
Hadamard exchanges the roles of the two Hamiltonians. The probability-flow estimate
of §2.1 then applies to the zero coordinate in the Hadamard basis for an arbitrary
finite final spectrum. An overlap bound converts this loss of initial probability
to a bound on the probability of finding a solution in the computational basis.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabLimit07.MainResults

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabLimit07.MainResults

variable {n p q : ℕ}

/-- The register Hadamard is equal to its adjoint because it is real and symmetric. -/
private theorem hadamard_adjoint (n : ℕ) : (HadamardN n)ᴴ = HadamardN n := by
  ext i j
  rw [Matrix.conjTranspose_apply, RCLike.star_def, hadamardN_conj, hadamardN_symm]

/-- The register Hadamard is its own inverse. -/
private theorem hadamard_mul_self (n : ℕ) : HadamardN n * HadamardN n = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff'.mp (hadamardN_unitary n))
  rwa [Matrix.star_eq_conjTranspose, hadamard_adjoint] at h

/-- Conjugation by the register Hadamard swaps the diagonal and Hadamard-diagonal terms. -/
private theorem hadamard_intertwines (F : Fin (q + 1) → ℝ) (qIdx : Reg n → Fin (q + 1))
    (E : Fin (p + 1) → ℝ) (pIdx : Reg n → Fin (p + 1)) (s : ℝ) :
    HadamardN n * genHamiltonian s (hadamardHamiltonian F qIdx)
      (computationalHamiltonian E pIdx) =
    genHamiltonian (1 - s) (hadamardHamiltonian E pIdx)
      (computationalHamiltonian F qIdx) * HadamardN n := by
  have hF : HadamardN n * hadamardHamiltonian F qIdx =
      computationalHamiltonian F qIdx * HadamardN n := by
    rw [hadamardHamiltonian, hadamard_adjoint, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hadamard_mul_self, one_mul]
    rfl
  have hE : hadamardHamiltonian E pIdx * HadamardN n =
      HadamardN n * computationalHamiltonian E pIdx := by
    rw [hadamardHamiltonian, hadamard_adjoint, Matrix.mul_assoc,
      hadamard_mul_self, mul_one]
    rfl
  simp only [genHamiltonian, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    sub_sub_cancel, hF, hE]
  exact add_comm _ _

/-- Expressing the trajectory in the Hadamard basis gives the exchanged interpolation with
schedule `1 - s` on the same time interval. -/
theorem hadamard_transports_schrodinger (F : Fin (q + 1) → ℝ)
    (qIdx : Reg n → Fin (q + 1)) (E : Fin (p + 1) → ℝ) (pIdx : Reg n → Fin (p + 1))
    (s : ℝ → ℝ) (ψ : ℝ → QState (Reg n)) (T : ℝ)
    (h : SchrodingerIVP
      (fun t => genHamiltonian (s t) (hadamardHamiltonian F qIdx)
        (computationalHamiltonian E pIdx)) ψ T) :
    SchrodingerIVP
      (fun t => genHamiltonian (1 - s t) (hadamardHamiltonian E pIdx)
        (computationalHamiltonian F qIdx)) (fun t => HadamardN n *ᵥ ψ t) T := by
  intro t ht x
  let H := genHamiltonian (s t) (hadamardHamiltonian F qIdx)
    (computationalHamiltonian E pIdx)
  let H' := genHamiltonian (1 - s t) (hadamardHamiltonian E pIdx)
    (computationalHamiltonian F qIdx)
  have hderiv := HasDerivAt.sum (u := Finset.univ)
    (fun y _ => (h t ht y).const_mul (HadamardN n x y))
  have hval :
      (∑ y, HadamardN n x y * (-Complex.I * (H *ᵥ ψ t) y)) =
        -Complex.I * (H' *ᵥ (HadamardN n *ᵥ ψ t)) x := by
    calc
      _ = -Complex.I * (HadamardN n *ᵥ (H *ᵥ ψ t)) x := by
        change (∑ y, HadamardN n x y * (-Complex.I * (H *ᵥ ψ t) y)) =
          -Complex.I * ∑ y, HadamardN n x y * (H *ᵥ ψ t) y
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
      _ = _ := by
        rw [Matrix.mulVec_mulVec, hadamard_intertwines F qIdx E pIdx (s t),
          ← Matrix.mulVec_mulVec]
  have hfun : (∑ y, fun u : ℝ => HadamardN n x y * ψ u y) =
      (fun u => (HadamardN n *ᵥ ψ u) x) := by
    funext u
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct]
  change HasDerivAt (fun u => (HadamardN n *ᵥ ψ u) x)
    (-Complex.I * (H' *ᵥ (HadamardN n *ᵥ ψ t)) x) t
  rw [← hval, ← hfun]
  exact hderiv

/-- For normalized uniform-start evolution, the final solution probability is bounded by
`|P₀| (2 maxE dim(P_Jᗮ) T + 1) / √N`. The chosen final spectral block `P_J` may have any
multiplicity. Choosing a largest block gives the smallest complement in this bound. -/
theorem final_spectrum_success_bound (F : Fin (q + 1) → ℝ)
    (qIdx : Reg n → Fin (q + 1)) (E : Fin (p + 1) → ℝ) (pIdx : Reg n → Fin (p + 1))
    (J : Fin (p + 1)) (hE : Monotone E) (hE0 : 0 ≤ E 0) (maxE : ℝ)
    (hmax : ∀ j, E j ≤ maxE) (s : ℝ → ℝ) (hs₀ : ∀ t, 0 ≤ s t) (hs₁ : ∀ t, s t ≤ 1)
    (ψ : ℝ → QState (Reg n)) (T : ℝ) (hT : 0 ≤ T)
    (hSchrod : SchrodingerIVP
      (fun t => genHamiltonian (s t) (hadamardHamiltonian F qIdx)
        (computationalHamiltonian E pIdx)) ψ T)
    (hnorm : ∀ t ∈ Set.Icc 0 T, Normalized (ψ t)) (hinit : InitialUniform ψ) :
    solutionProb pIdx (ψ T) ≤ (solutionSet pIdx).card *
      ((2 * maxE * eigenspaceComplementDim pIdx J * T + 1) / Real.sqrt ((2 : ℝ) ^ n)) := by
  let β (t : ℝ) := HadamardN n *ᵥ ψ t
  let z := ZeroStr n
  let idx (x : Reg n) : Fin (q + 2) := if x = z then 0 else (qIdx x).succ
  let energies : Fin (q + 2) → ℝ := Fin.cases (F (qIdx z)) F
  have hdiag : computationalHamiltonian energies idx = computationalHamiltonian F qIdx := by
    unfold computationalHamiltonian
    congr 1
    funext x
    by_cases hx : x = z
    · subst x
      simp [idx, energies]
    · simp [idx, energies, hx]
  have hset : solutionSet idx = {z} := by
    ext x
    by_cases hx : x = z <;> simp [solutionSet, pBlock, idx, hx]
  have hprob (v : QState (Reg n)) : solutionProb idx v = BornProb v z := by
    simp [solutionProb, hset]
  have hβSchrod := hadamard_transports_schrodinger F qIdx E pIdx s ψ T hSchrod
  rw [← hdiag] at hβSchrod
  have hβnorm (t : ℝ) (ht : t ∈ Set.Icc 0 T) : Normalized (β t) :=
    normalized_applyGate (hadamardN_unitary n) (hnorm t ht)
  have hback (t : ℝ) : HadamardN n *ᵥ β t = ψ t := by
    simp only [β, Matrix.mulVec_mulVec, hadamard_mul_self, Matrix.one_mulVec]
  have hβ0 : β 0 = Ket z := by
    change ψ 0 = Uniform (Reg n) at hinit
    rw [show β 0 = HadamardN n *ᵥ ψ 0 from rfl, hinit, ← applyGate_hadamardN_ket_zero n]
    change HadamardN n *ᵥ (HadamardN n *ᵥ Ket z) = Ket z
    rw [Matrix.mulVec_mulVec, hadamard_mul_self, Matrix.one_mulVec]
  have hb := probability_flow_bound E pIdx energies idx J hE hE0 maxE hmax
    (fun t => 1 - s t) (fun t => sub_nonneg.mpr (hs₁ t)) (fun t => by linarith [hs₀ t])
    β T hβSchrod hβnorm
  simp only [hprob, hset, Finset.card_singleton, Nat.cast_one, mul_one, Nat.cast_ofNat] at hb
  have hloss := abs_sub_le_of_deriv_bound hT
    (fun t ht => (hasDerivAt_bornProb hβSchrod ht z).differentiableAt) hb
  have hz : BornProb (β 0) z = 1 := by
    simp [hβ0, BornProb, Ket]
  rw [hz] at hloss
  have hstay := (abs_le.mp hloss).1
  have hpoint (w : Reg n) : BornProb (ψ T) w ≤
      (2 * maxE * eigenspaceComplementDim pIdx J * T + 1) / Real.sqrt ((2 : ℝ) ^ n) := by
    have hpair := eq29_twoState (Ket z : QState (Reg n)) (hadamardColumn w) (β T)
      nrmSq_ket_zeroStr (nrmSq_hadamardColumn w)
      (le_of_eq (hβnorm T ⟨hT, le_rfl⟩))
    rw [QInner_ket_zeroStr, QInner_hadamardColumn, hback, norm_inner_ket_column] at hpair
    change BornProb (β T) z + BornProb (ψ T) w ≤ _ at hpair
    rw [div_mul_eq_mul_div] at hstay
    rw [add_div]
    linarith only [hpair, hstay]
  unfold solutionProb
  exact (Finset.sum_le_sum (fun w _ => hpoint w)).trans_eq (by simp)

/-- With `p + 1` spectral labels and a largest block `J`, there is a distinct block whose
cardinality, multiplied by `p`, bounds the total complementary dimension. The same bound holds
for `J`. Together with the runtime bound, this turns a bound on a complementary space into a
two-block conclusion with an explicit dependence on the number of energy levels. -/
theorem two_spectral_blocks_bound_complement (idx : Reg n → Fin (p + 1))
    (J : Fin (p + 1)) (hp : 0 < p) (hJ : LargestBlock idx J) :
    ∃ k : Fin (p + 1), k ≠ J ∧
      eigenspaceComplementDim idx J ≤ (p : ℝ) * (qBlock idx J).card ∧
      eigenspaceComplementDim idx J ≤ (p : ℝ) * (qBlock idx k).card := by
  let rest := (Finset.univ : Finset (Fin (p + 1))).erase J
  have hsize : rest.card = p := by
    rw [show rest = Finset.univ.erase J from rfl, Finset.card_erase_of_mem (Finset.mem_univ J)]
    simp
  have hnonempty : rest.Nonempty := Finset.card_pos.mp (by rwa [hsize])
  obtain ⟨k, hk, hmax⟩ := rest.exists_max_image (fun i => (qBlock idx i).card) hnonempty
  have hsum :
      (∑ j ∈ rest, ((qBlock idx j).card : ℝ)) + (qBlock idx J).card = ((2 : ℕ) ^ n : ℝ) := by
    rw [show rest = Finset.univ.erase J from rfl, Finset.sum_erase_add _ _ (Finset.mem_univ J)]
    exact sum_qBlock_card idx
  have hle : (∑ j ∈ rest, ((qBlock idx j).card : ℝ)) ≤ (p : ℝ) * (qBlock idx k).card := by
    calc
      _ ≤ ∑ _j ∈ rest, ((qBlock idx k).card : ℝ) :=
        Finset.sum_le_sum (fun j hj => by exact_mod_cast hmax j hj)
      _ = _ := by simp [hsize]
  have hbound : eigenspaceComplementDim idx J ≤ (p : ℝ) * (qBlock idx k).card := by
    unfold eigenspaceComplementDim
    linarith only [hsum, hle]
  exact ⟨k, (Finset.mem_erase.mp hk).1,
    hbound.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hJ k) (by positivity)), hbound⟩

end Qatlib.Papers.AdiabLimit07.MainResults
