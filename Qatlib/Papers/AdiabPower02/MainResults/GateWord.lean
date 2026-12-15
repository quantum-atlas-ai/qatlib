/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.TimeEvolution.TimeOrderedEvolution

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.TimeOrdered.TimeOrderedConsumers
import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RelabelOperatorNorm

@[expose] public section

/-!
# Right-endpoint gate word for adiabatic evolution

Section 4 of [VanDamMoscaVazirani2001] samples the affine Hamiltonian at each right endpoint
and splits its frozen exponential into initial and final evolutions. The resulting word uses
the register Hadamard and two exact diagonal phase gates per segment. The operator estimate
compares this word with the ordered evolution of the continuous affine path.

The resource unit is a register-level matrix gate. Synthesis of the diagonal phases into a
finite elementary gate set and preparation or readout of an adiabatic state are separate.

[arXiv:quant-ph/0206003v1](https://arxiv.org/abs/quant-ph/0206003v1)
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.LchsSimulation.TimeOrdered (orderedEvolution_constant_hamiltonian)
open Qatlib.Concepts.TrotterFormula.LieStrang

namespace Qatlib.Papers.AdiabPower02.MainResults

/-- The register Hadamard is self-adjoint, since its entries are real and symmetric. -/
private theorem registerHadamard_hermitian (n : ℕ) : (HadamardN n).IsHermitian := by
  ext x y
  change (starRingEnd ℂ) (HadamardN n y x) = HadamardN n x y
  rw [hadamardN_conj, hadamardN_apply, hadamardN_apply]
  simp only [Bool.and_comm (y _) (x _)]

/-- The register Hadamard is an involution. -/
private theorem registerHadamard_sq (n : ℕ) : HadamardN n * HadamardN n = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp (hadamardN_unitary n)
  rwa [Matrix.star_eq_conjTranspose, (registerHadamard_hermitian n).eq] at h

/-- The real cost in the computational basis, as a diagonal Hamiltonian. -/
def costHamiltonian {n : ℕ} (cost : Reg n → ℝ) : Matrix (Reg n) (Reg n) ℂ :=
  Matrix.diagonal (fun z => (cost z : ℂ))

/-- The real cost in the Hadamard basis, giving the initial Hamiltonian of the paper. -/
def initialHamiltonian {n : ℕ} (cost : Reg n → ℝ) : Matrix (Reg n) (Reg n) ℂ :=
  HadamardN n * costHamiltonian cost * HadamardN n

/-- Real computational-basis costs give Hermitian Hamiltonians. -/
private theorem costHamiltonian_hermitian {n : ℕ} (cost : Reg n → ℝ) :
    (costHamiltonian cost).IsHermitian := by
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro z
  simp [IsSelfAdjoint, RCLike.star_def]

/-- Conjugating the diagonal Hamiltonian by the register Hadamard preserves Hermiticity. -/
private theorem initialHamiltonian_hermitian {n : ℕ} (cost : Reg n → ℝ) :
    (initialHamiltonian cost).IsHermitian := by
  unfold initialHamiltonian Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (registerHadamard_hermitian n).eq,
    (costHamiltonian_hermitian cost).eq, Matrix.mul_assoc]

/-- The word of the first `k` right-sampled segments on the grid with `r` intervals.
The rightmost matrix in the list product acts first. -/
def adiabaticGateWord {n : ℕ} (initialCost finalCost : Reg n → ℝ)
    (T : ℝ) (r : ℕ) : ℕ → List (Matrix (Reg n) (Reg n) ℂ)
  | 0 => []
  | k + 1 =>
    let s : ℝ := ((k + 1 : ℕ) : ℝ) / r
    let gates := [HadamardN n, HamiltonianEvolution (costHamiltonian initialCost) ((T / r) * (1 - s)),
      HadamardN n, HamiltonianEvolution (costHamiltonian finalCost) ((T / r) * s)]
    gates ++ adiabaticGateWord initialCost finalCost T r k

/-- Every segment contributes two register Hadamards and two diagonal phase gates. -/
theorem adiabaticGateWord_length {n : ℕ} (initialCost finalCost : Reg n → ℝ)
    (T : ℝ) (r k : ℕ) :
    (adiabaticGateWord initialCost finalCost T r k).length = 4 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [adiabaticGateWord, ih, Nat.mul_succ]

/-- The exact diagonal eigenphase of the cost Hamiltonian at each basis label. -/
theorem costHamiltonian_evolution {n : ℕ} (cost : Reg n → ℝ) (t : ℝ) :
    HamiltonianEvolution (costHamiltonian cost) t =
      Matrix.diagonal (fun z => NormedSpace.exp ((-Complex.I * (t : ℂ)) * (cost z : ℂ))) := by
  unfold HamiltonianEvolution costHamiltonian
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext z
  simp [Pi.smul_apply, smul_eq_mul]

/-- Freezing the Hamiltonian at the right endpoint costs at most the segment length times
a uniform operator-norm bound on its variation on that segment. -/
private theorem right_frozen_error {I : Type} [Fintype I] [DecidableEq I]
    (H : ℝ → Matrix I I ℂ) (hH : Continuous H) (hHerm : ∀ u, (H u).IsHermitian)
    {a b δ : ℝ} (hab : a ≤ b) (hδ : ∀ u ∈ Set.Ioc a b, ‖H u - H b‖ ≤ δ) :
    ‖orderedEvolution (fun u => Complex.I • H u) a b -
      HamiltonianEvolution (H b) (b - a)‖ ≤ (b - a) * δ := by
  let A := fun u => Complex.I • H u
  let B : ℝ → Matrix I I ℂ := fun _ => Complex.I • H b
  have hA : Continuous A := by dsimp [A]; fun_prop
  let F := fun u => orderedEvolution B u b * orderedEvolution A a u
  let D := fun u => orderedEvolution B u b * (B u - A u) * orderedEvolution A a u
  have hfirst (u : ℝ) := orderedEvolution_hasDerivAt_start B continuous_const b u
  have hsecond (u : ℝ) := orderedEvolution_hasDerivAt A hA a u
  have hderiv (u : ℝ) : HasDerivAt F (D u) u := by
    convert (hfirst u).mul (hsecond u) using 1
    dsimp only [D, B]
    noncomm_ring
  have hD : Continuous D :=
    ((continuous_iff_continuousAt.mpr (fun u => (hfirst u).continuousAt)).mul
      (continuous_const.sub hA)).mul
      (continuous_iff_continuousAt.mpr (fun u => (hsecond u).continuousAt))
  have hIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hderiv u) (hD.intervalIntegrable a b)
  have hend : F b - F a = orderedEvolution A a b - HamiltonianEvolution (H b) (b-a) := by
    simp [F, B, orderedEvolution_constant_hamiltonian]
  rw [hend] at hIntegral
  change ‖orderedEvolution A a b - HamiltonianEvolution (H b) (b - a)‖ ≤ _
  rw [← hIntegral]
  have hBound (u : ℝ) (hu : u ∈ Set.uIoc a b) : ‖D u‖ ≤ δ := by
    rw [Set.uIoc_of_le hab] at hu
    refine (l2_norm_sandwich_le _ _ _ ?_ ?_).trans ?_
    · exact l2_norm_unitary_le_one
        (ordered_evolution_hermitian_unitary I (fun _ => H b) continuous_const (fun _ => hHerm b) u b)
    · exact l2_norm_unitary_le_one (ordered_evolution_hermitian_unitary I H hH hHerm a u)
    · simpa [A, B, ← smul_sub, norm_smul, norm_sub_rev (H b) (H u)] using hδ u hu
  simpa [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] using
    (intervalIntegral.norm_integral_le_of_norm_le_const hBound)

/-- Scaling a Hamiltonian by a real coefficient scales the duration in its exponential. -/
private theorem hamiltonianEvolution_real_smul {I : Type} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (a t : ℝ) :
    HamiltonianEvolution (a • H) t = HamiltonianEvolution H (t * a) := by
  unfold HamiltonianEvolution
  congr 1
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_mul]
  ring

/-- The two-term Lie step bound holds for any finite computational basis by reindexing. -/
private theorem split_step_error {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    ‖HamiltonianEvolution (A + B) t - HamiltonianEvolution A t * HamiltonianEvolution B t‖ ≤
      t ^ 2 * ‖A‖ * ‖B‖ := by
  let e := Fintype.equivFin I
  let R := Matrix.reindexAlgEquiv ℂ ℂ e
  have hR (M : Matrix I I ℂ) : ‖R M‖ = ‖M‖ :=
    Qatlib.Foundations.PureStateMath.BornBridge.l2_norm_relabelGate e M
  have hE (M : Matrix I I ℂ) :
      R (HamiltonianEvolution M t) = HamiltonianEvolution (R M) t := by
    unfold HamiltonianEvolution
    rw [← map_smul]
    have hContinuous : Continuous R := by
      change Continuous (fun M : Matrix I I ℂ => Matrix.reindex e e M)
      fun_prop
    let +nondep : NormedAlgebra ℚ (Matrix I I ℂ) := .restrictScalars ℚ ℂ _
    exact NormedSpace.map_exp R hContinuous _
  have h := product_formula_lie_two_term (Fintype.card I) (R B) (R A) t
    ((Matrix.isHermitian_reindex_iff e).mpr hB) ((Matrix.isHermitian_reindex_iff e).mpr hA)
  have hComm : ‖pfComm (R A) (R B)‖ ≤ 2 * ‖R A‖ * ‖R B‖ := by
    unfold pfComm
    calc
      _ ≤ ‖R A * R B‖ + ‖R B * R A‖ := norm_sub_le _ _
      _ ≤ ‖R A‖ * ‖R B‖ + ‖R B‖ * ‖R A‖ :=
        add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ = _ := by ring
  rw [hR, hR] at hComm
  have he := mul_le_mul_of_nonneg_left hComm (by positivity : 0 ≤ t ^ 2 / 2)
  rw [pfLie, add_comm (R B), ← map_add, ← hE, ← hE, ← hE, ← map_mul, ← map_sub, hR,
    norm_sub_rev] at h
  refine h.trans (he.trans_eq ?_)
  ring

/-- Initial evolution is conjugate to its diagonal phases by the register Hadamard. -/
private theorem initialHamiltonian_evolution {n : ℕ} (cost : Reg n → ℝ) (t : ℝ) :
    HamiltonianEvolution (initialHamiltonian cost) t =
      HadamardN n * HamiltonianEvolution (costHamiltonian cost) t * HadamardN n := by
  unfold initialHamiltonian HamiltonianEvolution
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  let W : (Matrix (Reg n) (Reg n) ℂ)ˣ :=
    ⟨HadamardN n, HadamardN n, registerHadamard_sq n, registerHadamard_sq n⟩
  simpa [W] using! Matrix.exp_units_conj W ((-Complex.I * (t : ℂ)) • costHamiltonian cost)

/-- The product of the word for `k + 1` segments is the last Lie step times the earlier product. -/
private theorem adiabaticGateWord_prod_succ {n : ℕ} (initialCost finalCost : Reg n → ℝ)
    (T : ℝ) (r k : ℕ) :
    let s : ℝ := ((k + 1 : ℕ) : ℝ) / r
    (adiabaticGateWord initialCost finalCost T r (k + 1)).prod =
      (HamiltonianEvolution ((1 - s) • initialHamiltonian initialCost) (T / r) *
        HamiltonianEvolution (s • costHamiltonian finalCost) (T / r)) *
      (adiabaticGateWord initialCost finalCost T r k).prod := by
  dsimp only
  rw [hamiltonianEvolution_real_smul, hamiltonianEvolution_real_smul, initialHamiltonian_evolution]
  simp [adiabaticGateWord, Matrix.mul_assoc]

/-- Every matrix in the adiabatic word is unitary. -/
theorem adiabaticGateWord_unitary {n : ℕ} (initialCost finalCost : Reg n → ℝ)
    (T : ℝ) (r k : ℕ) :
    ∀ G ∈ adiabaticGateWord initialCost finalCost T r k, G ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  induction k with
  | zero => simp [adiabaticGateWord]
  | succ k ih =>
    intro G hG
    simp only [adiabaticGateWord, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hG
    rcases hG with (rfl | rfl | rfl | rfl) | hG
    · exact hadamardN_unitary n
    · exact hamiltonianEvolution_unitary (costHamiltonian_hermitian initialCost) _
    · exact hadamardN_unitary n
    · exact hamiltonianEvolution_unitary (costHamiltonian_hermitian finalCost) _
    · exact ih G hG

/-- The Section 4 word approximates the ordered evolution of the same affine Hamiltonian path.
The first error term is for sampling at right endpoints. The second is for Lie splitting. -/
theorem adiabaticGateWord_error {n : ℕ} (initialCost finalCost : Reg n → ℝ)
    {T : ℝ} {r : ℕ} (hT : 0 < T) (hr : 0 < r) :
    let H₀ := initialHamiltonian initialCost
    let Hf := costHamiltonian finalCost
    ‖orderedEvolution (fun u => Complex.I • ((1 - u / T) • H₀ + (u / T) • Hf)) 0 T -
        (adiabaticGateWord initialCost finalCost T r r).prod‖ ≤
      (T * ‖Hf - H₀‖ + T ^ 2 * ‖H₀‖ * ‖Hf‖) / r := by
  let H₀ := initialHamiltonian initialCost
  let Hf := costHamiltonian finalCost
  let H (u : ℝ) := (1 - u / T) • H₀ + (u / T) • Hf
  let A := fun u => Complex.I • H u
  let Δ : ℝ := T / r
  let C := Δ * (‖Hf - H₀‖ / r) + Δ ^ 2 * ‖H₀‖ * ‖Hf‖
  have h₀ := initialHamiltonian_hermitian initialCost
  have hf := costHamiltonian_hermitian finalCost
  have hH : Continuous H := by dsimp [H]; fun_prop
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hHerm (u : ℝ) : (H u).IsHermitian :=
    (h₀.smul (k := (1 - u / T : ℝ)) (by simp [IsSelfAdjoint])).add
      (hf.smul (k := (u / T : ℝ)) (by simp [IsSelfAdjoint]))
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hΔ : 0 ≤ Δ := div_nonneg hT.le hr'.le
  have hgrid : (r : ℝ) * Δ = T := by dsimp [Δ]; field_simp
  have hpref (k : ℕ) (hk : k ≤ r) :
      ‖orderedEvolution A 0 ((k : ℝ) * Δ) -
        (adiabaticGateWord initialCost finalCost T r k).prod‖ ≤ (k : ℝ) * C := by
    induction k with
    | zero => simp [adiabaticGateWord]
    | succ k ih =>
      let a := (k : ℝ) * Δ
      let b := ((k + 1 : ℕ) : ℝ) * Δ
      let s : ℝ := ((k + 1 : ℕ) : ℝ) / r
      let L := (1 - s) • H₀
      let R := s • Hf
      have hs0 : 0 ≤ s := by dsimp [s]; positivity
      have hs1 : s ≤ 1 := (div_le_one hr').mpr (by exact_mod_cast hk)
      have hba : b - a = Δ := by dsimp [a, b]; push_cast; ring
      have hab : a ≤ b := by linarith
      have hb : b / T = s := by dsimp [b, Δ, s]; field_simp
      have hbH : H b = L + R := by simp [H, hb, L, R]
      have hL : L.IsHermitian := h₀.smul (k := (1 - s : ℝ)) (by simp [IsSelfAdjoint])
      have hR : R.IsHermitian := hf.smul (k := s) (by simp [IsSelfAdjoint])
      have hLnorm : ‖L‖ ≤ ‖H₀‖ := by
        dsimp [L]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs1)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      have hRnorm : ‖R‖ ≤ ‖Hf‖ := by
        dsimp [R]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        exact mul_le_of_le_one_left (norm_nonneg _) hs1
      have hvar (u : ℝ) (hu : u ∈ Set.Ioc a b) : ‖H u - H b‖ ≤ ‖Hf - H₀‖ / r := by
        have he : H u - H b = ((u - b) / T) • (Hf - H₀) := by
          simp only [H, sub_div, smul_sub, sub_smul, one_smul]
          abel
        have hdb : b - u ≤ Δ := by linarith [hu.1.le]
        rw [he, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hT,
          abs_of_nonpos (sub_nonpos.mpr hu.2), neg_sub,
          show ‖Hf - H₀‖ / (r : ℝ) = (Δ / T) * ‖Hf - H₀‖ by dsimp [Δ]; field_simp]
        gcongr
      have hfreeze := right_frozen_error H hH hHerm hab hvar
      rw [hba, hbH] at hfreeze
      have hsplit := (split_step_error L R hL hR Δ).trans
        (show Δ ^ 2 * ‖L‖ * ‖R‖ ≤ Δ ^ 2 * ‖H₀‖ * ‖Hf‖ by gcongr)
      let U := HamiltonianEvolution L Δ * HamiltonianEvolution R Δ
      have hlocal : ‖orderedEvolution A a b - U‖ ≤ C :=
        (norm_sub_le_norm_sub_add_norm_sub _ (HamiltonianEvolution (L + R) Δ) _).trans
          (add_le_add hfreeze hsplit)
      have hU : ‖U‖ ≤ 1 :=
        l2_norm_unitary_le_one
          ((Matrix.unitaryGroup (Reg n) ℂ).mul_mem (hamiltonianEvolution_unitary hL _)
            (hamiltonianEvolution_unitary hR _))
      have hprefix : ‖orderedEvolution A 0 a‖ ≤ 1 :=
        l2_norm_unitary_le_one (ordered_evolution_hermitian_unitary (Reg n) H hH hHerm 0 a)
      change ‖orderedEvolution A 0 b - (adiabaticGateWord initialCost finalCost T r (k + 1)).prod‖
        ≤ ((k + 1 : ℕ) : ℝ) * C
      rw [adiabaticGateWord_prod_succ, ← orderedEvolution_cocycle A hA 0 a b]
      change ‖orderedEvolution A a b * orderedEvolution A 0 a -
        U * (adiabaticGateWord initialCost finalCost T r k).prod‖ ≤ _
      have hi := ih (Nat.le_of_succ_le hk)
      calc
        _ ≤ ‖orderedEvolution A a b - U‖ * ‖orderedEvolution A 0 a‖ +
            ‖U‖ * ‖orderedEvolution A 0 a - (adiabaticGateWord initialCost finalCost T r k).prod‖ :=
          l2_norm_mul_sub_mul_le _ _ _ _
        _ ≤ C + (k : ℝ) * C := by
          apply add_le_add
          · exact (mul_le_of_le_one_right (norm_nonneg _) hprefix).trans hlocal
          · exact (mul_le_of_le_one_left (norm_nonneg _) hU).trans hi
        _ = _ := by push_cast; ring
  have h := hpref r le_rfl
  rw [hgrid] at h
  change ‖orderedEvolution A 0 T - (adiabaticGateWord initialCost finalCost T r r).prod‖ ≤ _
  refine h.trans_eq ?_
  dsimp [C, Δ]
  field_simp
  rfl

/-- Positive tolerance determines a sufficient grid size. The counted word has four
register-level gates per segment, including both exact diagonal phases. -/
theorem adiabaticGateWord_budget {n : ℕ} (initialCost finalCost : Reg n → ℝ)
    {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    let H₀ := initialHamiltonian initialCost
    let Hf := costHamiltonian finalCost
    let scale := T * ‖Hf - H₀‖ + T ^ 2 * ‖H₀‖ * ‖Hf‖
    ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ scale / ε + 1 ∧
      (adiabaticGateWord initialCost finalCost T r r).length = 4 * r ∧
      ‖orderedEvolution (fun u => Complex.I • ((1 - u / T) • H₀ + (u / T) • Hf)) 0 T -
        (adiabaticGateWord initialCost finalCost T r r).prod‖ ≤ ε := by
  dsimp only
  let H₀ := initialHamiltonian initialCost
  let Hf := costHamiltonian finalCost
  let scale := T * ‖Hf - H₀‖ + T ^ 2 * ‖H₀‖ * ‖Hf‖
  let r := max 1 ⌈scale / ε⌉₊
  have hpos : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hn : 0 ≤ scale / ε := by dsimp [scale]; positivity
  have hsmall : (r : ℝ) ≤ scale / ε + 1 := by
    change ((max 1 ⌈scale / ε⌉₊ : ℕ) : ℝ) ≤ _
    rw [Nat.cast_max, Nat.cast_one, max_le_iff]
    exact ⟨by linarith, (Nat.ceil_lt_add_one hn).le⟩
  have hlarge : scale / ε ≤ (r : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_right 1 ⌈scale / ε⌉₊))
  have htol : scale / (r : ℝ) ≤ ε := by
    have hr' : (0 : ℝ) < r := by exact_mod_cast hpos
    apply (div_le_iff₀ hr').mpr
    simpa [mul_comm] using (div_le_iff₀ hε).mp hlarge
  exact ⟨r, hpos, hsmall, adiabaticGateWord_length _ _ _ _ _,
    (adiabaticGateWord_error initialCost finalCost hT hpos).trans htol⟩

/-- A uniform bound on the diagonal entries bounds the cost Hamiltonian in operator norm. -/
private theorem costHamiltonian_norm_le {n : ℕ} (cost : Reg n → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hcost : ∀ z, |cost z| ≤ M) :
    ‖costHamiltonian cost‖ ≤ M := by
  rw [costHamiltonian, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hM).mpr (fun z => by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hcost z)

/-- For a linear bound on the initial costs and a degree-`d` bound on the final costs, the
word reaches tolerance `ε` within the Section 4 step scale, for at least one qubit and
total time at least one. The elementary synthesis cost of a phase gate is not included. -/
theorem adiabaticGateWord_polynomial_budget {n d : ℕ}
    (initialCost finalCost : Reg n → ℝ) {T K ε : ℝ}
    (hn : 1 ≤ n) (hT : 1 ≤ T) (hK : 0 ≤ K) (hε : 0 < ε)
    (hInitial : ∀ z, |initialCost z| ≤ n)
    (hFinal : ∀ z, |finalCost z| ≤ K * (n : ℝ) ^ d) :
    ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ T ^ 2 * (1 + 2 * K) * (n : ℝ) ^ (d + 1) / ε + 1 ∧
      (adiabaticGateWord initialCost finalCost T r r).length = 4 * r ∧
      ‖orderedEvolution (fun u => Complex.I •
          ((1 - u / T) • initialHamiltonian initialCost + (u / T) • costHamiltonian finalCost)) 0 T -
        (adiabaticGateWord initialCost finalCost T r r).prod‖ ≤ ε := by
  let H₀ := initialHamiltonian initialCost
  let Hf := costHamiltonian finalCost
  have h₀ : ‖H₀‖ ≤ (n : ℝ) := by
    dsimp [H₀, initialHamiltonian]
    rw [CStarRing.norm_mul_coe_unitary _ ⟨_, hadamardN_unitary n⟩,
      CStarRing.norm_coe_unitary_mul ⟨_, hadamardN_unitary n⟩]
    exact costHamiltonian_norm_le initialCost (Nat.cast_nonneg _) hInitial
  have hf : ‖Hf‖ ≤ K * (n : ℝ) ^ d :=
    costHamiltonian_norm_le finalCost (by positivity) hFinal
  have hdiff : ‖Hf - H₀‖ ≤ K * (n : ℝ) ^ d + n :=
    (norm_sub_le _ _).trans (add_le_add hf h₀)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPow : (n : ℝ) ≤ (n : ℝ) ^ (d + 1) := by
    calc
      (n : ℝ) = 1 * n := (one_mul _).symm
      _ ≤ (n : ℝ) ^ d * n := mul_le_mul_of_nonneg_right (one_le_pow₀ hn') (Nat.cast_nonneg _)
      _ = _ := (pow_succ _ _).symm
  have hdPow : (n : ℝ) ^ d ≤ (n : ℝ) ^ (d + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (by positivity) hn'
  have hT2 : T ≤ T ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hT) (show 0 ≤ T by linarith)]
  have hbound :
      T * ‖Hf - H₀‖ + T ^ 2 * ‖H₀‖ * ‖Hf‖ ≤
        T ^ 2 * (1 + 2 * K) * (n : ℝ) ^ (d + 1) := by
    calc
      _ ≤ T * (K * (n : ℝ) ^ d + n) + T ^ 2 * n * (K * (n : ℝ) ^ d) := by
        gcongr
      _ ≤ T ^ 2 * (K * (n : ℝ) ^ (d + 1) + (n : ℝ) ^ (d + 1)) +
          T ^ 2 * n * (K * (n : ℝ) ^ d) := by gcongr
      _ = _ := by rw [pow_succ]; ring
  obtain ⟨r, hr, hstep, hlength, herr⟩ :=
    adiabaticGateWord_budget initialCost finalCost (lt_of_lt_of_le zero_lt_one hT) hε
  exact ⟨r, hr, hstep.trans (add_le_add (div_le_div_of_nonneg_right hbound hε.le) (le_refl 1)),
    hlength, herr⟩

end Qatlib.Papers.AdiabPower02.MainResults
