/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabLimit07.MainResults.EnergyScale

@[expose] public section

/-!
# Binary search with a growing energy scale

Equations (9)–(16) of [IoannouMosca2008] allow the energies and schedule to
depend on the register size. A binary instance can then have just one solution,
a single ground vector at each end, and large success in one unit of time.
Both complementary dimensions in the probability bounds are exactly one.
The construction leaves the energy factors in Eqs. (20), (21) and (30) intact.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabLimit07.MainResults

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped ContDiff

variable {n : ℕ}

-- In a rank-one perturbation of E times the identity, every eigenspace of
-- dimension at least two has eigenvalue E. This argument applies to arbitrary
-- orthonormal eigenvectors, independently of the supplied spectral labels.
private theorem no_large_pair {H : Matrix (Reg n) (Reg n) ℂ}
    (E : ℝ) (u : QState (Reg n))
    (h : ∀ v, ∃ b : ℂ, H *ᵥ v = (E : ℂ) • v - b • u) :
    ¬ TwoLargeEigenspaces H 2 := by
  rintro ⟨v, A, B, α, β, hv, _, hne, hA, hB, eA, eB⟩
  have large (S : Finset (Reg n)) (d : ℝ) (hS : (2 : ℝ) ≤ S.card)
      (he : ∀ i ∈ S, H *ᵥ v i = (d : ℂ) • v i) : E = d := by
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by exact_mod_cast hS)
    have diff (k : Reg n) (hk : k ∈ S) : ∃ b : ℂ, ((E : ℂ) - d) • v k = b • u := by
      obtain ⟨b, hb⟩ := h (v k)
      refine ⟨b, ?_⟩
      rw [sub_smul, ← he k hk, hb, sub_sub_cancel]
    obtain ⟨a, ha⟩ := diff i hi
    obtain ⟨b, hb⟩ := diff j hj
    have ei := congrArg (QInner (v i)) ha
    have ej := congrArg (QInner (v j)) hb
    have eij := congrArg (QInner (v i)) hb
    rw [inner_smul_right, hv, ite_eq_left rfl, mul_one, inner_smul_right] at ei ej
    rw [inner_smul_right, hv, ite_eq_right hij, mul_zero, inner_smul_right] at eij
    apply Complex.ofReal_injective
    apply sub_eq_zero.mp
    rcases mul_eq_zero.mp eij.symm with hzero | hzero
    · rw [ej, hzero, zero_mul]
    · rw [ei, hzero, mul_zero]
  exact hne ((large A α hA eA).symm.trans (large B β hB eB))

private def partition (w z : Reg n) : Fin 2 := if z = w then 0 else 1

private def levels (E : ℝ) (j : Fin 2) : ℝ := if j = 0 then 0 else E

private theorem strict_levels {E : ℝ} (hE : 0 < E) : StrictMono (levels E) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [levels]

private theorem ground_block (w : Reg n) : qBlock (partition w) 0 = {w} := by
  ext z
  simp [qBlock, partition]

private theorem excited_block (hn : 0 < n) (w : Reg n) :
    LargestBlock (partition w) 1 ∧ eigenspaceComplementDim (partition w) 1 = 1 := by
  have hb : qBlock (partition w) 1 = Finset.univ.erase w := by
    ext z
    by_cases hz : z = w <;> simp [qBlock, partition, hz]
  have hN : 1 < (2 : ℕ) ^ n :=
    one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hn.ne'
  constructor
  · intro j
    fin_cases j
    · change (qBlock (partition w) 0).card ≤ (qBlock (partition w) 1).card
      rw [ground_block, Finset.card_singleton, hb, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, card_reg]
      omega
    · exact le_rfl
  · rw [eigenspaceComplementDim, hb, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, card_reg, Nat.cast_sub hN.le, Nat.cast_one, Nat.cast_pow]
    ring

private theorem initial_matrix (n : ℕ) (E : ℝ) :
    hadamardHamiltonian (levels E) (partition (ZeroStr n)) = E • uniformSearchDriver n := by
  have he : (fun z : Reg n => (levels E (partition (ZeroStr n) z) : ℂ)) =
      E • (fun z => ((if z = ZeroStr n then 0 else 1 : ℝ) : ℂ)) := by
    ext z
    by_cases hz : z = ZeroStr n <;> simp [levels, partition, hz, ← Complex.coe_smul]
  rw [hadamardHamiltonian, he, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
  rfl

private theorem final_matrix (w : Reg n) (E : ℝ) :
    computationalHamiltonian (levels E) (partition w) = E • finalProjector 1 w := by
  ext x y
  rw [computationalHamiltonian, diagonal_apply, ← Complex.coe_smul, Matrix.smul_apply,
    smul_eq_mul, finalProjector_apply]
  by_cases hxy : x = y
  · subst y
    by_cases hx : x = w <;> simp [levels, partition, hx]
  · have h : ¬ (x = w ∧ y = w) := fun p => hxy (p.1.trans p.2.symm)
    simp [hxy, h]

/-- The single marked string, maximum energies and spectral multiplicities of
a binary instance. Each Hamiltonian has an excited block of codimension one,
and even in an arbitrary eigenbasis cannot have two distinct energies each
with two orthogonal eigenvectors. -/
def BinarySearchSpectrum (a : Interpolation n) (w : Reg n) (E : ℝ) : Prop :=
  a.q = 1 ∧ a.p = 1 ∧ a.maxF = E ∧ a.maxE = E ∧
  qBlock a.Q 0 = {ZeroStr n} ∧ solutionSet a.P = {w} ∧
  (∃ K, LargestBlock a.Q K ∧ eigenspaceComplementDim a.Q K = 1) ∧
  (∃ J, LargestBlock a.P J ∧ eigenspaceComplementDim a.P J = 1) ∧
  ¬ TwoLargeEigenspaces (hadamardHamiltonian a.F a.Q) 2 ∧
  ¬ TwoLargeEigenspaces (computationalHamiltonian a.E a.P) 2

/-- Realize a scaled search run in the two spectral partitions of Eq. (11),
preserving the trajectory, schedule, time and measured probability. -/
theorem binary_search_interpolation (hn : 0 < n) (w : Reg n) {E : ℝ} (hE : 0 < E)
    {s : ℝ → ℝ} (hs : Set.MapsTo s (Set.Icc 0 1) (Set.Icc 0 1))
    {ψ : ℝ → QState (Reg n)} (h₀ : InitialUniform ψ)
    (h : SchrodingerIVP (fun t => genHamiltonian (s t) (E • uniformSearchDriver n)
      (E • finalProjector 1 w)) ψ 1) :
    ∃ a : Interpolation n, BinarySearchSpectrum a w E ∧ a.T = 1 ∧ a.s = s ∧
      a.ψ = ψ ∧ a.success = BornProb (ψ 1) w := by
  let a : Interpolation n :=
    { q := 1, p := 1, F := levels E, E := levels E,
      Q := partition (ZeroStr n), P := partition w,
      strictF := strict_levels hE, strictE := strict_levels hE,
      F_zero := by simp [levels], E_zero := by simp [levels],
      ground := by simp [partition], T := 1, time := zero_le_one, s := s, schedule := hs,
      ψ := ψ, start := h₀, equation := by simpa only [initial_matrix, final_matrix] using h }
  refine ⟨a, ?_, rfl, rfl, rfl, ?_⟩
  · refine ⟨rfl, rfl, ?_, ?_, ground_block _, ground_block w,
      ⟨1, excited_block hn _⟩, ⟨1, excited_block hn w⟩, ?_, ?_⟩
    · simp [a, Interpolation.maxF, levels]
    · simp [a, Interpolation.maxE, levels]
    · change ¬ TwoLargeEigenspaces (hadamardHamiltonian (levels E)
        (partition (ZeroStr n))) 2
      rw [initial_matrix]
      apply no_large_pair E (initialUniform n)
      intro v
      refine ⟨(E : ℂ) * QInner (initialUniform n) v, ?_⟩
      rw [smul_mulVec, uniformSearchDriver_mulVec, ← Complex.coe_smul, smul_sub, mul_smul]
    · change ¬ TwoLargeEigenspaces (computationalHamiltonian (levels E) (partition w)) 2
      rw [final_matrix]
      apply no_large_pair E (Ket w)
      intro v
      refine ⟨(E : ℂ) * v w, ?_⟩
      rw [smul_mulVec, finalProjector_mulVec, Complex.ofReal_one, one_smul, ← Complex.coe_smul,
        smul_sub, mul_smul]
  · change solutionProb (partition w) (ψ 1) = _
    rw [solutionProb, show solutionSet (partition w) = {w} from ground_block w,
      Finset.sum_singleton]

/-- For every nonempty register and every desired positive tolerance there
is a smooth, nondecreasing, endpoint-preserving schedule with unit runtime
and success at least `1 - ε`. Both spectra have gap `π√N` between the unique
ground state and the entire excited space. The schedule may depend on the
register size and tolerance. -/
theorem smooth_unit_time_search (hn : 0 < n) (w : Reg n) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Interpolation n, BinarySearchSpectrum a w (Real.pi * Real.sqrt ((2 : ℝ) ^ n)) ∧
      a.T = 1 ∧ a.s 0 = 0 ∧ a.s 1 = 1 ∧ MonotoneOn a.s (Set.Icc 0 1) ∧ ContDiff ℝ ∞ a.s ∧
      1 - ε ≤ a.success := by
  let m := ⌈16 * uniformSearchTime n / ε⌉₊ + 1
  have hm : 16 * uniformSearchTime n ≤ ε * (m + 1) := by
    rw [mul_comm ε, ← div_le_iff₀ hε]
    refine (Nat.le_ceil _).trans ?_
    unfold m
    push_cast
    linarith
  obtain ⟨ψ, h₀, h, hsucc⟩ := unit_time_search w m hm
  obtain ⟨hs₀, hs₁, hmono, hrange, hdiff⟩ := midpointSchedule_spec m (Nat.succ_pos _)
  have hE : 0 < 2 * uniformSearchTime n := by unfold uniformSearchTime; positivity
  obtain ⟨a, hspec, ht, hs, _, hp⟩ := binary_search_interpolation hn w hE hrange h₀ h
  rw [show 2 * uniformSearchTime n = Real.pi * Real.sqrt ((2 : ℝ) ^ n) by
    unfold uniformSearchTime; ring] at hspec
  refine ⟨a, hspec, ht, ?_, ?_, ?_, ?_, hsucc.trans_eq hp.symm⟩ <;> rwa [hs]

end Qatlib.Papers.AdiabLimit07.MainResults
