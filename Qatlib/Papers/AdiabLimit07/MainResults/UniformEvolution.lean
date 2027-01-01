/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Mathlib.Analysis.Calculus.Deriv.Prod
public import Qatlib.Papers.AdiabLimit07.MainResults.FinalSpectrumRuntime

@[expose] public section

/-!
# Probability bounds at both ends of an adiabatic interpolation

An `Interpolation` packages the two spectral partitions and the coordinatewise initial
value problem in Eqs. (9)–(16) of [IoannouMosca2008]. Only the range of the schedule on
the time interval matters. Both endpoint estimates hold even when the chosen spectral
block fills the register, since they avoid division by the complementary dimension.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabLimit07.MainResults

open Matrix
open Qatlib.Foundations.PureStateMath

variable {n : ℕ}

/-- A Hermitian Schrödinger equation preserves normalization on the interval of the IVP.
No differentiability or norm constraint is needed outside that interval. -/
theorem SchrodingerIVP.normalized_of_hermitian
    {H : ℝ → Matrix (Reg n) (Reg n) ℂ} {ψ : ℝ → QState (Reg n)} {T : ℝ}
    (h : SchrodingerIVP H ψ T) (hH : ∀ t ∈ Set.Icc 0 T, (H t).IsHermitian)
    (h₀ : Normalized (ψ 0)) : ∀ t ∈ Set.Icc 0 T, Normalized (ψ t) := by
  intro t ht
  have hd (u : ℝ) (hu : u ∈ Set.Icc 0 T) : HasDerivAt (fun s => nrmSq (ψ s)) 0 u :=
    nrmSq_hasDeriv_zero_at (H u) (fun i j => congrFun (congrFun (hH u hu).eq i) j)
      ψ u (hasDerivAt_pi.mpr (h u hu))
  have bound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => nrmSq (ψ s)) (f' := fun _ => (0 : ℝ)) (s := Set.Icc (0 : ℝ) T)
    (x := 0) (y := t) (C := 0)
    (fun u hu => (hd u hu).hasDerivWithinAt) (fun _ _ => by simp)
    (convex_Icc 0 T) (Set.left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  have heq : nrmSq (ψ t) = nrmSq (ψ 0) := by
    apply sub_eq_zero.mp
    exact norm_le_zero_iff.mp (by simpa using bound)
  exact heq.trans h₀

/-- A Hadamard-diagonal Hamiltonian specified by its real energy at every label. -/
def hadamardDiagonal (f : Reg n → ℝ) : Matrix (Reg n) (Reg n) ℂ :=
  HadamardN n * diagonal (fun x => (f x : ℂ)) * (HadamardN n)ᴴ

/-- Real diagonal energies in the Hadamard basis determine a Hermitian matrix. -/
theorem hadamardDiagonal_isHermitian (f : Reg n → ℝ) : (hadamardDiagonal f).IsHermitian := by
  have hd : (diagonal fun z => (f z : ℂ)).IsHermitian :=
    isHermitian_diagonal_iff.mpr fun _ => by simp [IsSelfAdjoint, RCLike.star_def]
  show (hadamardDiagonal f)ᴴ = _
  rw [hadamardDiagonal, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul,
    hd.eq, Matrix.mul_assoc]

/-- A computational basis ket is an eigenvector of a diagonal energy matrix. -/
theorem computational_eigenvector (f : Reg n → ℝ) (x : Reg n) :
    diagonal (fun z => (f z : ℂ)) *ᵥ Ket x = (f x : ℂ) • Ket x := by
  rw [show diagonal (fun z => (f z : ℂ)) *ᵥ Ket x = _ from
    applyGate_diagonal (fun z => (f z : ℂ)) (Ket x)]
  funext y
  by_cases hy : y = x
  · subst y
    simp
  · simp [Ket, hy]

/-- A Hadamard column is an eigenvector of the Hamiltonian diagonal in that basis. -/
theorem hadamardDiagonal_eigenvector (f : Reg n → ℝ) (x : Reg n) :
    hadamardDiagonal f *ᵥ ApplyGate (HadamardN n) (Ket x) =
      (f x : ℂ) • ApplyGate (HadamardN n) (Ket x) := by
  have hu := Matrix.mem_unitaryGroup_iff'.mp (hadamardN_unitary n)
  rw [Matrix.star_eq_conjTranspose] at hu
  unfold hadamardDiagonal ApplyGate
  rw [mulVec_mulVec, Matrix.mul_assoc, hu, Matrix.mul_one, ← mulVec_mulVec,
    computational_eigenvector, mulVec_smul]

/-- Data of a uniform-start interpolation of the two Hamiltonians in the paper.
The energy sequences are strictly increasing, so distinct labels have distinct
energies. The trajectory need only solve the equation on `[0,T]`. -/
structure Interpolation (n : ℕ) where
  /-- Number of Hadamard spectral labels other than label zero. -/
  q : ℕ
  /-- Number of computational spectral labels other than label zero. -/
  p : ℕ
  /-- Hadamard energy levels. -/
  F : Fin (q + 1) → ℝ
  /-- Computational energy levels. -/
  E : Fin (p + 1) → ℝ
  /-- Hadamard partition. -/
  Q : Reg n → Fin (q + 1)
  /-- Computational partition, with solutions at label zero. -/
  P : Reg n → Fin (p + 1)
  /-- Strict ordering of the initial energies. -/
  strictF : StrictMono F
  /-- Strict ordering of the final energies. -/
  strictE : StrictMono E
  /-- Ground energy of the initial Hamiltonian. -/
  F_zero : F 0 = 0
  /-- Ground energy of the final Hamiltonian. -/
  E_zero : E 0 = 0
  /-- The uniform state is an initial ground state. -/
  ground : Q (ZeroStr n) = 0
  /-- Total runtime. -/
  T : ℝ
  /-- Nonnegative runtime. -/
  time : 0 ≤ T
  /-- Interpolation schedule. -/
  s : ℝ → ℝ
  /-- The schedule stays between the two endpoints during the evolution. -/
  schedule : Set.MapsTo s (Set.Icc 0 T) (Set.Icc 0 1)
  /-- State in computational coordinates. -/
  ψ : ℝ → QState (Reg n)
  /-- Uniform initialization. -/
  start : InitialUniform ψ
  /-- Equation (15) on the time interval. -/
  equation : SchrodingerIVP (fun t =>
    genHamiltonian (s t) (hadamardHamiltonian F Q) (computationalHamiltonian E P)) ψ T

namespace Interpolation

variable (a : Interpolation n)

/-- The solution probability at the specified time. -/
def success : ℝ := solutionProb a.P (a.ψ a.T)

/-- The number of solutions, as a real for use in analytic estimates. -/
def solutions : ℝ := (solutionSet a.P).card

/-- Maximum initial energy. -/
def maxF : ℝ := a.F (Fin.last a.q)

/-- Maximum final energy. -/
def maxE : ℝ := a.E (Fin.last a.p)

/-- The IVP and initial condition already imply normalization at every relevant time. -/
theorem normalized : ∀ t ∈ Set.Icc 0 a.T, Normalized (a.ψ t) := by
  apply a.equation.normalized_of_hermitian
  · intro t _
    have hF : (hadamardHamiltonian a.F a.Q).IsHermitian :=
      hadamardDiagonal_isHermitian fun z => a.F (a.Q z)
    have hE : (computationalHamiltonian a.E a.P).IsHermitian :=
      isHermitian_diagonal_iff.mpr fun _ => by simp [IsSelfAdjoint, RCLike.star_def]
    exact (hF.smul (show IsSelfAdjoint (1 - a.s t) by simp [IsSelfAdjoint])).add
      (hE.smul (show IsSelfAdjoint (a.s t) by simp [IsSelfAdjoint]))
  · rw [show a.ψ 0 = initialUniform n from a.start]
    exact normalized_uniform (by positivity)

private def extend (t : ℝ) : ℝ := if t ∈ Set.Icc 0 a.T then a.s t else 0

private theorem bounds (t : ℝ) : a.extend t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold extend
  split
  · exact a.schedule ‹_›
  · exact ⟨le_rfl, zero_le_one⟩

private theorem extended : SchrodingerIVP (fun t =>
    genHamiltonian (a.extend t) (hadamardHamiltonian a.F a.Q)
      (computationalHamiltonian a.E a.P)) a.ψ a.T := by
  intro t ht x
  simpa only [extend, ite_eq_left ht] using a.equation t ht x

/-- For any initial spectral block, the successful mass times `√N` is bounded by
the uniform starting contribution plus the integrated probability flow of Eq. (20).
This form of Eq. (21) applies to zero energy and zero complement as well. -/
theorem initial_tradeoff (K : Fin (a.q + 1)) :
    a.success * Real.sqrt ((2 : ℝ) ^ n) ≤
      a.solutions / Real.sqrt ((2 : ℝ) ^ n) +
        2 * a.solutions * a.maxF * eigenspaceComplementDim a.Q K * a.T := by
  have flow := probability_flow_bound a.F a.Q a.E a.P K a.strictF.monotone
    a.F_zero.ge a.maxF (fun k => a.strictF.monotone (Fin.le_last k)) a.extend
    (fun t => (a.bounds t).1) (fun t => (a.bounds t).2) a.ψ a.T a.extended a.normalized
  have diff := abs_sub_le_of_deriv_bound
    (p := fun u => solutionProb a.P (a.ψ u)) a.time
    (fun _ ht => (hasDerivAt_solutionProb a.P a.extended ht).differentiableAt) flow
  have h := (le_abs_self _).trans diff
  rw [show a.ψ 0 = initialUniform n from a.start, solutionProb_initialUniform] at h
  have hs : 0 < Real.sqrt ((2 : ℝ) ^ n) := by positivity
  have hN : Real.sqrt ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ n := Real.sq_sqrt (by positivity)
  unfold success solutions
  simp only [Nat.cast_ofNat] at h
  rw [div_mul_eq_mul_div] at h
  rw [le_div_iff₀ hs] at h
  rw [sub_mul] at h
  have hdiv : ((solutionSet a.P).card : ℝ) / (2 : ℝ) ^ n * Real.sqrt ((2 : ℝ) ^ n) =
      ((solutionSet a.P).card : ℝ) / Real.sqrt ((2 : ℝ) ^ n) := by
    field_simp
    rw [hN]
  rw [hdiv] at h
  linarith only [h]

/-- The final spectral complement limits the loss of overlap with the uniform
state, hence also the probability of the solution block. The estimate uses
the same IVP and runtime as `initial_tradeoff`. -/
theorem final_tradeoff (J : Fin (a.p + 1)) :
    a.success * Real.sqrt ((2 : ℝ) ^ n) ≤
      a.solutions + 2 * a.solutions * a.maxE * eigenspaceComplementDim a.P J * a.T := by
  have h := final_spectrum_success_bound a.F a.Q a.E a.P J a.strictE.monotone
    a.E_zero.ge a.maxE (fun j => a.strictE.monotone (Fin.le_last j)) a.extend
    (fun t => (a.bounds t).1) (fun t => (a.bounds t).2) a.ψ a.T a.time a.extended
    a.normalized a.start
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h
  unfold success solutions
  linarith only [h]

end Interpolation

end Qatlib.Papers.AdiabLimit07.MainResults
