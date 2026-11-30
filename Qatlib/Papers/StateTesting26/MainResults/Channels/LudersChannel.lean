/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StateTesting26.MainResults.Model.StateModel
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Lüders channels and the single-register induced channel

[WadhwaChen2026StateTesting], Section 6.1, describes a measurement through the
channels it induces. This module fixes the two objects that the lemmas of that
section use, in the model of
`Qatlib.Papers.StateTesting26.MainResults.Model.StateModel`.

* `ProjMeasOn ι r` is a projective measurement: `r` mutually orthogonal rank-one
  projectors on `ι` that sum to the identity.
* `ludersOn M` is its Lüders channel `X ↦ ∑_x Π_x X Π_x`. Definition 6.9 of the
  paper defines the Lüders channel of a measurement with rank-one effects
  `M_x` by `H(ρ) = ∑_x tr(M_x ρ) M̂_x`. For a rank-one projector both
  expressions agree, because `Π X Π = tr(Π X) Π`; so `ludersOn` is the
  paper's channel restricted to projective measurements.
* `tensorFirstRegister V ρ m` is `V ⊗ ρ^{⊗ m}` on `m + 1` registers, with `V`
  on the first register.
* `inducedChannel M hd V` is the single-register channel of Definition 6.11,
  Eq. (6.13), for the one pair of registers `j = k = 1` and for the Lüders
  channel of `M`: with `t = m + 1` it is
  `V ↦ tr_{[t] ∖ {1}} (H(V ⊗ ρ_mm^{⊗ (t − 1)}))`, with the partial trace over
  the last `t − 1` registers written as `reduceFirst`.

Lemmas 6.12, 6.13 and 6.15 concern the average `H̃ = t⁻² ∑_{j,k} H̃_{j,k}`
over all pairs of registers. Lemma 6.13 also assumes a Schur-refined
measurement. For the computational-basis measurement on two qubits
(`d = 2`, `m = 1`), the `(1,1)` component keeps the diagonal of `V` and
sets the off-diagonal entries to zero. The traceless diagonal matrix with
entries `1` and `-1` is fixed, so the analogue of Eq. (6.26) for this single
component fails. The proof of Lemma 6.15 expands the squared trace
of the register average, as in Eqs. (6.28)–(6.35).

The spectral results of Lemma 6.10, the averaged-channel results of
Lemmas 6.12, 6.13 and 6.15, and the Rademacher bound of Lemma 6.16 remain open.
-/

set_option autoImplicit false

open scoped BigOperators ComplexOrder

namespace Qatlib.Papers.StateTesting26.MainResults.Channels

open Qatlib.Papers.StateTesting26.MainResults.Model

noncomputable section

/-- A projective measurement on a finite-dimensional space `ι`: a finite
family of mutually orthogonal rank-one projectors summing to the identity. -/
structure ProjMeasOn (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ) where
  /-- The measurement projectors. -/
  proj : Fin r → Matrix ι ι ℂ
  /-- Each projector is a rank-one projector. -/
  isproj : ∀ i, IsPureProjOn (proj i)
  /-- Distinct projectors are orthogonal. -/
  orthogonal : ∀ i j, i ≠ j → proj i * proj j = 0
  /-- The projectors sum to the identity. -/
  complete : ∑ i, proj i = 1

/-- The Lüders channel associated with a projective measurement:
`X ↦ ∑_x Π_x X Π_x`. -/
def ludersOn {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (M : ProjMeasOn ι r)
    (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ i, M.proj i * X * M.proj i

/-- `V ⊗ ρ^{⊗ m}` on `m + 1` registers, with `V` on the first register and `ρ`
on each of the remaining `m` registers. With `ρ = ρ_mm` this is the operator
on which the Lüders channel acts in Definition 6.11 of the paper. -/
def tensorFirstRegister {d m : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (m + 1) → Fin d) (Fin (m + 1) → Fin d) ℂ :=
  fun i j => V (i 0) (j 0) * ∏ a : Fin m, ρ (i (Fin.succ a)) (j (Fin.succ a))

/-- The single-register induced channel of Definition 6.11 of the paper for the
pair `j = k = 1`: `H̃_{1,1}(V) = tr_{[t] ∖ {1}} (H(V ⊗ ρ_mm^{⊗ (t − 1)}))` with
`t = m + 1`, `H` the Lüders channel of `M` and `ρ_mm` the maximally mixed
state. This is one component of the averaged channel `H̃` for which Lemmas
6.12, 6.13 and 6.15 of the paper are stated; see the module description. -/
def inducedChannel {d m r : ℕ} (M : ProjMeasOn (Fin (m + 1) → Fin d) r) (hd : 0 < d)
    (V : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  reduceFirst (ludersOn M (tensorFirstRegister V (maximallyMixed d hd).m))

/-! ## The measurement in the standard basis -/

/-- The rank-one projector onto a standard basis vector `u`: the diagonal
matrix whose only nonzero entry is a one at `u`. -/
def stdBasisProj {ι : Type*} [DecidableEq ι] (u : ι) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun x => if x = u then 1 else 0)

/-- The projective measurement in the standard basis of `ι`: one rank-one
projector onto each basis vector. -/
def stdBasisMeas (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ProjMeasOn ι (Fintype.card ι) where
  proj i := stdBasisProj ((Fintype.equivFin ι).symm i)
  isproj i := by
    show IsPureProjOn (stdBasisProj ((Fintype.equivFin ι).symm i))
    refine ⟨?_, ?_, ?_⟩
    · rw [stdBasisProj, Matrix.posSemidef_diagonal_iff]
      intro x
      by_cases hx : x = (Fintype.equivFin ι).symm i
      · simp [hx]
      · simp [hx]
    · rw [stdBasisProj, Matrix.diagonal_mul_diagonal]
      congr 1
      funext x
      by_cases hx : x = (Fintype.equivFin ι).symm i
      · simp [hx]
      · simp [hx]
    · rw [stdBasisProj, Matrix.trace_diagonal]
      simp
  orthogonal i j h := by
    have hu : (Fintype.equivFin ι).symm i ≠ (Fintype.equivFin ι).symm j :=
      (Fintype.equivFin ι).symm.injective.ne h
    show stdBasisProj ((Fintype.equivFin ι).symm i) *
      stdBasisProj ((Fintype.equivFin ι).symm j) = 0
    simp only [stdBasisProj, Matrix.diagonal_mul_diagonal]
    refine Matrix.diagonal_eq_zero.mpr ?_
    funext x
    by_cases hx : x = (Fintype.equivFin ι).symm i
    · simp [hx, hu]
    · simp [hx]
  complete := by
    show ∑ i, stdBasisProj ((Fintype.equivFin ι).symm i) = 1
    ext a b
    rw [Matrix.sum_apply]
    simp only [stdBasisProj, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true]
      rw [Fintype.sum_equiv (Fintype.equivFin ι).symm
          (fun i => if a = (Fintype.equivFin ι).symm i then (1 : ℂ) else 0)
          (fun u => if a = u then (1 : ℂ) else 0) (fun _ => rfl)]
      simp
    · simp only [ite_eq_right hab, Finset.sum_const_zero]

/-- The Lüders channel of the measurement in the standard basis is the
completely dephasing channel: it keeps the diagonal entries of `X` and kills
every off-diagonal entry. -/
theorem ludersOn_stdBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    (a b : ι) : ludersOn (stdBasisMeas ι) X a b = if a = b then X a a else 0 := by
  have hrow : ∀ (u c : ι),
      (∑ d : ι, stdBasisProj u a d * X d c) = if a = u then X a c else 0 := by
    intro u c
    rw [Finset.sum_eq_single a]
    · simp [stdBasisProj]
    · intro d _ hd
      simp [stdBasisProj, Ne.symm hd]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hmid : ∀ (u : ι),
      (∑ c : ι, (if a = u then X a c else 0) * stdBasisProj u c b) =
        if a = u ∧ b = u then X a b else 0 := by
    intro u
    by_cases hau : a = u
    · subst hau
      simp only [ite_true]
      rw [Finset.sum_eq_single b]
      · simp [stdBasisProj]
      · intro c _ hc
        simp [stdBasisProj, hc]
      · intro h
        exact absurd (Finset.mem_univ b) h
    · simp only [ite_eq_right hau]
      simp [hau]
  simp only [ludersOn]
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, stdBasisMeas, hrow, hmid]
  rw [Fintype.sum_equiv (Fintype.equivFin ι).symm
      (fun i => if a = (Fintype.equivFin ι).symm i ∧ b = (Fintype.equivFin ι).symm i then X a b
        else 0)
      (fun u => if a = u ∧ b = u then X a b else 0) (fun _ => rfl)]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hc
      simp [Ne.symm hc]
    · intro h
      exact absurd (Finset.mem_univ a) h
  · rw [ite_eq_right hab, Finset.sum_eq_zero]
    intro u _
    have h : ¬ (a = u ∧ b = u) := fun ⟨h1, h2⟩ => hab (h1.trans h2.symm)
    simp [h]

/-- The maximally mixed state of the model layer is the scalar matrix with
entry `1/d` on the diagonal. -/
private theorem maximallyMixed_apply (d : ℕ) (hd : 0 < d) (x y : Fin d) :
    (maximallyMixed d hd).m x y = if x = y then ((d : ℂ)⁻¹) else 0 := by
  have h : (maximallyMixed d hd).m = Matrix.scalar (Fin d) ((d : ℝ)⁻¹ : ℂ) := by
    simp only [maximallyMixed, MState.uniform, MState.m, MState.coe_ofClassical,
      HermitianMat.diagonal_mat]
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal, ProbDistribution.uniform_def, Fintype.card_fin,
      one_div]
  rw [h]
  simp [Matrix.scalar_apply, Matrix.diagonal_apply]

/-- Diagonal entry of `V ⊗ ρ_mm^{⊗ m}`: the diagonal entry of `V`, scaled by
`m` factors of `1/d`. -/
private theorem tensorFirstRegister_maximallyMixed_diag {d m : ℕ} (hd : 0 < d)
    (V : Matrix (Fin d) (Fin d) ℂ) (u : Fin (m + 1) → Fin d) :
    tensorFirstRegister V (maximallyMixed d hd).m u u = V (u 0) (u 0) * ((d : ℂ)⁻¹) ^ m := by
  simp only [tensorFirstRegister, maximallyMixed_apply, ite_true, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- For the measurement in the standard basis, the single component
`inducedChannel = H̃_{1,1}` is the completely dephasing channel on `d` levels:
it keeps the diagonal of `V` and kills every off-diagonal entry. -/
theorem inducedChannel_stdBasis {d m : ℕ} (hd : 0 < d) (V : Matrix (Fin d) (Fin d) ℂ) :
    inducedChannel (stdBasisMeas (Fin (m + 1) → Fin d)) hd V =
      fun i j => if i = j then V i i else 0 := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hd
  funext i j
  simp only [inducedChannel, ludersOn_stdBasis, reduceFirst,
    tensorFirstRegister_maximallyMixed_diag, Fin.cons_zero]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rw [mul_comm ((d : ℂ) ^ m) (V i i * ((d : ℂ)⁻¹) ^ m), mul_assoc, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero m hdC), mul_one]
  · rw [ite_eq_right hij, Finset.sum_eq_zero]
    intro k _
    simp only [Fin.cons_inj]
    simp [hij]

/-- The traceless diagonal matrix with entries `1` and `-1` on two levels. -/
def signDiag : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]

/-- `signDiag` is Hermitian. -/
theorem signDiag_isHermitian : signDiag.IsHermitian :=
  Matrix.isHermitian_diagonal_of_self_adjoint (![1, -1] : Fin 2 → ℂ)
    (isSelfAdjoint_iff.mpr (by funext i; fin_cases i <;> simp))

/-- `signDiag` is traceless. -/
theorem signDiag_trace : signDiag.trace = 0 := by
  simp [signDiag, Matrix.trace_diagonal]

/-- On two registers of two levels, the component of the standard-basis
measurement fixes the traceless Hermitian matrix `signDiag`: `signDiag` is an
eigenvector with eigenvalue one. -/
theorem signDiag_inducedChannel_stdBasis :
    inducedChannel (d := 2) (m := 1) (stdBasisMeas (Fin 2 → Fin 2)) (by norm_num) signDiag =
      signDiag := by
  rw [inducedChannel_stdBasis (by norm_num)]
  ext i j
  simp [signDiag, Matrix.diagonal_apply]

/-- `tr(signDiag²) = 2`. -/
theorem signDiag_mul_self_trace : (signDiag * signDiag).trace = 2 := by
  simp only [Matrix.trace, signDiag, Fin.sum_univ_two]
  norm_num

/-- Replacing the average in Eq. (6.26) by the single component gives a
false bound. For the traceless
Hermitian matrix `A = signDiag` and `t = m + 1 = 2` registers, the component
gives `tr(A · H̃_{1,1}(A)) = 2`, whereas Eq. (6.26) of the paper, which
concerns the averaged channel, would bound it by `t⁻¹ tr(A²) = 1`. -/
theorem inducedChannel_stdBasis_violates_trace_bound :
    ¬ (((signDiag * inducedChannel (d := 2) (m := 1) (stdBasisMeas (Fin 2 → Fin 2))
        (by norm_num) signDiag).trace : ℂ).re ≤
      (1 / (2 : ℝ)) * ((signDiag * signDiag).trace : ℂ).re) := by
  rw [signDiag_inducedChannel_stdBasis, signDiag_mul_self_trace]
  norm_num

end
end Qatlib.Papers.StateTesting26.MainResults.Channels
