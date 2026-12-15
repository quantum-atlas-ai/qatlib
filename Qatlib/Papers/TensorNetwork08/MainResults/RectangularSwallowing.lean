/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TensorNetwork08.MainResults.Lemma33
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

/-!
# Unitary implementation of rectangular swallowing operators

A swallowing operator can change the number of open edges. This module embeds its
rectangular matrix into a square workspace without changing the Euclidean operator
norm. It then constructs the unitary step of [AradLandau2010], Theorem 3.4, with
the normalized rectangular action in the zero-ancilla block. The prefix preparation
retains the scaled contraction for any sequence of compatible rectangular maps,
keeping the previously discarded amplitudes in orthogonal sectors. The workspace
uses disjoint input and output subspaces. The construction counts dilation macros,
and assumes the swallowing matrices are available without an elementary-gate
synthesis or graph-to-matrix compiler.

* [Fixed source](https://arxiv.org/pdf/0805.0040v3#page=11)
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.TensorNetwork08.MainResults

open Matrix Qatlib.Foundations.PureStateMath
open scoped BigOperators Matrix.Norms.L2Operator

section Rectangular

variable {I J : Type} [Fintype I] [Fintype J]

/-- Put a rectangular operator in the block from the input to the output subspace,
and set all other blocks to zero. -/
def squareWorkspace (A : Matrix J I ℂ) : Matrix (I ⊕ J) (I ⊕ J) ℂ :=
  Matrix.fromBlocks 0 0 A 0

/-- The zero-padded workspace action lands in the output subspace. -/
theorem squareWorkspace_mulVec (A : Matrix J I ℂ) (ψ : I ⊕ J → ℂ) :
    squareWorkspace A *ᵥ ψ = Sum.elim (0 : I → ℂ) (A *ᵥ (ψ ∘ Sum.inl)) := by
  simp [squareWorkspace, Matrix.fromBlocks_mulVec]

/-- The squared Euclidean norm splits into the contributions of the two subspaces. -/
private theorem norm_sq_sum (ψ : I ⊕ J → ℂ) :
    ‖WithLp.toLp 2 ψ‖ ^ 2 =
      ‖WithLp.toLp 2 (ψ ∘ Sum.inl)‖ ^ 2 + ‖WithLp.toLp 2 (ψ ∘ Sum.inr)‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]

/-- The input subspace projection has norm at most one. -/
private theorem norm_inputs_le (ψ : I ⊕ J → ℂ) :
    ‖WithLp.toLp 2 (ψ ∘ Sum.inl)‖ ≤ ‖WithLp.toLp 2 ψ‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_sum]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable [DecidableEq I] [DecidableEq J]

/-- Zero-padding a rectangular map preserves its Euclidean operator norm. -/
theorem norm_squareWorkspace (A : Matrix J I ℂ) :
    ‖squareWorkspace A‖ = ‖A‖ := by
  let T := (Matrix.toEuclideanLin (𝕜 := ℂ) (m := J) (n := I)).trans
    LinearMap.toContinuousLinearMap A
  let P := Matrix.toEuclideanCLM (n := I ⊕ J) (𝕜 := ℂ) (squareWorkspace A)
  have hT (x : EuclideanSpace ℂ I) : T x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl
  have hP (x : I ⊕ J → ℂ) :
      P (WithLp.toLp 2 x) = WithLp.toLp 2 (Sum.elim (0 : I → ℂ) (A *ᵥ (x ∘ Sum.inl))) := by
    rw [Matrix.toEuclideanCLM_toLp, squareWorkspace_mulVec]
  have hin (x : I → ℂ) :
      ‖WithLp.toLp 2 (Sum.elim x (0 : J → ℂ))‖ = ‖WithLp.toLp 2 x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [norm_sq_sum, Function.comp_def, Pi.zero_def]
  have hout (x : J → ℂ) :
      ‖WithLp.toLp 2 (Sum.elim (0 : I → ℂ) x)‖ = ‖WithLp.toLp 2 x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [norm_sq_sum, Function.comp_def, Pi.zero_def]
  change ‖P‖ = ‖T‖
  apply le_antisymm
  · refine P.opNorm_le_bound (norm_nonneg _) fun x => ?_
    change ‖P (WithLp.toLp 2 x.ofLp)‖ ≤ _
    rw [hP, hout, ← hT]
    exact (T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_inputs_le x.ofLp) (norm_nonneg _))
  · refine T.opNorm_le_bound (norm_nonneg _) fun x => ?_
    have h := P.le_opNorm (WithLp.toLp 2 (Sum.elim x.ofLp (0 : J → ℂ)))
    rw [hP, hout, hin] at h
    simpa [hT, Function.comp_def] using h


/-- A nonzero rectangular swallowing map admits a unitary macro. Its input is in the
first subspace with a zero ancilla, and the zero-ancilla output is supported on the
second subspace and scaled by the original rectangular operator norm. -/
theorem rectangular_swallowing_unitary (A : Matrix J I ℂ) (hA : A ≠ 0) :
    ∃ U : Matrix ((I ⊕ J) ⊕ (I ⊕ J)) ((I ⊕ J) ⊕ (I ⊕ J)) ℂ,
      U ∈ Matrix.unitaryGroup _ ℂ ∧
      ∀ ψ : I → ℂ,
        (U *ᵥ Sum.elim (Sum.elim ψ (0 : J → ℂ)) (0 : I ⊕ J → ℂ)) ∘ Sum.inl =
          Sum.elim (0 : I → ℂ) (((‖A‖⁻¹ : ℝ) : ℂ) • (A *ᵥ ψ)) := by
  have hP : squareWorkspace A ≠ 0 := by
    intro h
    apply hA
    ext j i
    exact congrFun (congrFun h (Sum.inr j)) (Sum.inl i)
  obtain ⟨U, S, hU, hact⟩ :=
    Qatlib.Papers.TensorNetwork08.MainResults.Lemma33.lemma3_3_unitary_dilation
      (squareWorkspace A) hP
  refine ⟨U, hU, fun ψ => ?_⟩
  rw [hact, norm_squareWorkspace, squareWorkspace_mulVec]
  funext x
  cases x <;> simp [Function.comp_def]

/-- The unitary step can prepare a normalized state from every normalized input while
encoding the claimed rectangular action. The result includes both ancilla branches. -/
theorem rectangular_swallowing_normalized (A : Matrix J I ℂ) (hA : A ≠ 0) :
    ∃ U : Matrix ((I ⊕ J) ⊕ (I ⊕ J)) ((I ⊕ J) ⊕ (I ⊕ J)) ℂ,
      U ∈ Matrix.unitaryGroup _ ℂ ∧
      ∀ ψ : I → ℂ, Normalized ψ →
        Normalized (U *ᵥ Sum.elim (Sum.elim ψ (0 : J → ℂ)) (0 : I ⊕ J → ℂ)) ∧
        (U *ᵥ Sum.elim (Sum.elim ψ (0 : J → ℂ)) (0 : I ⊕ J → ℂ)) ∘ Sum.inl =
          Sum.elim (0 : I → ℂ) (((‖A‖⁻¹ : ℝ) : ℂ) • (A *ᵥ ψ)) := by
  obtain ⟨U, hU, hact⟩ := rectangular_swallowing_unitary A hA
  refine ⟨U, hU, fun ψ hψ => ⟨?_, hact ψ⟩⟩
  apply normalized_applyGate hU
  simpa [Normalized, Fintype.sum_sum_type] using hψ

end Rectangular

/-- A normalized preparation partitioned into a retained sector and an orthogonal garbage
sector. The garbage keeps every amplitude that left the retained sector. -/
structure FlaggedState (K : Type) [Fintype K] where
  Garbage : Type
  [finiteGarbage : Fintype Garbage]
  retained : K → ℂ
  discarded : Garbage → ℂ
  normalized : Normalized (Sum.elim retained discarded)

/-- Initialize the retained register to a computational basis state with no garbage. -/
noncomputable def FlaggedState.basis {K : Type} [Fintype K] [DecidableEq K] (k : K) :
    FlaggedState K where
  Garbage := Fin 0
  retained := Ket k
  discarded := 0
  normalized := by
    simpa [Normalized, Fintype.sum_sum_type] using normalized_ket k

/-- Every retained amplitude has modulus at most one, even in a state with garbage. -/
theorem FlaggedState.norm_retained_le_one {K : Type} [Fintype K]
    (s : FlaggedState K) (k : K) : ‖s.retained k‖ ≤ 1 := by
  let _ := s.finiteGarbage
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow, ← s.normalized]
  exact Finset.single_le_sum (f := fun i => ‖Sum.elim s.retained s.discarded i‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (Sum.inl k))

/-- Lift the input into the workspace, apply one unitary to that workspace, and preserve
the previous garbage sector. Relabel the new output sector as the retained register. -/
noncomputable def FlaggedState.step {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (s : FlaggedState I)
    (U : Matrix ((I ⊕ J) ⊕ (I ⊕ J)) ((I ⊕ J) ⊕ (I ⊕ J)) ℂ)
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) : FlaggedState J := by
  letI := s.finiteGarbage
  let φ := U *ᵥ Sum.elim (Sum.elim s.retained 0) 0
  refine {
    Garbage := (I ⊕ (I ⊕ J)) ⊕ s.Garbage
    retained := fun j => φ (.inl (.inr j))
    discarded := Sum.elim
      (Sum.elim (fun i => φ (.inl (.inl i))) (φ ∘ Sum.inr)) s.discarded
    normalized := ?_ }
  have hmass := sum_normSq_mulVec_of_mem_unitaryGroup hU (Sum.elim (Sum.elim s.retained 0) 0)
  change (∑ i, Complex.normSq (φ i)) = _ at hmass
  have hs := s.normalized
  simp only [Normalized, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Function.comp_def] at hs ⊢
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    Complex.normSq_eq_norm_sq, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero, add_zero] at hmass
  rw [← hs, ← hmass]
  ac_rfl

/-- Apply a norm-preserving dilation of a nonzero rectangular swallowing map. -/
noncomputable def FlaggedState.swallow {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (s : FlaggedState I) (A : Matrix J I ℂ) (hA : A ≠ 0) :
    FlaggedState J :=
  s.step (rectangular_swallowing_unitary A hA).choose
    (rectangular_swallowing_unitary A hA).choose_spec.1

/-- The new retained sector contains exactly the normalized swallowing map applied to
the previous retained sector, even when the input has nonzero garbage. -/
theorem FlaggedState.retained_swallow {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (s : FlaggedState I) (A : Matrix J I ℂ) (hA : A ≠ 0) :
    (s.swallow A hA).retained = (((‖A‖⁻¹ : ℝ) : ℂ) • (A *ᵥ s.retained)) := by
  funext j
  exact congrFun ((rectangular_swallowing_unitary A hA).choose_spec.2 s.retained) (Sum.inr j)

section Prefix

variable {W : ℕ → Type} [∀ i, Fintype (W i)]
variable (A : (i : ℕ) → Matrix (W (i + 1)) (W i) ℂ)

/-- Sequential contraction through the first `n` rectangular maps. -/
def contractedPrefix (ψ : W 0 → ℂ) : (n : ℕ) → W n → ℂ
  | 0 => ψ
  | n + 1 => A n *ᵥ contractedPrefix ψ n

variable [∀ i, DecidableEq (W i)]

/-- The product of the Euclidean operator norms of the first `n` maps. -/
noncomputable def prefixScale (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, ‖A i‖


/-- The normalized state obtained by applying one coherent dilation at each step. -/
noncomputable def preparePrefix (s : FlaggedState (W 0)) :
    (n : ℕ) → (∀ i < n, A i ≠ 0) → FlaggedState (W n)
  | 0, _ => s
  | n + 1, hA =>
      (preparePrefix s n (fun i hi => hA i (Nat.lt_succ_of_lt hi))).swallow
        (A n) (hA n (Nat.lt_succ_self n))

/-- At every prefix the preparation is normalized, with the contracted vector divided by
the product of swallowing norms in its retained sector. See [AradLandau2010], Eq. (16). -/
theorem retained_preparePrefix (s : FlaggedState (W 0)) (n : ℕ)
    (hA : ∀ i < n, A i ≠ 0) :
    (preparePrefix A s n hA).retained =
      (((prefixScale A n)⁻¹ : ℝ) : ℂ) • contractedPrefix A s.retained n := by
  induction n with
  | zero => simp [preparePrefix, prefixScale, contractedPrefix]
  | succ n ih =>
    rw [preparePrefix, FlaggedState.retained_swallow, ih, Matrix.mulVec_smul, smul_smul]
    simp only [prefixScale, Finset.prod_range_succ, _root_.mul_inv_rev, Complex.ofReal_mul,
      contractedPrefix]

/-- A basis-to-basis contraction is encoded as a normalized amplitude at the exact
product-of-norms scale. The starting basis preparation has no garbage sector. -/
theorem prepared_contraction_amplitude (i : W 0) (n : ℕ) (j : W n)
    (hA : ∀ k < n, A k ≠ 0) :
    (preparePrefix A (FlaggedState.basis i) n hA).retained j =
      contractedPrefix A (Ket i) n j / (prefixScale A n : ℂ) := by
  rw [retained_preparePrefix]
  simp [FlaggedState.basis, div_eq_mul_inv, mul_comm]

end Prefix

end Qatlib.Papers.TensorNetwork08.MainResults
