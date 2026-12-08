/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NonrevMarkov25.SzegedyFrame
public import Qatlib.Papers.QuantWalkSpec04.MainResults.Spectral.Theorem1

@[expose] public section

/-!
# Interior phases of the curved-discriminant walk

Section 2(d), Eqs. (1)–(2) of [ClaudonPiquemalMonmarche2025] compresses
the coordinate swap between the forward and time-reversed frames. For the
product of reflections, the right frame includes this swap.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.MarkovChains.ReverseKernel
open Qatlib.Foundations.MatrixGeometry.StochasticFrame
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.SpectralFilter.BusySpectrum
open Qatlib.Concepts.WalkSearch.TauEmbedding

namespace Qatlib.Papers.NonrevMarkov25

open Qatlib.Papers.NonrevMarkov25.SzegedyFrame
open Qatlib.Papers.QuantWalkSpec04.MainResults.Spectral

/-- A nonzero interior singular pair of the curved discriminant gives
a nonzero eigenvector for each Szegedy phase of the product of reflections.
The forward reflection acts first, followed by the reverse reflection
conjugated by the coordinate swap. The stationary singular value one
is outside the interior hypothesis on this pair. -/
theorem curved_walk_eigenvector {I : Type} [Fintype I] [DecidableEq I]
    (K : Model I) (a b : QState I) (lam : ℝ) (hl : 0 < lam) (hu : lam < 1)
    (ha : a ≠ 0)
    (hab : ((curved K.transition K.probability).map (algebraMap ℝ ℂ)) *ᵥ b = (lam : ℂ) • a)
    (hba : ((curved K.transition K.probability).map (algebraMap ℝ ℂ))ᴴ *ᵥ a = (lam : ℂ) • b)
    (s : Bool) :
    let A := encoder K
    let B := swap * reverseEncoder K
    let v := bipartiteTauLinear A B lam s (Sum.elim a b)
    v ≠ 0 ∧
      (swap * rangeReflection (reverseEncoder K) * swap * rangeReflection A) *ᵥ v =
        bipartitePhase lam s • v := by
  let A := encoder K
  let R := reverseEncoder K
  let B := swap * R
  have hA : IsIsometry A := encoder_gram K
  have hB : IsIsometry B := by
    change (swap * R)ᴴ * (swap * R) = 1
    calc
      _ = Rᴴ * (swapᴴ * swap) * R := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [swap_unitary, Matrix.mul_one, reverseEncoder_gram K]
  have hD : Aᴴ * B = (curved K.transition K.probability).map (algebraMap ℝ ℂ) := by
    simpa only [A, B, R, Matrix.mul_assoc] using curved_compression K
  have hD' : Bᴴ * A = ((curved K.transition K.probability).map (algebraMap ℝ ℂ))ᴴ := by
    rw [← hD]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
  have hdisc : bipartiteDiscriminant A B *ᵥ Sum.elim a b = (lam : ℂ) • Sum.elim a b := by
    rw [bipartiteDiscriminant, Matrix.fromBlocks_mulVec, hD, hD']
    funext p
    cases p with
    | inl i =>
        simpa only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec,
          zero_add, Pi.smul_apply] using congrFun hab i
    | inr i =>
        simpa only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec,
          add_zero, Pi.smul_apply] using congrFun hba i
  let v := bipartiteTauLinear A B lam s (Sum.elim a b)
  change v ≠ 0 ∧ (swap * rangeReflection R * swap * rangeReflection A) *ᵥ v = _
  constructor
  · obtain ⟨e, he⟩ := (bipartite_tau_eigenspace_pair_equivalence
      (I × I) I I A B lam hA hB hl hu).2.1 s
    have hker : Sum.elim a b ∈ LinearMap.ker
        ((bipartiteDiscriminant A B - (lam : ℂ) •
          (1 : Matrix (I ⊕ I) (I ⊕ I) ℂ)).toLin') := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, hdisc, sub_self]
    let u := (⟨Sum.elim a b, hker⟩ : ↥(LinearMap.ker _))
    intro hv
    have he0 : e u = 0 := Subtype.ext ((he u).trans hv)
    have hu0 : u = 0 := e.injective (he0.trans e.map_zero.symm)
    apply ha
    funext i
    exact congrFun (congrArg Subtype.val hu0) (Sum.inl i)
  · have hwalk : bipartiteWalk A B =
        swap * rangeReflection R * swap * rangeReflection A := by
      change rangeReflection B * rangeReflection A = _
      congr 1
      simp [B, rangeReflection, conjTranspose_mul, swap_adjoint,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, swap_squared]
    rw [← hwalk]
    exact ((szegedyTheorem1_eigenstructure A B hA hB).2.1 lam hl hu s _ hdisc).1

end Qatlib.Papers.NonrevMarkov25
