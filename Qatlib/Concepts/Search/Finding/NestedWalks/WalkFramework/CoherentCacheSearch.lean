/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Finding.NestedWalks.WalkFramework.CachedRegisters
public import Qatlib.Concepts.Search.Finding.WalkFind.UniformThree.PhaseReflectionSearch

@[expose] public section

/-!
# Phase search and coherent checking on cached registers

Phase-estimation search acts on the full cached basis. A successful inner checker can
be run, phased on accepting outcomes, and inverted to preserve its cached input up to
a quantified Euclidean error. A common per-branch bound lifts to an outer superposition
at any cache depth [JefferyKothariMagniez2013], Theorem 2.1 and Sections 3.2 and 4.
The phase-search theorem takes a separated reachable spectrum and does not compile
the walk and check oracles from query registers.
-/

namespace Qatlib.Concepts.NestedWalks.WalkFramework

universe u

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.WalkFind.UniformThree
open scoped BigOperators Classical

/-- A preparation matrix for the entire cached state, from a designated initial
computational basis label. -/
noncomputable def prepareCache {X D : Type u} [Fintype X] [Fintype D]
    [DecidableEq X] [DecidableEq D] {depth : ℕ} (tree : CacheTree X D depth)
    (initial : CacheIndex X D depth) :
    Matrix (CacheIndex X D depth) (CacheIndex X D depth) ℂ :=
  complexPrepare tree.state initial

/-- Preparing the recursively constructed state is a unitary operation on the cache register. -/
theorem prepare_cache_correct {X D : Type u} [Fintype X] [Fintype D]
    [DecidableEq X] [DecidableEq D] {depth : ℕ} (tree : CacheTree X D depth)
    (initial : CacheIndex X D depth) :
    prepareCache tree initial ∈ Matrix.unitaryGroup (CacheIndex X D depth) ℂ ∧
      ApplyGate (prepareCache tree initial) (Ket initial) = tree.state :=
  ⟨complexPrepare_unitary _ _ tree.normalized_state, complexPrepare_mulVec_ket _ _⟩

/-- The classical sign flip on accepting computational outcomes. -/
noncomputable def outcomePhase {I : Type*} (accept : I → Prop) (ψ : QState I) : QState I :=
  fun i => if accept i then -ψ i else ψ i

/-- Conjugate the accepting phase by a coherent checker and its inverse. The checker
register can include the original database and any workspace. -/
noncomputable def uncomputedPhase {I : Type*} [Fintype I]
    (U : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I) (accept : I → Prop)
    (ψ : EuclideanSpace ℂ I) : EuclideanSpace ℂ I :=
  U.symm (WithLp.toLp 2 (outcomePhase accept (WithLp.ofLp (U ψ))))

/-- The squared phase error equals four times the Born probability of outcomes
on which the checker disagrees with the intended verdict. -/
theorem uncomputed_phase_error_sq {I : Type*} [Fintype I]
    (U : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I) (accept : I → Prop)
    (ψ : EuclideanSpace ℂ I) (marked : Prop) :
    ‖uncomputedPhase U accept ψ - (if marked then -ψ else ψ)‖ ^ 2 =
      4 * ∑ i, if (accept i ↔ marked) then 0 else ‖(U ψ) i‖ ^ 2 := by
  classical
  let v := WithLp.toLp 2 (outcomePhase accept (WithLp.ofLp (U ψ)))
  have hnorm : ‖uncomputedPhase U accept ψ - (if marked then -ψ else ψ)‖ =
      ‖v - (if marked then -(U ψ) else U ψ)‖ := by
    rw [← U.norm_map, map_sub]
    simp only [uncomputedPhase, v, LinearIsometryEquiv.apply_symm_apply]
    split_ifs <;> simp
  rw [hnorm, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hm : marked <;> by_cases ha : accept i <;>
    simp [v, outcomePhase, hm, ha, PiLp.neg_apply, sub_eq_add_neg, ← two_mul, mul_pow] <;>
      norm_num

/-- A common failure probability bound implies a coherent Euclidean error bound
with coefficient two. -/
theorem uncomputed_phase_error {I : Type*} [Fintype I]
    (U : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I) (accept : I → Prop)
    (ψ : EuclideanSpace ℂ I) (marked : Prop) (ε : ℝ) (hε : 0 ≤ ε)
    (h : (∑ i, if (accept i ↔ marked) then 0 else ‖(U ψ) i‖ ^ 2) ≤ ε) :
    ‖uncomputedPhase U accept ψ - (if marked then -ψ else ψ)‖ ≤ 2 * Real.sqrt ε := by
  classical
  have he := uncomputed_phase_error_sq U accept ψ marked
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [he, mul_pow, Real.sq_sqrt hε]
  linarith

/-- A branch-dependent inner search reads a single coherent outer register.
Each fiber runs its checker, phases the result, and uncomputes. -/
noncomputable def checkCachedNode {X D : Type u} [Fintype X] [Fintype D] {k : ℕ}
    (law : FiniteLaw X) (child : X → CacheTree X D k)
    (U : X → EuclideanSpace ℂ (CacheIndex X D k) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (CacheIndex X D k))
    (accept : X → CacheIndex X D k → Prop) : QState (X × CacheIndex X D k) :=
  fun (x, i) => (Real.sqrt (law.mass x) : ℂ) *
    (uncomputedPhase (U x) (accept x) (WithLp.toLp 2 (child x).state)) i

/-- The ideal marking phase on an outer register uses the existence of an accepting
extension of each prefix. -/
noncomputable def idealCachedMark {X D : Type u} [Fintype X] [Fintype D] {k : ℕ}
    (law : FiniteLaw X) (child : X → CacheTree X D k) (test : D → Prop) :
    QState (X × CacheIndex X D k) :=
  outcomePhase (fun p => (child p.1).Marked test) (CacheTree.node law child).state

/-- An inner checker with a uniform error bound lifts coherently to the complete cached
state, with no loss depending on the number of outer branches. The theorem applies
both to two levels and to an inner cache of arbitrary depth. -/
theorem cached_node_phase_error {X D : Type u} [Fintype X] [Fintype D] {k : ℕ}
    (law : FiniteLaw X) (child : X → CacheTree X D k) (test : D → Prop)
    (U : X → EuclideanSpace ℂ (CacheIndex X D k) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (CacheIndex X D k))
    (accept : X → CacheIndex X D k → Prop) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ x, (∑ i, if (accept x i ↔ (child x).Marked test) then 0 else
      ‖(U x (WithLp.toLp 2 (child x).state)) i‖ ^ 2) ≤ ε) :
    ‖WithLp.toLp 2 (checkCachedNode law child U accept - idealCachedMark law child test)‖
      ≤ 2 * Real.sqrt ε := by
  classical
  let e : X → EuclideanSpace ℂ (CacheIndex X D k) := fun x =>
    uncomputedPhase (U x) (accept x) (WithLp.toLp 2 (child x).state) -
      (if (child x).Marked test then -(WithLp.toLp 2 (child x).state) else
        WithLp.toLp 2 (child x).state)
  have he (x : X) : ‖e x‖ ^ 2 ≤ 4 * ε := by
    dsimp only [e]
    rw [uncomputed_phase_error_sq]
    linarith [h x]
  have hentry (x : X) (i : CacheIndex X D k) :
      (checkCachedNode law child U accept - idealCachedMark law child test) (x, i) =
        (Real.sqrt (law.mass x) : ℂ) * e x i := by
    by_cases hx : (child x).Marked test <;>
      simp [checkCachedNode, idealCachedMark, outcomePhase, CacheTree.state, e,
        PiLp.sub_apply, hx, mul_add, mul_sub]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, mul_pow, Real.sq_sqrt hε]
  simp only [hentry, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (law.nonneg _),
    ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
  calc
    ∑ x, law.mass x * ‖e x‖ ^ 2 ≤ ∑ x, law.mass x * (4 * ε) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (he x) (law.nonneg x)
    _ = 2 ^ 2 * ε := by rw [← Finset.sum_mul, law.total]; ring

/-- Search the full cached register using fresh phase-estimation workspace. The result
is a measured marked-outcome bound for the actual iterate with an explicit uniform
phase separation on the mark-invariant reachable spectral space. -/
theorem cached_phase_search_success {X D J : Type} [Fintype X] [Fintype D]
    [DecidableEq X] [DecidableEq D] [Fintype J] [DecidableEq J]
    {depth : ℕ} (tree : CacheTree X D depth) (j : J)
    (v : J → QState (CacheIndex X D depth)) (p : J → ℝ)
    (W : Matrix (CacheIndex X D depth) (CacheIndex X D depth) ℂ)
    (S : Finset (CacheIndex X D depth)) (M repetitions rounds : ℕ) (η θ : ℝ)
    (hM : 2 ≤ M) (hη : 0 < η) (hW : W ∈ Matrix.unitaryGroup (CacheIndex X D depth) ℂ)
    (hv : ∀ a b, Inner (v a) (v b) = if a = b then 1 else 0)
    (heigen : ∀ a, ApplyGate W (v a) = Complex.exp (2 * Real.pi * Complex.I * p a) • v a)
    (hzero : p j = 0) (hstate : v j = tree.state)
    (hgap : ∀ a, a ≠ j → η ≤ phaseDistance (p a) 0)
    (hmark : ∀ c : J → ℂ, ∃ d : J → ℂ,
      ApplyGate (preparedMark S) (∑ a, c a • v a) = ∑ a, d a • v a)
    (hθ : 0 < θ) (hθ' : θ < Real.pi / 2)
    (hmass : MeasureProb tree.state S = (Real.sin θ) ^ 2) :
    MeasureProb (phaseSearchState W tree.state S M repetitions rounds)
      (Finset.univ.filter (fun q => q.2.2 ∈ S)) ≥
      (Real.sin ((2 * (rounds : ℝ) + 1) * θ)) ^ 2 -
        4 * (rounds : ℝ) * (1 / (2 * (M : ℝ) * η)) ^ repetitions := by
  rw [← hstate] at hmass ⊢
  exact phase_search_actual_marked_success J j v p W S M repetitions rounds η θ hM hη hW
    hv heigen hzero hgap hmark hθ hθ' hmass

end Qatlib.Concepts.NestedWalks.WalkFramework
