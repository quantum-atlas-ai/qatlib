/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Spectrum.SimplicialOps.SimplexState.FaceLayer
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.MixedFidelity
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coherent filtering of the fixed-weight source

Computing the membership bit, applying a phase on the flag, and uncomputing realizes
the marked phase on the full occupancy register. A fixed-point word supplies a success
amplitude and preserves the legal direction. The shared estimate transfers these facts
to the flagged preparation in Euclidean norm up to global phase and in trace norm.

Costs are for oracle access and exact phase operations. Native gate synthesis and
approximate implementations of the input oracles require separate error and cost analyses.
-/

@[expose] public section

namespace Qatlib.Concepts.SimplicialOps.SimplexState

open Matrix Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.MixedFidelity.FidelityMetric

noncomputable section

/-- The reversible Boolean membership query on the occupancy label and a target bit.
Acting on amplitudes by precomposition with this involution implements the same query. -/
def membershipXor {n : ℕ} (K : ComplexOn n) (w : ℕ) :
    Equiv.Perm (Label n × Bool) where
  toFun x := (x.1, xor x.2 (decide (x.1 ∈ faceLayer K w)))
  invFun x := (x.1, xor x.2 (decide (x.1 ∈ faceLayer K w)))
  left_inv := by
    rintro ⟨i, b⟩
    cases b <;> by_cases h : i ∈ faceLayer K w <;> simp [h]
  right_inv := by
    rintro ⟨i, b⟩
    cases b <;> by_cases h : i ∈ faceLayer K w <;> simp [h]

/-- Embed a data vector with a clean flag and query the true face predicate. -/
def flaggedState {n : ℕ} (K : ComplexOn n) (w : ℕ) (s : QState (Label n)) :
    QState (Label n × Bool) :=
  fun x => if (membershipXor K w x).2 = false then s x.1 else 0

/-- The true flag selects precisely the legal face branch. -/
theorem flaggedState_true {n : ℕ} (K : ComplexOn n) (w : ℕ) (s : QState (Label n))
    (i : Label n) : flaggedState K w s (i, true) = (membershipProjector K w *ᵥ s) i := by
  by_cases h : i ∈ faceLayer K w <;>
    simp [flaggedState, membershipXor, membershipProjector, mulVec_diagonal, h]

/-- The phase update that multiplies precisely the legal basis amplitudes by `exp(i β)`. -/
def membershipPhase {n : ℕ} (K : ComplexOn n) (w : ℕ) (β : ℝ) : Matrix (Label n) (Label n) ℂ :=
  1 - (1 - Complex.exp (Complex.I * (β : ℂ))) • membershipProjector K w

/-- Computing the flag, applying its phase and uncomputing gives the marked phase on data.
The displayed amplitude is at the clean flag after the second query. -/
theorem compute_phase_uncompute {n : ℕ} (K : ComplexOn n) (w : ℕ)
    (s : QState (Label n)) (β : ℝ) (i : Label n) :
    (if (membershipXor K w (i, false)).2 then Complex.exp (Complex.I * (β : ℂ)) else 1) *
      flaggedState K w s (membershipXor K w (i, false)) =
        (membershipPhase K w β *ᵥ s) i := by
  by_cases h : i ∈ faceLayer K w
  · simp [flaggedState, membershipXor, h, membershipPhase, membershipProjector,
      Matrix.sub_mulVec, Matrix.smul_mulVec, mulVec_diagonal]
    ring
  · simp [flaggedState, membershipXor, h, membershipPhase, membershipProjector,
      Matrix.sub_mulVec, Matrix.smul_mulVec, mulVec_diagonal]

/-- A cost ledger for running `l` phase pairs and writing the final success flag.
Each pair uses two XOR queries, a Dicke preparation and its adjoint, and two phase
operations. There is one initial preparation and one final flag query. -/
def flaggedAccessCost (l prep query phase : ℕ) : ℕ :=
  (2 * l + 1) * prep + (2 * l + 1) * query + 2 * l * phase

/-- The projector's Born mass on the Dicke state is the binomial face density when
the legal layer is nonempty. -/
theorem dicke_membership_mass {n w : ℕ} {K : ComplexOn n} (h : (faceLayer K w).Nonempty) :
    ProjectiveBranchMass (membershipProjector K w) true (dickeState n w) = density K w := by
  change MeasureProb (membershipProjector K w *ᵥ dickeState n w) univ = _
  have hn : Normalized (faceState K w) := uniformOn_normalized h
  rw [project_dickeState h, measureProb_smul, measureProb_univ hn,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (density_pos h).le]

/-- Tagging a vector with its coherently computed membership flag preserves inner products. -/
theorem flaggedState_inner {n : ℕ} (K : ComplexOn n) (w : ℕ) (s t : QState (Label n)) :
    Inner (flaggedState K w s) (flaggedState K w t) = Inner s t := by
  rw [inner_apply, inner_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ faceLayer K w <;> simp [flaggedState, membershipXor, h]

/-- The coherent success flag is deterministically true on each basis label in the target. -/
theorem flagged_faceState {n : ℕ} (K : ComplexOn n) (w : ℕ) :
    flaggedState K w (faceState K w) = fun x => if x.2 then faceState K w x.1 else 0 := by
  ext ⟨i, b⟩
  cases b <;> by_cases h : i ∈ faceLayer K w <;>
    simp [flaggedState, faceState, uniformOn, membershipXor, h]

/-- Euclidean inner products on complex amplitude vectors are the finite register inner
products. -/
private theorem euclidean_inner {I : Type} [Fintype I] (u v : QState I) :
    inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ I) (WithLp.toLp 2 v) = Inner u v := by
  rw [EuclideanSpace.inner_toLp_toLp]
  exact dotProduct_comm _ _

/-- A branch aligned to the unit target gives the success-amplitude overlap of the full
output with that target. -/
private theorem overlap_of_branch {I : Type} [Fintype I] [DecidableEq I]
    {P : Matrix I I ℂ} {g s : QState I} (hP : IsOrthogonalProjector P) (hg : Normalized g)
    (hfix : P *ᵥ g = g) {c : ℂ} (hc : P *ᵥ s = c • g) : Inner g s = c := by
  calc
    Inner g s = Inner (P *ᵥ g) s := by rw [hfix]
    _ = Inner g (P *ᵥ s) := by rw [inner_mulVec_left_rect, show Pᴴ = P from hP.2]
    _ = c := by
      rw [hc, ← euclidean_inner, WithLp.toLp_smul, inner_smul_right, euclidean_inner,
        (normalized_iff_inner_self _).1 hg, mul_one]

/-- A normalized output with a legal branch in the uniform direction and success
probability at least `1 - δ²` approximates the flagged target. A global phase aligns
their Euclidean vectors within `√2 · δ`. The half trace norm is at most `δ`. -/
theorem flagged_preparation_error {n w : ℕ} {K : ComplexOn n}
    (h : (faceLayer K w).Nonempty) {s : QState (Label n)} (hs : Normalized s)
    {c : ℂ} (hc : membershipProjector K w *ᵥ s = c • faceState K w)
    {δ : ℝ} (he : 1 - δ ^ 2 ≤ ‖c‖ ^ 2)
    (hd : 0 < δ) (hu : δ < 1) :
    let u := flaggedState K w s
    let g := flaggedState K w (faceState K w)
    Normalized u ∧
      (∃ z : ℂ, ‖z‖ = 1 ∧
        ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Label n × Bool)) - WithLp.toLp 2 (z • g)‖
          ≤ Real.sqrt 2 * δ) ∧
      (outerProduct (flaggedState K w (faceState K w)) - outerProduct u).traceNorm / 2 ≤ δ := by
  let t := faceState K w
  let u := flaggedState K w s
  let g := flaggedState K w t
  let P := membershipProjector K w
  have hP : IsOrthogonalProjector P := membershipProjector_orthogonal K w
  have ht : Normalized t := uniformOn_normalized h
  have hfix : P *ᵥ t = t := by
    ext i
    by_cases hi : i ∈ faceLayer K w <;>
      simp [P, t, membershipProjector, mulVec_diagonal, faceState, uniformOn, hi]
  have hn (v : QState (Label n)) (hv : Normalized v) : Normalized (flaggedState K w v) :=
    (normalized_iff_inner_self _).2 ((flaggedState_inner K w v v).trans
      ((normalized_iff_inner_self v).1 hv))
  have hnu : Normalized u := hn s hs
  have hng : Normalized g := hn t ht
  have hov : Inner g u = c :=
    (flaggedState_inner K w t s).trans (overlap_of_branch hP ht hfix hc)
  have hlinear : 1 - δ ^ 2 ≤ ‖c‖ := by
    by_cases hle : ‖c‖ ≤ 1
    · apply he.trans
      nlinarith [mul_nonneg (norm_nonneg c) (sub_nonneg.mpr hle)]
    · linarith [sq_nonneg δ]
  have hpos : 0 < ‖c‖ :=
    (sub_pos.mpr (pow_lt_one₀ hd.le hu (by decide : 2 ≠ 0))).trans_le hlinear
  let z := c / (‖c‖ : ℂ)
  have hz : ‖z‖ = 1 := by
    rw [show ‖z‖ = ‖c / (‖c‖ : ℂ)‖ from rfl, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_self hpos.ne']
  have hconj : (starRingEnd ℂ) z * c = (‖c‖ : ℂ) := by
    rw [show z = c / (‖c‖ : ℂ) from rfl, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
      Complex.conj_mul']
    field_simp [Complex.ofReal_ne_zero.mpr hpos.ne']
  have halign : Inner (z • g) u = (‖c‖ : ℂ) := by
    rw [← euclidean_inner, WithLp.toLp_smul, inner_smul_left, euclidean_inner, hov]
    exact hconj
  have hnzg : Normalized (z • g) := by
    change MeasureProb (z • g) univ = 1
    rw [measureProb_smul, measureProb_univ hng, hz, one_pow, one_mul]
  change Normalized u ∧ _ ∧ (outerProduct g - outerProduct u).traceNorm / 2 ≤ δ
  refine ⟨hnu, ⟨z, hz, ?_⟩, ?_⟩
  · change ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Label n × Bool)) - WithLp.toLp 2 (z • g)‖ ≤ _
    have hnormu : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Label n × Bool))‖ = 1 :=
      (normalized_iff_norm_toEuclidean_fromVec _).1 hnu
    have hnormg : ‖(WithLp.toLp 2 (z • g) : EuclideanSpace ℂ (Label n × Bool))‖ = 1 :=
      (normalized_iff_norm_toEuclidean_fromVec _).1 hnzg
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), hnormu, hnormg, euclidean_inner, halign]
    change 1 ^ 2 - 2 * ‖c‖ + 1 ^ 2 ≤ _
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  · have hout : outerProduct (z • g) = outerProduct g := by
      ext i j
      simp only [outerProduct_apply, Pi.smul_apply, smul_eq_mul, map_mul]
      have hzz : z * (starRingEnd ℂ) z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
        norm_num
      calc
        z * g i * ((starRingEnd ℂ) z * (starRingEnd ℂ) (g j)) =
          (z * (starRingEnd ℂ) z) * (g i * (starRingEnd ℂ) (g j)) := by ring
        _ = _ := by rw [hzz, one_mul]
    rw [← hout]
    refine (pure_trace_distance_le_re_inner (z • g) u hnzg hnu).trans ?_
    rw [halign, Complex.ofReal_re]
    exact (Real.sqrt_le_iff).2 ⟨hd.le, by linarith⟩

/-- For any unit input port, the operator norm of the difference of two rank-one
preparation maps is exactly the Euclidean distance of their output vectors. -/
theorem preparation_operator_error {I J : Type} [Fintype I] [Fintype J]
    (u g : EuclideanSpace ℂ I) (seed : EuclideanSpace ℂ J) (hseed : ‖seed‖ = 1) :
    ‖InnerProductSpace.rankOne ℂ u seed - InnerProductSpace.rankOne ℂ g seed‖ = ‖u - g‖ := by
  have h :
      InnerProductSpace.rankOne ℂ u seed - InnerProductSpace.rankOne ℂ g seed =
        InnerProductSpace.rankOne ℂ (u - g) seed := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  rw [h, InnerProductSpace.norm_rankOne, hseed, mul_one]

end
end Qatlib.Concepts.SimplicialOps.SimplexState
