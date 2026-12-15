/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Access.BlockEncoding.EncodingCore.AncillaErrorLaws
public import Qatlib.Concepts.Linear.Transforms.QsvtCore.QueryLowerBound.SubroutineExpansion
public import Qatlib.Papers.TruncDyson18.MainResults.TruncationBudget

/-! # The one-step oblivious amplification of the truncated Dyson word

Eq. (22) is analyzed on the entire framed state, including the workspace. At scale
two, the off-frame term is proportional to the Gram defect of the encoded estimate.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Qatlib.Papers.TruncDyson18

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

/-- The phase flip on the encoded workspace sector, as in Eq. (20). -/
noncomputable def sourceReflection (J : Matrix H I ℂ) : Matrix H H ℂ :=
  1 - (rangeProjector J + rangeProjector J)

private theorem sourceReflection_unitary (J : Matrix H I ℂ) (hJ : IsIsometry J) :
    sourceReflection J ∈ Matrix.unitaryGroup H ℂ := by
  rw [show sourceReflection J = -ReflectionAbout (rangeProjector J) by
    unfold sourceReflection ReflectionAbout
    rw [two_smul]
    abel, Matrix.mem_unitaryGroup_iff]
  simpa only [star_neg, neg_mul_neg] using Matrix.mem_unitaryGroup_iff.mp
    (reflectionAbout_unitary (rangeProjector_isOrthogonalProjector hJ))

/-- The exact Eq. (22) word with two forward calls and one adjoint call. -/
noncomputable def amplificationWord (J : Matrix H I ℂ) : List (AdjointStep H) :=
  [.gate (-1), .forward, .gate (sourceReflection J), .backward,
    .gate (sourceReflection J), .forward]

omit [Fintype H] [DecidableEq I] in
/-- The fixed instructions are two reflections and the explicit global sign. -/
theorem amplificationWord_counts (J : Matrix H I ℂ) :
    adjointQueryCount (amplificationWord J) = 3 ∧ adjointGateCount (amplificationWord J) = 3 :=
  ⟨rfl, rfl⟩

private theorem amplificationWord_wellFormed (J : Matrix H I ℂ) (hJ : IsIsometry J) :
    WellFormedAdjointCircuit (amplificationWord J) := by
  have hn : (-1 : Matrix H H ℂ) ∈ Matrix.unitaryGroup H ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simp
  simp [amplificationWord, hn, sourceReflection_unitary J hJ]

/-- The entire amplified frame is the encoded estimate plus a term controlled by its Gram defect. -/
theorem amplified_frame_eq (W : Matrix H H ℂ) (J : Matrix H I ℂ)
    (hW : W ∈ Matrix.unitaryGroup H ℂ) (hJ : IsIsometry J) :
    let X := compress J W J + compress J W J
    evaluate W (amplificationWord J) * J = J * X + (W * J) * (1 - Xᴴ * X) := by
  let P := rangeProjector J
  let B := compress J W J
  let Y := W * P * Wᴴ * P * W
  have hWW : W * Wᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW
  have hWW' : Wᴴ * W = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
  have hsquare : evaluate W (amplificationWord J) =
      -W + (P * W + P * W) + (W * P + W * P) - ((Y + Y) + (Y + Y)) := by
    simp only [amplificationWord, evaluate, instructionMatrix, mul_one, neg_mul, one_mul,
      sourceReflection]
    change -(W * ((1 - (P + P)) * (Wᴴ * ((1 - (P + P)) * W)))) = _
    calc
      _ = -(W * Wᴴ * W) + (W * Wᴴ * P * W + W * Wᴴ * P * W) +
          (W * P * (Wᴴ * W) + W * P * (Wᴴ * W)) - ((Y + Y) + (Y + Y)) := by
        dsimp [Y]
        noncomm_ring
      _ = _ := by rw [hWW, hWW']; simp
  have hPJ : P * J = J := by
    simp [P, rangeProjector, Matrix.mul_assoc, show Jᴴ * J = 1 from hJ]
  have hWP : W * P * J = W * J := by rw [Matrix.mul_assoc, hPJ]
  have hPW : P * W * J = J * B := by simp [P, B, rangeProjector, compress, Matrix.mul_assoc]
  have hY : Y * J = (W * J) * (Bᴴ * B) := by
    simp [Y, P, B, rangeProjector, compress, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  change evaluate W (amplificationWord J) * J = J * (B + B) +
    (W * J) * (1 - (B + B)ᴴ * (B + B))
  rw [hsquare]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.neg_mul, hWP, hPW, hY,
    Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.conjTranspose_add]
  abel

private theorem gram_defect_le (X V : Matrix I I ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hV : V ∈ Matrix.unitaryGroup I ℂ) (hclose : ‖X - V‖ ≤ ε) :
    ‖1 - Xᴴ * X‖ ≤ (2 + ε) * ε := by
  have hV1 := l2_norm_unitary_le_one hV
  have hV' : Vᴴ * V = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  have hVadj : ‖Vᴴ‖ ≤ 1 := by simpa [Matrix.l2_opNorm_conjTranspose] using hV1
  have hX : ‖X‖ ≤ 1 + ε := by
    rw [show X = (X - V) + V by abel]
    exact (norm_add_le _ _).trans (by linarith)
  have hdiff : ‖Vᴴ - Xᴴ‖ ≤ ε := by
    rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose, norm_sub_rev]
    exact hclose
  have hsplit : 1 - Xᴴ * X = (Vᴴ - Xᴴ) * X + Vᴴ * (V - X) := by
    rw [← hV']
    noncomm_ring
  rw [hsplit]
  calc
    _ ≤ ‖(Vᴴ - Xᴴ) * X‖ + ‖Vᴴ * (V - X)‖ := norm_add_le _ _
    _ ≤ ε * (1 + ε) + 1 * ε := add_le_add
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hdiff hX (norm_nonneg _) hε))
      ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul hVadj (by rwa [norm_sub_rev]) (norm_nonneg _) zero_le_one))
    _ = _ := by ring

/-- An approximate scale-two block gives linear error on the entire workspace frame. -/
theorem amplified_frame_error (W : Matrix H H ℂ) (J : Matrix H I ℂ) (V : Matrix I I ℂ)
    (ε : ℝ) (hV : V ∈ Matrix.unitaryGroup I ℂ) (h : BlockEncoding V W J J 2 ε) :
    ‖evaluate W (amplificationWord J) * J - J * V‖ ≤ (3 + ε) * ε := by
  let X := compress J W J + compress J W J
  have hclose : ‖X - V‖ ≤ ε := by
    simpa only [X, norm_sub_rev, two_smul] using h.error_le
  have hJ := isometry_norm_le h.right_isometry
  have hWJ : ‖W * J‖ ≤ 1 := (Matrix.l2_opNorm_mul _ _).trans
    (by simpa using mul_le_mul (l2_norm_unitary_le_one h.unitary) hJ (norm_nonneg _) zero_le_one)
  have hframe := amplified_frame_eq W J h.unitary h.right_isometry
  change evaluate W (amplificationWord J) * J = J * X + (W * J) * (1 - Xᴴ * X) at hframe
  rw [hframe, show J * X + (W * J) * (1 - Xᴴ * X) - J * V =
      J * (X - V) + (W * J) * (1 - Xᴴ * X) by simp only [Matrix.mul_sub]; abel]
  have hGram := gram_defect_le X V ε h.error_nonneg hV hclose
  calc
    _ ≤ ‖J * (X - V)‖ + ‖(W * J) * (1 - Xᴴ * X)‖ := norm_add_le _ _
    _ ≤ 1 * ε + 1 * ((2 + ε) * ε) := add_le_add
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hJ hclose (norm_nonneg _) zero_le_one))
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hWJ hGram (norm_nonneg _) zero_le_one))
    _ = _ := by ring

/-- Cost and full-space error of the actual expanded Eq. (22) segment. -/
theorem amplified_subroutine (O : Matrix H H ℂ) (body : List (AdjointStep H)) (J : Matrix H I ℂ)
    (V : Matrix I I ℂ) (ε : ℝ) (hbody : WellFormedAdjointCircuit body)
    (hV : V ∈ Matrix.unitaryGroup I ℂ) (h : BlockEncoding V (evaluate O body) J J 2 ε) :
    let code := substituteAdjointCircuit body (amplificationWord J)
    WellFormedAdjointCircuit code ∧ adjointQueryCount code = 3 * adjointQueryCount body ∧
      adjointGateCount code = 3 + 3 * adjointGateCount body ∧
      ‖evaluate O code * J - J * V‖ ≤ (3 + ε) * ε := by
  obtain ⟨he, hq, hg, hw⟩ := substitute_adjoint_evaluate_cost O body (amplificationWord J)
  obtain ⟨hqc, hgc⟩ := amplificationWord_counts J
  rw [hqc] at hq hg
  rw [hgc] at hg
  exact ⟨hw hbody (amplificationWord_wellFormed J h.right_isometry), hq, hg,
    he.symm ▸ amplified_frame_error _ J V ε hV h⟩

/-- Compile a list of segment bodies with their target propagators in matrix-product order. -/
noncomputable def amplifiedSequence (J : Matrix H I ℂ)
    (segments : List (List (AdjointStep H) × Matrix I I ℂ)) : List (AdjointStep H) :=
  segments.flatMap fun s => substituteAdjointCircuit s.1 (amplificationWord J)

/-- No workspace reset is needed between segments, and the paid query count is exact. -/
theorem amplified_sequence (O : Matrix H H ℂ) (J : Matrix H I ℂ)
    (segments : List (List (AdjointStep H) × Matrix I I ℂ)) (ε : ℝ)
    (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (hs : ∀ s ∈ segments, WellFormedAdjointCircuit s.1 ∧ s.2 ∈ Matrix.unitaryGroup I ℂ ∧
      BlockEncoding s.2 (evaluate O s.1) J J 2 ε) :
    adjointQueryCount (amplifiedSequence J segments) =
        3 * (segments.map fun s => adjointQueryCount s.1).sum ∧
      ‖evaluate O (amplifiedSequence J segments) * J - J * (segments.map Prod.snd).prod‖ ≤
        (segments.length : ℝ) * ((3 + ε) * ε) := by
  induction segments with
  | nil => simp [amplifiedSequence, evaluate, adjointQueryCount]
  | cons head tail ih =>
    obtain ⟨hb, hv, henc⟩ := hs head (by simp)
    have ht s (hm : s ∈ tail) := hs s (List.mem_cons_of_mem _ hm)
    obtain ⟨hqTail, heTail⟩ := ih ht
    obtain ⟨hw, hq, _, he⟩ := amplified_subroutine O head.1 J head.2 ε hb hv henc
    constructor
    · simp only [amplifiedSequence, List.flatMap_cons, adjointQueryCount_append, List.map_cons,
        List.sum_cons] at hqTail ⊢
      rw [hq, hqTail, mul_add]
    · let W := evaluate O (substituteAdjointCircuit head.1 (amplificationWord J))
      let F := evaluate O (amplifiedSequence J tail)
      let M := (tail.map Prod.snd).prod
      have hW : ‖W‖ ≤ 1 := l2_norm_unitary_le_one (hw.evaluate_unitary hO)
      have hM : ‖M‖ ≤ 1 := by
        apply l2_norm_unitary_le_one
        apply (Matrix.unitaryGroup I ℂ).list_prod_mem
        intro V hmem
        obtain ⟨s, hm, rfl⟩ := List.mem_map.mp hmem
        exact (ht s hm).2.1
      simp only [amplifiedSequence, List.flatMap_cons, evaluate_append, List.map_cons,
        List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      change ‖(W * F) * J - J * (head.2 * M)‖ ≤ _
      rw [show (W * F) * J - J * (head.2 * M) =
          W * (F * J - J * M) + (W * J - J * head.2) * M by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        abel]
      calc
        _ ≤ ‖W * (F * J - J * M)‖ + ‖(W * J - J * head.2) * M‖ := norm_add_le _ _
        _ ≤ 1 * ((tail.length : ℝ) * ((3 + ε) * ε)) + ((3 + ε) * ε) * 1 := add_le_add
          ((Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul hW heTail (norm_nonneg _) zero_le_one))
          ((Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul he hM (norm_nonneg _) (by positivity [henc.error_nonneg])))
        _ = _ := by ring

open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.InteractionEvo.ComputedGrid
open Qatlib.Concepts.InteractionEvo.EffCosts
open Qatlib.Concepts.InteractionEvo.MeanDerivGrid
open Qatlib.Concepts.InteractionEvo.MeanDerivGrid.DysonMeanDerivativeGrid
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Papers.TruncDyson18.MainResults.TruncationBudget

/-- Attach the paper's computed-grid truncation guarantee to the compiled Eq. (22) word. -/
theorem amplified_dyson_segment (q : EffectiveSegmentParameters)
    (A Ad : ℝ → Matrix (Reg q.ns) (Reg q.ns) ℂ)
    (hdom : effectiveSegmentDomain q) (hA : EffectiveField q A Ad)
    (hHerm : ∀ u, (A u).IsHermitian)
    (O : Matrix H H ℂ) (body : List (AdjointStep H)) (J : Matrix H (Reg q.ns) ℂ)
    (hO : O ∈ Matrix.unitaryGroup H ℂ) (hb : WellFormedAdjointCircuit body) (hJ : IsIsometry J)
    (hgrid : (2 : ℝ) • compress J (evaluate O body) J =
      dysonGridTruncatedSum A (q.time : ℝ) (effectiveSegmentM q) (effectiveSegmentK q)) :
    let code := substituteAdjointCircuit body (amplificationWord J)
    let V := orderedEvolution (fun u => Complex.I • A u) 0 (q.time : ℝ)
    let η := (1 / 2 : ℝ) ^ (q.precision + 6)
    adjointQueryCount code = 3 * adjointQueryCount body ∧
      adjointGateCount code = 3 + 3 * adjointGateCount body ∧
      ‖evaluate O code * J - J * V‖ ≤ (3 + η) * η := by
  let V := orderedEvolution (fun u => Complex.I • A u) 0 (q.time : ℝ)
  let η := (1 / 2 : ℝ) ^ (q.precision + 6)
  have hV : V ∈ Matrix.unitaryGroup (Reg q.ns) ℂ :=
    ordered_evolution_hermitian_unitary _ A hA.1 hHerm _ _
  have henc : BlockEncoding V (evaluate O body) J J 2 η := by
    refine ⟨hb.evaluate_unitary hO, hJ, hJ, by norm_num, by dsimp [η]; positivity, ?_⟩
    rw [hgrid, norm_sub_rev]
    exact perSegmentTruncationError_le_half_pow q A Ad hdom hA
  exact (amplified_subroutine O body J V η hb hV henc).2

end Qatlib.Papers.TruncDyson18
