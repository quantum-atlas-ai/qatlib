/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Walks.WalkSearch.FrameSpectral.WalkSpectralDefs
public import Qatlib.Concepts.Search.Walks.WalkSearch.MnrsAmplify.WalkSearchCompilation
public import Qatlib.Concepts.Search.Walks.WalkSearch.TauEmbedding.SzegedyTheorem5InteriorNormQuan
public import Qatlib.Concepts.Search.Walks.WalkSearch.TauEmbedding.BipartiteTauCorrespondence
public import Qatlib.Concepts.Search.Walks.WalkSearch.Spectral.SzegedySpectral

@[expose] public section

/-!
# Branch actions of the printed plus-I detector walk

This module computes the actions of the printed plus-I reflection and walk words on both control
branches. The uncontrolled branch of the reflection retains the marker, whereas a complete walk
word acts identically there.

For row preserving access, `plusIWalkWord_flagShear` describes the controlled branch by
`printedFlagShear`. This yields involutivity and the parity formula
`printedWalkBlock_period_two` for repeated walk words. The quantum walk spectral framework is
developed in [Szegedy2004].

## Main statements

* `plusIReflectionWord_uncontrolled_marker`: The uncontrolled reflection branch acts as the
  marker.
* `plusIWalkWord_flagShear`: The controlled walk branch acts by a flag shear.
* `printedWalkBlock_period_two`: Repeated printed walk words depend only on parity.

## References

* [Szegedy, 2004][Szegedy2004]
-/

set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

open Matrix
open Qatlib
open Qatlib.Concepts.WalkSearch.MnrsAmplify
open Qatlib
open Qatlib
open Qatlib
open Qatlib.Concepts.WalkSearch.Th4Expander
open scoped Kronecker

open Qatlib.Foundations.PureStateMath

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Concepts.WalkSearch.Detection
open Qatlib.Concepts.WalkSearch.TwoLevelLower

namespace Qatlib.Concepts.WalkSearch.FrameSpectral
open Matrix
open Qatlib
open scoped Kronecker

/-- Evaluating a detection word with a leading instruction applies that instruction to the state
obtained from the remaining word. -/
private theorem evaluate_cons {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix (I × I) (I × I) ℂ) (S : Finset I) (s : DetectionStep I)
    (ss : List (DetectionStep I)) (w : QState (DetectionSpace I)) :
    (detectionEvaluate U S (s :: ss) *ᵥ w)
      = (detectionInstruction U S s) *ᵥ (detectionEvaluate U S ss *ᵥ w) := by
  have h : detectionEvaluate U S (s :: ss)
      = detectionInstruction U S s * detectionEvaluate U S ss := rfl
  rw [h, ← Matrix.mulVec_mulVec w]

/-- Expands the action of three leading detection instructions into three nested matrix actions. -/
private theorem evaluate_cons3 {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix (I × I) (I × I) ℂ) (S : Finset I)
    (s1 s2 s3 : DetectionStep I) (ss : List (DetectionStep I)) (w : QState (DetectionSpace I)) :
    (detectionEvaluate U S (s1 :: s2 :: s3 :: ss) *ᵥ w)
      = (detectionInstruction U S s1 *ᵥ
          (detectionInstruction U S s2 *ᵥ
            (detectionInstruction U S s3 *ᵥ (detectionEvaluate U S ss *ᵥ w)))) := by
  rw [evaluate_cons U S s1 (s2 :: s3 :: ss) w,
    evaluate_cons U S s2 (s3 :: ss) w,
    evaluate_cons U S s3 ss w]

/-- Expands the action of two leading detection instructions into two nested matrix actions. -/
private theorem evaluate_cons2 {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix (I × I) (I × I) ℂ) (S : Finset I)
    (s1 s2 : DetectionStep I) (ss : List (DetectionStep I)) (w : QState (DetectionSpace I)) :
    (detectionEvaluate U S (s1 :: s2 :: ss) *ᵥ w)
      = (detectionInstruction U S s1 *ᵥ
          (detectionInstruction U S s2 *ᵥ (detectionEvaluate U S ss *ᵥ w))) := by
  rw [evaluate_cons U S s1 (s2 :: ss) w, evaluate_cons U S s2 ss w]

/-- Expands the printed plus-I reflection word into forward row access, marking, and backward
row access. -/
private theorem evaluate_reflection {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix (I × I) (I × I) ℂ) (S : Finset I) (j : I) (w : QState (DetectionSpace I)) :
    (detectionEvaluate U S (plusIReflectionWord j) *ᵥ w)
      = (detectionInstruction U S .rowForward *ᵥ
          (detectionMarkGate S *ᵥ (detectionInstruction U S .rowBackward *ᵥ w))) := by
  have hlist : plusIReflectionWord j
      = .rowForward :: (.marker :: (.rowBackward :: [])) := rfl
  have hmarker : detectionInstruction U S .marker = detectionMarkGate S := rfl
  have hnil : detectionEvaluate U S [] = 1 := rfl
  rw [hlist, evaluate_cons3 U S .rowForward .marker .rowBackward [] w, hmarker, hnil,
    Matrix.one_mulVec]

/-- Expands the printed plus-I walk word into the two controlled swap and row access reflection
blocks. -/
private theorem evaluate_walk {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix (I × I) (I × I) ℂ) (S : Finset I) (j : I) (w : QState (DetectionSpace I)) :
    (detectionEvaluate U S (plusIWalkWord j) *ᵥ w)
      = (detectionControlledSwap *ᵥ
          (detectionInstruction U S .rowForward *ᵥ
            (detectionMarkGate S *ᵥ
              (detectionInstruction U S .rowBackward *ᵥ
                (detectionControlledSwap *ᵥ
                  (detectionInstruction U S .rowForward *ᵥ
                    (detectionMarkGate S *ᵥ
                      (detectionInstruction U S .rowBackward *ᵥ w)))))))) := by
  have hlist : plusIWalkWord j
      = .fixed detectionControlledSwap :: .rowForward :: .marker :: .rowBackward
        :: .fixed detectionControlledSwap :: .rowForward :: .marker :: .rowBackward
        :: [] := rfl
  have hmarker : detectionInstruction U S .marker = detectionMarkGate S := rfl
  have hfixed : detectionInstruction U S (.fixed detectionControlledSwap)
      = detectionControlledSwap := rfl
  have hnil : detectionEvaluate U S [] = 1 := rfl
  rw [hlist,
    evaluate_cons3 U S (.fixed detectionControlledSwap) .rowForward .marker
      (.rowBackward :: (.fixed detectionControlledSwap :: .rowForward :: .marker
        :: .rowBackward :: [])) w,
    evaluate_cons3 U S .rowBackward (.fixed detectionControlledSwap) .rowForward
      (.marker :: .rowBackward :: []) w,
    evaluate_cons2 U S .marker .rowBackward [] w,
    hmarker, hfixed, hnil, Matrix.one_mulVec]

/-- A selected matrix family acts identically on the false control branch when its false branch
matrix is the identity. -/
private theorem select_uncontrolled {D : Type} [Fintype D] [DecidableEq D]
    (f : Bool → Matrix D D ℂ) (hf : f false = 1) (v : QState (Bool × D)) :
    ∀ (d : D), (Qatlib.Concepts.BlockEncoding.LCU.select f *ᵥ v) (false, d) = v (false, d) := by
  classical
  intro d
  have hpoint : ∀ (b : Bool) (e : D),
      (Qatlib.Concepts.BlockEncoding.LCU.select f) (false, d) (b, e)
        = if b = false then (if d = e then 1 else 0) else 0 := by
    intro b e
    by_cases hb : b = false
    · subst hb
      simp only [Qatlib.Concepts.BlockEncoding.LCU.select, Matrix.of_apply, hf,
          Matrix.one_apply]
    · have hbe : ¬ ((false, d).1 = (b, e).1) := by
        intro h
        exact hb h.symm
      simp only [Qatlib.Concepts.BlockEncoding.LCU.select, Matrix.of_apply, ite_eq_right hbe,
          ite_eq_right hb]
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_eq_single (false, d)]
  · rw [hpoint false d, ite_eq_left rfl, ite_eq_left rfl]
    exact one_mul _
  · intro q hq
    rcases q with ⟨b, e⟩
    rw [hpoint b e]
    by_cases hb : b = false
    · have hne : d ≠ e := by
        intro hde
        exact hq (Prod.ext hb hde.symm)
      simp [hne]
    · simp [hb]

/-- Forward row access leaves all amplitudes on the false control branch unchanged. -/
private theorem rowForward_uncontrolled {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix (I × I) (I × I) ℂ) (S : Finset I) (w : QState (DetectionSpace I))
    (d : Bool × (I × I)) :
    (detectionInstruction U S .rowForward *ᵥ w) (false, d) = w (false, d) := by
  have hrf : detectionInstruction U S .rowForward
      = Qatlib.Concepts.BlockEncoding.LCU.select (fun b : Bool => if b then (1 : Matrix Bool Bool ℂ)⊗ₖU else 1) := rfl
  rw [hrf]
  exact select_uncontrolled _ (by rfl) w d

/-- Backward row access leaves all amplitudes on the false control branch unchanged. -/
private theorem rowBackward_uncontrolled {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix (I × I) (I × I) ℂ) (S : Finset I) (w : QState (DetectionSpace I))
    (d : Bool × (I × I)) :
    (detectionInstruction U S .rowBackward *ᵥ w) (false, d) = w (false, d) := by
  have hrb : detectionInstruction U S .rowBackward
      = Qatlib.Concepts.BlockEncoding.LCU.select (fun b : Bool => if b then (1 : Matrix Bool Bool ℂ)⊗ₖUᴴ else 1) := rfl
  rw [hrb]
  exact select_uncontrolled _ (by rfl) w d

/-- The controlled swap leaves all amplitudes on the false control branch unchanged. -/
private theorem cs_uncontrolled {I : Type} [Fintype I] [DecidableEq I]
    (w : QState (DetectionSpace I)) (d : Bool × (I × I)) :
    (detectionControlledSwap *ᵥ w) (false, d) = w (false, d) := by
  have hcs : detectionControlledSwap
      = Qatlib.Concepts.BlockEncoding.LCU.select (fun b : Bool => if b then
          (1 : Matrix Bool Bool ℂ)⊗ₖ(SwapGate : Matrix (I × I) (I × I) ℂ) else 1) := rfl
  rw [hcs]
  exact select_uncontrolled _ (by rfl) w d

/-- The detection marking gate acts by precomposition with `detectionMarkPermutation`. -/
theorem marker_apply {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset I) (w : QState (DetectionSpace I)) (p : DetectionSpace I) :
    (detectionMarkGate S *ᵥ w) p = w (detectionMarkPermutation S p) := by
  have h : detectionMarkGate S *ᵥ w
      = ApplyGate (permMatrix (detectionMarkPermutation S)) w := rfl
  rw [h]
  exact applyGate_permMatrix (detectionMarkPermutation_involutive S) w p

/-- On the false control branch, conjugating the marking gate by row access has the same action
as the marking gate. -/
private theorem reflection_marker {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix (I × I) (I × I) ℂ) (S : Finset I) (w : QState (DetectionSpace I))
    (d : Bool × (I × I)) :
    (detectionInstruction U S .rowForward *ᵥ
      (detectionMarkGate S *ᵥ (detectionInstruction U S .rowBackward *ᵥ w))) (false, d)
      = (detectionMarkGate S *ᵥ w) (false, d) := by
  obtain ⟨c, xy⟩ := d
  obtain ⟨x, y⟩ := xy
  have hσ : detectionMarkPermutation S (false, c, (x, y))
      = (false, c ^^ decide (x ∈ S), (x, y)) := rfl
  have hrf : (detectionInstruction U S .rowForward *ᵥ
      (detectionMarkGate S *ᵥ (detectionInstruction U S .rowBackward *ᵥ w))) (false, c, (x, y))
      = (detectionMarkGate S *ᵥ (detectionInstruction U S .rowBackward *ᵥ w)) (false, c, (x, y)) :=
    rowForward_uncontrolled U S _ (c, (x, y))
  rw [hrf]
  have hmk : (detectionMarkGate S *ᵥ (detectionInstruction U S .rowBackward *ᵥ w))
      (false, c, (x, y))
      = (detectionInstruction U S .rowBackward *ᵥ w) (detectionMarkPermutation S (false, c, (x, y))) :=
    marker_apply S _ _
  rw [hmk, hσ]
  have hrb : (detectionInstruction U S .rowBackward *ᵥ w) (false, c ^^ decide (x ∈ S), (x, y))
      = w (false, c ^^ decide (x ∈ S), (x, y)) :=
    rowBackward_uncontrolled U S w (c ^^ decide (x ∈ S), (x, y))
  rw [hrb]
  rw [marker_apply S w (false, c, (x, y)), hσ]

/-- The printed plus-I reflection word acts as the marking gate on the false control branch. -/
theorem plusIReflectionWord_uncontrolled_marker {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset I) (U : Matrix (I × I) (I × I) ℂ) (j : I)
    (v : QState (DetectionSpace I)) :
    ∀ (c : Bool) (xy : I × I),
      (detectionEvaluate U S (plusIReflectionWord j) *ᵥ v) (false, c, xy)
        = (detectionMarkGate S *ᵥ v) (false, c, xy) := by
  intro c xy
  rw [evaluate_reflection U S j v]
  exact reflection_marker U S v (c, xy)

/-- The printed plus-I walk word leaves every amplitude on the false control branch unchanged. -/
theorem plusIWalkWord_uncontrolled_identity {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset I) (U : Matrix (I × I) (I × I) ℂ) (j : I)
    (v : QState (DetectionSpace I)) :
    ∀ (c : Bool) (xy : I × I),
      (detectionEvaluate U S (plusIWalkWord j) *ᵥ v) (false, c, xy)
        = v (false, c, xy) := by
  intro c xy
  obtain ⟨x, y⟩ := xy
  have hσ : detectionMarkPermutation S (false, c, (x, y))
      = (false, c ^^ decide (x ∈ S), (x, y)) := rfl
  rw [evaluate_walk U S j v]
  have hcs1 : (detectionControlledSwap *ᵥ
      (detectionInstruction U S .rowForward *ᵥ
        (detectionMarkGate S *ᵥ
          (detectionInstruction U S .rowBackward *ᵥ
            (detectionControlledSwap *ᵥ
              (detectionInstruction U S .rowForward *ᵥ
                (detectionMarkGate S *ᵥ
                  (detectionInstruction U S .rowBackward *ᵥ v)))))))) (false, c, (x, y))
      = (detectionInstruction U S .rowForward *ᵥ
        (detectionMarkGate S *ᵥ
          (detectionInstruction U S .rowBackward *ᵥ
            (detectionControlledSwap *ᵥ
              (detectionInstruction U S .rowForward *ᵥ
                (detectionMarkGate S *ᵥ
                  (detectionInstruction U S .rowBackward *ᵥ v))))))) (false, c, (x, y)) :=
    cs_uncontrolled _ (c, (x, y))
  rw [hcs1]
  have hr1 : (detectionInstruction U S .rowForward *ᵥ
      (detectionMarkGate S *ᵥ
        (detectionInstruction U S .rowBackward *ᵥ
          (detectionControlledSwap *ᵥ
            (detectionInstruction U S .rowForward *ᵥ
              (detectionMarkGate S *ᵥ
                (detectionInstruction U S .rowBackward *ᵥ v))))))) (false, c, (x, y))
      = (detectionMarkGate S *ᵥ
        (detectionControlledSwap *ᵥ
          (detectionInstruction U S .rowForward *ᵥ
            (detectionMarkGate S *ᵥ
              (detectionInstruction U S .rowBackward *ᵥ v))))) (false, c, (x, y)) :=
    reflection_marker U S _ (c, (x, y))
  rw [hr1]
  have hmk : (detectionMarkGate S *ᵥ
      (detectionControlledSwap *ᵥ
        (detectionInstruction U S .rowForward *ᵥ
          (detectionMarkGate S *ᵥ
            (detectionInstruction U S .rowBackward *ᵥ v))))) (false, c, (x, y))
      = (detectionControlledSwap *ᵥ
        (detectionInstruction U S .rowForward *ᵥ
          (detectionMarkGate S *ᵥ
            (detectionInstruction U S .rowBackward *ᵥ v))))
        (detectionMarkPermutation S (false, c, (x, y))) :=
    marker_apply S _ _
  rw [hmk, hσ]
  have hcs2 : (detectionControlledSwap *ᵥ
      (detectionInstruction U S .rowForward *ᵥ
        (detectionMarkGate S *ᵥ
          (detectionInstruction U S .rowBackward *ᵥ v))))
        (false, c ^^ decide (x ∈ S), (x, y))
      = (detectionInstruction U S .rowForward *ᵥ
        (detectionMarkGate S *ᵥ
          (detectionInstruction U S .rowBackward *ᵥ v)))
        (false, c ^^ decide (x ∈ S), (x, y)) :=
    cs_uncontrolled _ (c ^^ decide (x ∈ S), (x, y))
  rw [hcs2]
  have hr2 : (detectionInstruction U S .rowForward *ᵥ
      (detectionMarkGate S *ᵥ
        (detectionInstruction U S .rowBackward *ᵥ v)))
        (false, c ^^ decide (x ∈ S), (x, y))
      = (detectionMarkGate S *ᵥ v) (false, c ^^ decide (x ∈ S), (x, y)) :=
    reflection_marker U S v (c ^^ decide (x ∈ S), (x, y))
  rw [hr2]
  have hmk2 : (detectionMarkGate S *ᵥ v) (false, c ^^ decide (x ∈ S), (x, y))
      = v (detectionMarkPermutation S (false, c ^^ decide (x ∈ S), (x, y))) :=
    marker_apply S v _
  rw [hmk2]
  rw [← hσ, detectionMarkPermutation_involutive S (false, c, (x, y))]

/-- The detection phase gate leaves the false control branch unchanged. -/
private theorem phase_uncontrolled {I : Type} [Fintype I] [DecidableEq I] (j : I)
    (w : QState (DetectionSpace I)) (d : Bool × (I × I)) :
    (detectionPhase j *ᵥ w) (false, d) = w (false, d) := by
  classical
  have hdiag : ∀ p : DetectionSpace I,
      (detectionPhase j *ᵥ w) p
        = (if p.1 then if p.2.1 = false ∧ p.2.2.2 = j then 1 else -1 else 1) * w p := by
    intro p
    unfold detectionPhase
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_eq_single p]
    · simp only [Matrix.diagonal_apply, reduceIte]
    · intro q hq
      simp only [Matrix.diagonal_apply, ite_eq_right (Ne.symm hq), zero_mul]
  rw [hdiag]
  simp

/-- The corrected detection reflection word acts identically on the false control branch. -/
theorem correctedReflectionWord_uncontrolled_identity {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset I) (U : Matrix (I × I) (I × I) ℂ) (j : I)
    (v : QState (DetectionSpace I)) :
    ∀ (c : Bool) (xy : I × I),
      (detectionEvaluate U S (detectionReflectionWord j) *ᵥ v) (false, c, xy)
        = v (false, c, xy) := by
  intro c xy
  obtain ⟨x, y⟩ := xy
  have hσ : detectionMarkPermutation S (false, c, (x, y))
      = (false, c ^^ decide (x ∈ S), (x, y)) := rfl
  have hlist : detectionReflectionWord j
      = .rowForward :: (.marker :: (.fixed (detectionPhase j)
        :: (.marker :: (.rowBackward :: [])))) := rfl
  have hmarker : detectionInstruction U S .marker = detectionMarkGate S := rfl
  have hphase : detectionInstruction U S (.fixed (detectionPhase j)) = detectionPhase j := rfl
  have hnil : detectionEvaluate U S [] = 1 := rfl
  rw [hlist,
    evaluate_cons3 U S .rowForward .marker (.fixed (detectionPhase j))
      (.marker :: (.rowBackward :: [])) v,
    evaluate_cons2 U S .marker .rowBackward [] v,
    hmarker, hphase, hnil, Matrix.one_mulVec]

  have hrf : (detectionInstruction U S .rowForward *ᵥ
      (detectionMarkGate S *ᵥ (detectionPhase j *ᵥ
        (detectionMarkGate S *ᵥ (detectionInstruction U S .rowBackward *ᵥ v)))))
        (false, c, (x, y))
      = (detectionMarkGate S *ᵥ (detectionPhase j *ᵥ
        (detectionMarkGate S *ᵥ (detectionInstruction U S .rowBackward *ᵥ v))))
        (false, c, (x, y)) :=
    rowForward_uncontrolled U S _ (c, (x, y))
  rw [hrf]
  have hmk1 : (detectionMarkGate S *ᵥ (detectionPhase j *ᵥ
      (detectionMarkGate S *ᵥ (detectionInstruction U S .rowBackward *ᵥ v))))
      (false, c, (x, y))
      = (detectionPhase j *ᵥ
        (detectionMarkGate S *ᵥ (detectionInstruction U S .rowBackward *ᵥ v)))
        (detectionMarkPermutation S (false, c, (x, y))) :=
    marker_apply S _ _
  rw [hmk1, hσ]
  have hph : (detectionPhase j *ᵥ
      (detectionMarkGate S *ᵥ (detectionInstruction U S .rowBackward *ᵥ v)))
      (false, c ^^ decide (x ∈ S), (x, y))
      = (detectionMarkGate S *ᵥ (detectionInstruction U S .rowBackward *ᵥ v))
        (false, c ^^ decide (x ∈ S), (x, y)) :=
    phase_uncontrolled j _ (c ^^ decide (x ∈ S), (x, y))
  rw [hph]
  have hmk2 : (detectionMarkGate S *ᵥ (detectionInstruction U S .rowBackward *ᵥ v))
      (false, c ^^ decide (x ∈ S), (x, y))
      = (detectionInstruction U S .rowBackward *ᵥ v)
        (detectionMarkPermutation S (false, c ^^ decide (x ∈ S), (x, y))) :=
    marker_apply S _ _
  rw [hmk2]
  have hrb : (detectionInstruction U S .rowBackward *ᵥ v)
      (detectionMarkPermutation S (false, c ^^ decide (x ∈ S), (x, y)))
      = v (detectionMarkPermutation S (false, c ^^ decide (x ∈ S), (x, y))) :=
    rowBackward_uncontrolled U S v _
  rw [hrb]
  rw [← hσ, detectionMarkPermutation_involutive S (false, c, (x, y))]

/-- The half walk acts on the false control branch by precomposition with the marking
permutation. -/
private theorem halfWalk_uncontrolled {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset I) (U : Matrix (I × I) (I × I) ℂ) (w : QState (DetectionSpace I))
    (c : Bool) (xy : I × I) :
    (detectionControlledSwap *ᵥ
      (detectionInstruction U S .rowForward *ᵥ
        (detectionMarkGate S *ᵥ (detectionInstruction U S .rowBackward *ᵥ w))))
        (false, c, xy)
      = w (detectionMarkPermutation S (false, c, xy)) := by
  obtain ⟨x, y⟩ := xy
  have hσ : detectionMarkPermutation S (false, c, (x, y))
      = (false, c ^^ decide (x ∈ S), (x, y)) := rfl
  have hcs : (detectionControlledSwap *ᵥ
      (detectionInstruction U S .rowForward *ᵥ
        (detectionMarkGate S *ᵥ (detectionInstruction U S .rowBackward *ᵥ w))))
        (false, c, (x, y))
      = (detectionInstruction U S .rowForward *ᵥ
        (detectionMarkGate S *ᵥ (detectionInstruction U S .rowBackward *ᵥ w)))
        (false, c, (x, y)) := cs_uncontrolled _ (c, (x, y))
  rw [hcs]
  have hrf : (detectionInstruction U S .rowForward *ᵥ
      (detectionMarkGate S *ᵥ (detectionInstruction U S .rowBackward *ᵥ w))) (false, c, (x, y))
      = (detectionMarkGate S *ᵥ (detectionInstruction U S .rowBackward *ᵥ w)) (false, c, (x, y)) :=
    rowForward_uncontrolled U S _ (c, (x, y))
  rw [hrf]
  have hmk : (detectionMarkGate S *ᵥ (detectionInstruction U S .rowBackward *ᵥ w))
      (false, c, (x, y))
      = (detectionInstruction U S .rowBackward *ᵥ w) (detectionMarkPermutation S (false, c, (x, y))) :=
    marker_apply S _ _
  rw [hmk, hσ]
  have hrb : (detectionInstruction U S .rowBackward *ᵥ w) (false, c ^^ decide (x ∈ S), (x, y))
      = w (false, c ^^ decide (x ∈ S), (x, y)) :=
    rowBackward_uncontrolled U S w (c ^^ decide (x ∈ S), (x, y))
  rw [hrb]

/-- Prepending a printed plus-I walk word does not change the false control branch of the
remaining word's output. -/
private theorem walkWord_append_uncontrolled {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset I) (U : Matrix (I × I) (I × I) ℂ) (j : I)
    (rest : List (DetectionStep I)) (v : QState (DetectionSpace I)) :
    ∀ (c : Bool) (xy : I × I),
      (detectionEvaluate U S (plusIWalkWord j ++ rest) *ᵥ v) (false, c, xy)
        = (detectionEvaluate U S rest *ᵥ v) (false, c, xy) := by
  intro c xy
  obtain ⟨x, y⟩ := xy
  have hσ : detectionMarkPermutation S (false, c, (x, y))
      = (false, c ^^ decide (x ∈ S), (x, y)) := rfl
  have hcons : plusIWalkWord j ++ rest
      = .fixed detectionControlledSwap :: .rowForward :: .marker :: .rowBackward
        :: .fixed detectionControlledSwap :: .rowForward :: .marker :: .rowBackward
        :: rest := rfl
  have hmarker : detectionInstruction U S .marker = detectionMarkGate S := rfl
  have hfixed : detectionInstruction U S (.fixed detectionControlledSwap)
      = detectionControlledSwap := rfl
  rw [hcons,
    evaluate_cons3 U S (.fixed detectionControlledSwap) .rowForward .marker
      (.rowBackward :: (.fixed detectionControlledSwap :: .rowForward :: .marker :: .rowBackward
        :: rest)) v,
    evaluate_cons3 U S .rowBackward (.fixed detectionControlledSwap) .rowForward
      (.marker :: .rowBackward :: rest) v,
    evaluate_cons2 U S .marker .rowBackward rest v,
    hmarker, hfixed]

  have hinner : (detectionControlledSwap *ᵥ
      (detectionInstruction U S .rowForward *ᵥ
        (detectionMarkGate S *ᵥ
          (detectionInstruction U S .rowBackward *ᵥ
            (detectionControlledSwap *ᵥ
              (detectionInstruction U S .rowForward *ᵥ
                (detectionMarkGate S *ᵥ
                  (detectionInstruction U S .rowBackward *ᵥ
                    (detectionEvaluate U S rest *ᵥ v))))))))) (false, c, (x, y))
      = (detectionControlledSwap *ᵥ
        (detectionInstruction U S .rowForward *ᵥ
          (detectionMarkGate S *ᵥ
            (detectionInstruction U S .rowBackward *ᵥ
              (detectionEvaluate U S rest *ᵥ v)))))
        (detectionMarkPermutation S (false, c, (x, y))) :=
    halfWalk_uncontrolled S U
      (detectionControlledSwap *ᵥ
        (detectionInstruction U S .rowForward *ᵥ
          (detectionMarkGate S *ᵥ
            (detectionInstruction U S .rowBackward *ᵥ
              (detectionEvaluate U S rest *ᵥ v))))) c (x, y)
  rw [hinner, hσ]

  have houter : (detectionControlledSwap *ᵥ
      (detectionInstruction U S .rowForward *ᵥ
        (detectionMarkGate S *ᵥ
          (detectionInstruction U S .rowBackward *ᵥ
            (detectionEvaluate U S rest *ᵥ v))))) (false, c ^^ decide (x ∈ S), (x, y))
      = (detectionEvaluate U S rest *ᵥ v) (false, c, (x, y)) := by
    have h := halfWalk_uncontrolled S U (detectionEvaluate U S rest *ᵥ v)
      (c ^^ decide (x ∈ S)) (x, y)
    rw [h]
    rw [← hσ, detectionMarkPermutation_involutive S (false, c, (x, y))]
  rw [houter]

/-- Any number of repeated printed plus-I walk words acts identically on the false control
branch. -/
theorem printedWalkBlock_uncontrolled_identity {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset I) (U : Matrix (I × I) (I × I) ℂ) (j : I) (K : ℕ)
    (v : QState (DetectionSpace I)) :
    ∀ (c : Bool) (xy : I × I),
      (detectionEvaluate U S (List.replicate K (plusIWalkWord j)).flatten *ᵥ v) (false, c, xy)
        = v (false, c, xy) := by
  intro c xy
  induction K with
  | zero =>
      have hnil : detectionEvaluate U S [] = 1 := rfl
      simp only [List.replicate_zero, List.flatten_nil, hnil, Matrix.one_mulVec]
  | succ K ih =>
      have hlist : List.flatten (List.replicate (Nat.succ K) (plusIWalkWord j))
          = plusIWalkWord j ++ List.flatten (List.replicate K (plusIWalkWord j)) := by
        simp [List.replicate_succ, List.flatten_cons]
      rw [hlist]
      rw [walkWord_append_uncontrolled S U j (List.flatten (List.replicate K (plusIWalkWord j))) v
        c xy]
      exact ih

/-- For unitary row access, the forward detection instruction multiplied by the backward
instruction is the identity. -/
theorem rowAccess_reverse_matrix {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix (I × I) (I × I) ℂ) (hU : U ∈ Matrix.unitaryGroup (I × I) ℂ)
    (S : Finset I) :
    (detectionInstruction U S .rowForward) * (detectionInstruction U S .rowBackward) = 1 := by
  have hUstar : U * Uᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hU
    simpa only [Matrix.star_eq_conjTranspose] using! h
  have hrf : detectionInstruction U S .rowForward
      = Qatlib.Concepts.BlockEncoding.LCU.select (fun b : Bool => if b then (1 : Matrix Bool Bool ℂ)⊗ₖU else 1) := rfl
  have hrb : detectionInstruction U S .rowBackward
      = Qatlib.Concepts.BlockEncoding.LCU.select (fun b : Bool => if b then (1 : Matrix Bool Bool ℂ)⊗ₖUᴴ else 1) := rfl
  rw [hrf, hrb]
  have hone : (1 : Matrix Bool Bool ℂ)⊗ₖ(1 : Matrix (I × I) (I × I) ℂ)
      = 1 := kroneckerMap_one_one (· * ·) (by simp) (by simp) (by simp)
  have hkron : ((1 : Matrix Bool Bool ℂ)⊗ₖU) * ((1 : Matrix Bool Bool ℂ)⊗ₖUᴴ) = 1 := by
    have h1 := mul_kronecker_mul (1 : Matrix Bool Bool ℂ) (1 : Matrix Bool Bool ℂ) U Uᴴ
    rw [Matrix.one_mul, hUstar, hone] at h1
    exact h1.symm
  have hf0 : (fun bb : Bool => if bb then (1 : Matrix Bool Bool ℂ)⊗ₖU else 1) false = 1 := by
    simp
  have hf1 : (fun bb : Bool => if bb then (1 : Matrix Bool Bool ℂ)⊗ₖU else 1) true
      = (1 : Matrix Bool Bool ℂ)⊗ₖU := by
    simp
  have hg0 : (fun bb : Bool => if bb then (1 : Matrix Bool Bool ℂ)⊗ₖUᴴ else 1) false = 1 := by
    simp
  have hg1 : (fun bb : Bool => if bb then (1 : Matrix Bool Bool ℂ)⊗ₖUᴴ else 1) true
      = (1 : Matrix Bool Bool ℂ)⊗ₖUᴴ := by
    simp
  apply Matrix.ext
  intro i j
  obtain ⟨b, d⟩ := i
  obtain ⟨b', d'⟩ := j
  simp only [Matrix.mul_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single b]
  · by_cases hbb : b = b'
    · subst hbb
      cases b with
      | false =>
        have hsum : ∑ y : Bool × (I × I),
            (1 : Matrix (Bool × (I × I)) (Bool × (I × I)) ℂ) d y
              * (1 : Matrix (Bool × (I × I)) (Bool × (I × I)) ℂ) y d'
            = (1 : Matrix (Bool × (I × I)) (Bool × (I × I)) ℂ) d d' := by
          have h := Matrix.mul_apply
            (M := (1 : Matrix (Bool × (I × I)) (Bool × (I × I)) ℂ))
            (N := (1 : Matrix (Bool × (I × I)) (Bool × (I × I)) ℂ)) (i := d) (k := d')
          rw [Matrix.one_mul] at h
          exact h.symm
        simp only [Qatlib.Concepts.BlockEncoding.LCU.select, Matrix.of_apply, ite_true, hf0,
            hg0]
        rw [hsum, Matrix.one_apply]
        simp
      | true =>
        have hsum : ∑ y : Bool × (I × I),
            ((1 : Matrix Bool Bool ℂ)⊗ₖU) d y * ((1 : Matrix Bool Bool ℂ)⊗ₖUᴴ) y d'
            = (((1 : Matrix Bool Bool ℂ)⊗ₖU) * ((1 : Matrix Bool Bool ℂ)⊗ₖUᴴ)) d d' := by
          have h := Matrix.mul_apply
            (M := ((1 : Matrix Bool Bool ℂ)⊗ₖU))
            (N := ((1 : Matrix Bool Bool ℂ)⊗ₖUᴴ)) (i := d) (k := d')
          exact h.symm
        simp only [Qatlib.Concepts.BlockEncoding.LCU.select, Matrix.of_apply, ite_true]
        rw [hsum, hkron, Matrix.one_apply]
        simp
    · simp only [Qatlib.Concepts.BlockEncoding.LCU.select, Matrix.of_apply, ite_eq_right hbb]
      simp [hbb]
  · intro b'' hb''
    simp only [Qatlib.Concepts.BlockEncoding.LCU.select, Matrix.of_apply,
        ite_eq_right (Ne.symm hb'')]
    simp

/-- The Kronecker product of an identity matrix with `M` acts by `M` on each fixed
first-coordinate slice. -/
private theorem kronecker_one_mulVec {D E : Type} [Fintype D] [Fintype E] [DecidableEq D]
    (M : Matrix E E ℂ) (g : D × E → ℂ) (b : D) (q : E) :
    (((1 : Matrix D D ℂ) ⊗ₖ M) *ᵥ g) (b, q) = (M *ᵥ (fun e ↦ g (b, e))) q := by
  classical
  have h2 : ∀ (j₂ : E), ((1 : Matrix D D ℂ) ⊗ₖ M) (b, q) (b, j₂) = M q j₂ := by
    intro j₂
    simp
  have h0 : ∀ (j₁ : D) (j₂ : E), j₁ ≠ b →
      ((1 : Matrix D D ℂ) ⊗ₖ M) (b, q) (j₁, j₂) = 0 := by
    intro j₁ j₂ h
    simp [Ne.symm h]
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single b]
  · refine Finset.sum_congr rfl ?_
    intro j₂ _
    rw [h2 j₂]
  · intro j hj
    refine Finset.sum_eq_zero ?_
    intro j₂ _
    rw [h0 j j₂ hj]
    simp

/-- On the true control branch, a selected matrix family acts by its true branch matrix on the
corresponding slice. -/
private theorem select_controlled {D : Type} [Fintype D] [DecidableEq D]
    (f : Bool → Matrix D D ℂ) (w : QState (Bool × D)) (d : D) :
    (Qatlib.Concepts.BlockEncoding.LCU.select f *ᵥ w) (true, d) = (f true *ᵥ (fun e ↦ w (true, e))) d := by
  classical
  have hT : ∀ (e : D), (Qatlib.Concepts.BlockEncoding.LCU.select f) (true, d) (true, e) = f true d e := by
    intro e
    simp [Qatlib.Concepts.BlockEncoding.LCU.select, Matrix.of_apply]
  have hF : ∀ (b : Bool) (e : D), b ≠ true →
      (Qatlib.Concepts.BlockEncoding.LCU.select f) (true, d) (b, e) = 0 := by
    intro b e hb
    have hbe : ¬ ((true, d).1 = (b, e).1) := by
      intro h
      exact hb h.symm
    simp [Qatlib.Concepts.BlockEncoding.LCU.select, Matrix.of_apply, hbe]
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single true]
  · refine Finset.sum_congr rfl ?_
    intro e _
    rw [hT e]
  · intro b hb
    refine Finset.sum_eq_zero ?_
    intro e _
    rw [hF b e hb]
    simp

/-- The swap gate acts by exchanging the two coordinates of the input state. -/
private theorem swapGate_mulVec {I : Type} [Fintype I] [DecidableEq I]
    (f : I × I → ℂ) (p : I × I) :
    (SwapGate *ᵥ f) p = f (Prod.swap p) := by
  classical
  have hT : ∀ (q : I × I), q = Prod.swap p → SwapGate p q = 1 := by
    intro q hq
    subst hq
    simp [SwapGate, permMatrix, Matrix.of_apply, Prod.swap_swap]
  have hF : ∀ (q : I × I), q ≠ Prod.swap p → SwapGate p q = 0 := by
    intro q hq
    have hne : ¬ (p = Prod.swap q) := by
      intro hh
      have hq' : Prod.swap p = q := by rw [hh]; exact Prod.swap_swap q
      exact hq hq'.symm
    simp [SwapGate, permMatrix, Matrix.of_apply, hne]
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_eq_single (Prod.swap p)]
  · rw [hT (Prod.swap p) rfl]
    simp
  · intro q hq
    rw [hF q hq]
    simp

/-- Evaluation of concatenated detection words is the product of their evaluation matrices. -/
private theorem evaluate_append {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix (I × I) (I × I) ℂ) (S : Finset I)
    (xs ys : List (DetectionStep I)) :
    detectionEvaluate U S (xs ++ ys) = detectionEvaluate U S xs * detectionEvaluate U S ys := by
  induction xs with
  | nil => simp [detectionEvaluate]
  | cons x xs ih => simp [detectionEvaluate, ih, Matrix.mul_assoc]

/-- If `V * W = 1`, applying `W` and then `V` returns every coordinate of the original vector. -/
private theorem rowAccess_roundtrip {I : Type} [Fintype I] [DecidableEq I]
    (V W : Matrix I I ℂ) (hVW : V * W = 1) (f : I → ℂ) (y : I) :
    (V *ᵥ (W *ᵥ f)) y = f y := by
  rw [Matrix.mulVec_mulVec, hVW, Matrix.one_mulVec]

/-- On the true control branch, the detection controlled swap exchanges the two vertex registers
and preserves the flag. -/
private theorem cs_controlled {I : Type} [Fintype I] [DecidableEq I]
    (w : QState (DetectionSpace I)) :
    ∀ (c : Bool) (x y : I),
      (detectionControlledSwap *ᵥ w) (true, c, (x, y)) = w (true, c, (y, x)) := by
  intro c x y
  have hcs : detectionControlledSwap
      = Qatlib.Concepts.BlockEncoding.LCU.select (fun b : Bool => if b then
          (1 : Matrix Bool Bool ℂ)⊗ₖ(SwapGate : Matrix (I × I) (I × I) ℂ) else 1) := rfl
  rw [hcs]
  rw [select_controlled]
  simp only [eq_self, ite_true]
  rw [kronecker_one_mulVec]
  rw [swapGate_mulVec]
  rfl

/-- If row access acts slice by slice through `V`, its controlled forward instruction applies
`V` to each fixed row and flag slice. -/
private theorem rowForward_controlled {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset I) (U : Matrix (I × I) (I × I) ℂ) (V : Matrix I I ℂ)
    (hVf : ∀ (f : I × I → ℂ) (x y : I), (U *ᵥ f) (x, y) = (V *ᵥ (fun e ↦ f (x, e))) y)
    (w : QState (DetectionSpace I)) :
    ∀ (c : Bool) (x y : I),
      (detectionInstruction U S .rowForward *ᵥ w) (true, c, (x, y))
        = (V *ᵥ (fun e ↦ w (true, c, (x, e)))) y := by
  intro c x y
  have hrf : detectionInstruction U S .rowForward
      = Qatlib.Concepts.BlockEncoding.LCU.select (fun b : Bool => if b then (1 : Matrix Bool Bool ℂ)⊗ₖU else 1) := rfl
  rw [hrf]
  rw [select_controlled]
  simp only [eq_self, ite_true]
  rw [kronecker_one_mulVec]
  exact hVf _ _ _

/-- If adjoint row access acts slice by slice through `W`, its controlled backward instruction
applies `W` to each fixed row and flag slice. -/
private theorem rowBackward_controlled {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset I) (U : Matrix (I × I) (I × I) ℂ) (W : Matrix I I ℂ)
    (hWb : ∀ (f : I × I → ℂ) (x y : I), (Uᴴ *ᵥ f) (x, y) = (W *ᵥ (fun e ↦ f (x, e))) y)
    (w : QState (DetectionSpace I)) :
    ∀ (c : Bool) (x y : I),
      (detectionInstruction U S .rowBackward *ᵥ w) (true, c, (x, y))
        = (W *ᵥ (fun e ↦ w (true, c, (x, e)))) y := by
  intro c x y
  have hrb : detectionInstruction U S .rowBackward
      = Qatlib.Concepts.BlockEncoding.LCU.select (fun b : Bool => if b then (1 : Matrix Bool Bool ℂ)⊗ₖUᴴ else 1) := rfl
  rw [hrb]
  rw [select_controlled]
  simp only [eq_self, ite_true]
  rw [kronecker_one_mulVec]
  exact hWb _ _ _

/-- The detection half walk matrix, formed from controlled swap, forward row access, marking,
and backward row access. -/
noncomputable def halfWalkOp {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix (I × I) (I × I) ℂ) (S : Finset I) :
    Matrix (DetectionSpace I) (DetectionSpace I) ℂ :=
  detectionControlledSwap * detectionInstruction U S .rowForward
    * detectionMarkGate S * detectionInstruction U S .rowBackward

/-- The evaluation matrix of the printed plus-I walk word is the square of `halfWalkOp`. -/
private theorem walkWord_eq_halfSquared {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix (I × I) (I × I) ℂ) (S : Finset I) (j : I) :
    detectionEvaluate U S (plusIWalkWord j) = halfWalkOp U S * halfWalkOp U S := by
  have hlist : plusIWalkWord j
      = .fixed detectionControlledSwap :: .rowForward :: .marker :: .rowBackward
        :: .fixed detectionControlledSwap :: .rowForward :: .marker :: .rowBackward
        :: [] := rfl
  rw [hlist]
  simp only [detectionEvaluate, detectionInstruction, halfWalkOp, Matrix.mul_assoc,
    Matrix.mul_one]

/-- For mutually cancelling row slice matrices, the controlled half walk swaps the vertex
registers and toggles the flag according to membership of the second vertex in `S`. -/
private theorem halfWalk_controlled {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset I) (U : Matrix (I × I) (I × I) ℂ) (V W : Matrix I I ℂ)
    (hVf : ∀ (f : I × I → ℂ) (x y : I), (U *ᵥ f) (x, y) = (V *ᵥ (fun e ↦ f (x, e))) y)
    (hWb : ∀ (f : I × I → ℂ) (x y : I), (Uᴴ *ᵥ f) (x, y) = (W *ᵥ (fun e ↦ f (x, e))) y)
    (hVW : V * W = 1)
    (w : QState (DetectionSpace I)) :
    ∀ (c : Bool) (x y : I),
      (halfWalkOp U S *ᵥ w) (true, c, (x, y))
        = w (true, c ^^ decide (y ∈ S), (y, x)) := by
  intro c x y
  have hnest : halfWalkOp U S *ᵥ w
      = detectionControlledSwap *ᵥ
        (detectionInstruction U S .rowForward *ᵥ
          (detectionMarkGate S *ᵥ
            (detectionInstruction U S .rowBackward *ᵥ w))) := by
    simp only [halfWalkOp]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hnest]
  have h1 : (detectionControlledSwap *ᵥ
        (detectionInstruction U S .rowForward *ᵥ
          (detectionMarkGate S *ᵥ
            (detectionInstruction U S .rowBackward *ᵥ w)))) (true, c, (x, y))
      = (detectionInstruction U S .rowForward *ᵥ
          (detectionMarkGate S *ᵥ
            (detectionInstruction U S .rowBackward *ᵥ w))) (true, c, (y, x)) :=
    cs_controlled _ c x y
  rw [h1]
  have h2 : (detectionInstruction U S .rowForward *ᵥ
        (detectionMarkGate S *ᵥ
          (detectionInstruction U S .rowBackward *ᵥ w))) (true, c, (y, x))
      = (V *ᵥ (fun e ↦ (detectionMarkGate S *ᵥ
          (detectionInstruction U S .rowBackward *ᵥ w)) (true, c, (y, e)))) x :=
    rowForward_controlled S U V hVf _ c y x
  rw [h2]
  have h3 : ∀ (e : I),
      (detectionMarkGate S *ᵥ (detectionInstruction U S .rowBackward *ᵥ w))
        (true, c, (y, e))
        = (detectionInstruction U S .rowBackward *ᵥ w) (true, c ^^ decide (y ∈ S), (y, e)) := by
    intro e
    rw [marker_apply S _ _]
    rfl
  simp only [h3]
  have h4 : ∀ (e : I),
      (detectionInstruction U S .rowBackward *ᵥ w) (true, c ^^ decide (y ∈ S), (y, e))
        = (W *ᵥ (fun e' ↦ w (true, c ^^ decide (y ∈ S), (y, e')))) e := by
    intro e
    exact rowBackward_controlled S U W hWb _ (c ^^ decide (y ∈ S)) y e
  simp only [h4]
  have heta : (fun e ↦ (W *ᵥ (fun e' ↦ w (true, c ^^ decide (y ∈ S), (y, e')))) e)
      = W *ᵥ (fun e' ↦ w (true, c ^^ decide (y ∈ S), (y, e'))) := by
    funext e
    rfl
  rw [heta]
  rw [rowAccess_roundtrip V W hVW (fun e' ↦ w (true, c ^^ decide (y ∈ S), (y, e'))) x]
set_option maxHeartbeats 800000 in

/-- Under `RowPreservingAccess`, the printed plus-I walk acts on the true control branch by
precomposition with `printedFlagShear`. -/
theorem plusIWalkWord_flagShear {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset I) (U : Matrix (I × I) (I × I) ℂ) (j : I)
    (hU : RowPreservingAccess U) (v : QState (DetectionSpace I)) :
    ∀ (c : Bool) (xy : I × I),
      (detectionEvaluate U S (plusIWalkWord j) *ᵥ v) (true, c, xy)
        = v (printedFlagShear S (true, c, xy)) := by
  obtain ⟨V, W, hVf, hWb, hVW⟩ := hU
  intro c xy
  obtain ⟨x, y⟩ := xy
  rw [walkWord_eq_halfSquared U S j]
  rw [← Matrix.mulVec_mulVec]
  rw [halfWalk_controlled S U V W hVf hWb hVW]
  rw [halfWalk_controlled S U V W hVf hWb hVW]
  have h3 : v (printedFlagShear S (true, c, (x, y)))
      = v (true, (c ^^ decide (y ∈ S)) ^^ decide (x ∈ S), (x, y)) := by
    congr 1
    cases hx : decide (x ∈ S) <;> cases hy : decide (y ∈ S) <;>
      simp [printedFlagShear, hx, hy]
  rw [h3]
open Matrix
open Qatlib
open scoped Kronecker
set_option maxHeartbeats 800000 in

/-- The printed flag shear preserves the outer control label. -/
private theorem printedFlagShear_preserves_label {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset I) (p : DetectionSpace I) : (printedFlagShear S p).1 = p.1 := by
  by_cases h : p.1 = false
  · simp [printedFlagShear, h]
  · by_cases h2 : decide (p.2.2.1 ∈ S) != decide (p.2.2.2 ∈ S)
    · simp [printedFlagShear, h, h2]
    · simp [printedFlagShear, h, h2]

/-- Under row preserving access, the printed plus-I walk fixes the false control branch and
applies the printed flag shear to the true branch. -/
private theorem plusIWalkWord_operator {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset I) (U : Matrix (I × I) (I × I) ℂ) (j : I)
    (hU : RowPreservingAccess U) :
    ∀ (z : QState (DetectionSpace I)),
      (detectionEvaluate U S (plusIWalkWord j) *ᵥ z) = fun p =>
        if p.1 = false then z p else z (printedFlagShear S p) := by
  intro z
  funext p
  rcases p with ⟨b, c, xy⟩
  cases b with
  | false =>
      simp only [ite_eq_left]
      exact plusIWalkWord_uncontrolled_identity S U j z c xy
  | true =>
      simp only [ite_eq_right (by simp : (true : Bool) ≠ false)]
      exact plusIWalkWord_flagShear S U j hU z c xy

/-- Under row preserving access, applying the printed plus-I walk twice returns the original
state. -/
theorem plusIWalkWord_involutive {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset I) (U : Matrix (I × I) (I × I) ℂ) (j : I)
    (hU : RowPreservingAccess U) :
    ∀ (y : QState (DetectionSpace I)),
      (detectionEvaluate U S (plusIWalkWord j) *ᵥ
          (detectionEvaluate U S (plusIWalkWord j) *ᵥ y)) = y := by
  intro y
  funext p
  have hop := plusIWalkWord_operator S U j hU
  rw [hop (detectionEvaluate U S (plusIWalkWord j) *ᵥ y)]
  by_cases hb : p.1 = false
  · simp only [ite_eq_left hb]
    rw [hop y]
    simp only [ite_eq_left hb]
  · simp only [ite_eq_right hb]
    rw [hop y]
    have hsb : (printedFlagShear S p).1 = p.1 := printedFlagShear_preserves_label S p
    have hnb : (printedFlagShear S p).1 ≠ false := by
      intro hc
      rw [hsb] at hc
      exact hb hc
    simp only [ite_eq_right hnb]
    congr 1
    exact printedFlagShear_involutive S p
set_option maxHeartbeats 400000 in

/-- Under row preserving access, a block of `K` printed plus-I walk words is the identity for
even `K` and one walk word for odd `K`. -/
theorem printedWalkBlock_period_two {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset I) (U : Matrix (I × I) (I × I) ℂ) (j : I)
    (hU : RowPreservingAccess U) :
    ∀ (K : ℕ) (v : QState (DetectionSpace I)),
      (detectionEvaluate U S (List.replicate K (plusIWalkWord j)).flatten *ᵥ v)
        = if K % 2 = 0 then v
          else (detectionEvaluate U S (plusIWalkWord j) *ᵥ v) := by

  have hcons : ∀ (xs : List (List (DetectionStep I))) (z : QState (DetectionSpace I)),
      (detectionEvaluate U S (plusIWalkWord j :: xs).flatten *ᵥ z)
        = (detectionEvaluate U S (plusIWalkWord j) *ᵥ
            (detectionEvaluate U S xs.flatten *ᵥ z)) := by
    intro xs z
    have hfl : (plusIWalkWord j :: xs).flatten = plusIWalkWord j ++ xs.flatten := rfl
    rw [hfl, evaluate_append, ← Matrix.mulVec_mulVec]

  have hgen : ∀ (K : ℕ) (z : QState (DetectionSpace I)),
      (detectionEvaluate U S (List.replicate K (plusIWalkWord j)).flatten *ᵥ z)
        = if K % 2 = 0 then z
          else (detectionEvaluate U S (plusIWalkWord j) *ᵥ z) := by
    intro K z
    induction K generalizing z with
    | zero =>
        have h0 : (0 : ℕ) % 2 = 0 := by omega
        rw [ite_eq_left h0]
        simp [detectionEvaluate, Matrix.one_mulVec]
    | succ K ih =>
        have hrep : List.replicate (K + 1) (plusIWalkWord j)
            = plusIWalkWord j :: List.replicate K (plusIWalkWord j) := by
          simp [List.replicate_succ]
        rw [hrep, hcons]
        rw [ih z]
        by_cases hK : K % 2 = 0
        · rw [ite_eq_left hK]
          have h1 : (K + 1) % 2 ≠ 0 := by omega
          rw [ite_eq_right h1]
        · rw [ite_eq_right hK]
          have h1 : (K + 1) % 2 = 0 := by omega
          rw [ite_eq_left h1]
          exact plusIWalkWord_involutive S U j hU z
  intro K v
  exact hgen K v
end Qatlib.Concepts.WalkSearch.FrameSpectral
