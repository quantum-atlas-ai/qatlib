/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Refinement.Dyadic
public import Qatlib.Papers.LindbladSim16.MainResults.Mass.Result

@[expose] public section

/-!
# An ordinary implementation from finitely many independent sample registers
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Refinement

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {D n b g m q : ℕ}

variable {N : ℕ} {I J K : Type}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Concepts.BlockEncoding.EncodingCore

open Qatlib.Concepts.Execution.WorkspaceCP

open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.BlockEncoding.Encoding

variable {r : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Addressed
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles pair Realized)

variable {A : Type} {u v : ℕ}


open Qatlib.Papers.LindbladSim16.MainResults.Completion

variable {H : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]

variable {G : J × A → Operator D} {B : J → Matrix A A ℂ} {P : Matrix J J ℂ}
variable {j₀ : J} {z : A}
variable {U : I × H → Operator D} {C : I → Matrix H H ℂ} {Q : Matrix I I ℂ}
variable {i₀ : I} {w : H}

variable {e : J × A ↪ Reg b} {t ε : ℝ} {h : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Truncation
  (allowance vacant bypass compressed compressed_pos compressed_le identity_branch)

set_option synthInstance.maxSize 4096

/-- The two distributions for a segment are on the original low-weight
alphabets. The physical gates can use different alphabets with padding. -/
def Target (G : J × A → Operator D) (B : J → Matrix A A ℂ) (P : Matrix J J ℂ)
    (j₀ : J) (z : A) (L : Lists D m q) (t : ℝ) (r h : ℕ) :=
  let u := bypass m q
  Models G B P j₀ z (compressed (L.rows t) u r h) (vacant u.1 r h) (vacant u r h)

variable (L : Lists D m q) (d : Fin D ≃ Reg n)

omit [DecidableEq J] [DecidableEq A] in
theorem target_iff (ht : 0 ≤ t) :
    Target G B P j₀ z L t r h ↔
      let u := bypass m q
      ∃ (f : J → Truncation.Small u.1 r h) (g : J → A → Truncation.Small u r h),
        Groups (prob P j₀) (fun j =>
          Mass.activeMass L t j ^ 2 / Mass.normalization (Mass.background L t) (t*L.v) r h) f ∧
        ∀ j, prob P j₀ j ≠ 0 →
          Groups (prob (B j) z) (fun a => Mass.indicator L t (f j) (f j,a)) (g j) ∧
          ∀ a, prob (B j) z a ≠ 0 →
            G (j,a) = table (compressed (L.rows t) u r h) (f j,g j a) := by
  have hm : (compressed (L.rows t) (bypass m q) r h).mass =
      fun i => Mass.activeMass L t i := funext (Mass.active_mass L ht)
  simp only [Target,models_iff,hm,Mass.row_weight L ht,Mass.indicator_eq L ht]
  rfl

/-- Same error guarantee on the finer grid, using actual gate lists for
the two proposals and their joint controlled operation. -/
theorem ordinary (ht : 0 ≤ t) (he : 0 < ε)
    (hG : ∀ x, G x ∈ Matrix.unitaryGroup _ ℂ)
    (hB : ∀ j, B j ∈ Matrix.unitaryGroup _ ℂ) (hP : P ∈ Matrix.unitaryGroup _ ℂ)
    (hc : Tagged e j₀ z) (hb : Compiles e (select B) u)
    (hq : Compiles e (P ⊗ₖ (1 : Matrix A A ℂ)) v)
    (hg : Compiles (pair e d.toEmbedding) (select G) g)
    (hm : let k := segments L.scale t
          let a := allowance k ε
          Target G B P j₀ z L (interval t k (grid a)) (grid a) (Truncation.slots a)) :
    let k := segments L.scale t
    let W := k*(b+1)
    ∃ gs : List (ReflectionGate (W+n)), reflectionLegal gs ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) ≤ W+k*Native.fullCost (2*u+v+g) 1 ∧
      Circuit.discard (Native.output d W gs) = (dyadic L ht ε).map ∧
      finiteDiamondNorm (Circuit.discard (Native.output d W gs) - L.spec.flow t ht) ≤
        ENNReal.ofReal ε := by
  intro k W
  let a := allowance k ε
  have hs := short_interval t L.scale (segments_pos _ _) (grid_pos a) (segments_le _ _)
  have hw := L.short_weight (interval_nonneg ht k (grid a)) (grid a) hs
  have hi := identity_branch L (interval t k (grid a))
  have hr : Realized d W (dyadic L ht ε).map (W+k*Native.fullCost (2*u+v+g) 1) := by
    rw [dyadic,run_replicate]
    exact Models.power hm hG hB hP d hc hb hq hg
      (compressed_pos _ _ hi _ _) (compressed_le _ _ _ hw) k
  obtain ⟨gs,hl,hx,hy,hz⟩ := hr
  exact ⟨gs,hl,hx,hy,hz,by rw [hz]; exact dyadic_bound L ht he⟩

end Qatlib.Papers.LindbladSim16.MainResults.Refinement
