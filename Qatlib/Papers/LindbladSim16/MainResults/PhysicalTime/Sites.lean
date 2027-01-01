/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SpinPauli.Terms
public import Qatlib.Papers.LindbladSim16.MainResults.ShortScale.Threshold

@[expose] public section

/-!
# The normalized short-time family uses exactly the prescribed Pauli inputs
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Papers.LindbladSim16.MainResults.LocalBound (site)
open Qatlib.Papers.LindbladSim16.MainResults.SignLogic (data)
open Qatlib.Papers.LindbladSim16.MainResults.SpinPauli (Printed)

variable {n d m : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- Every diagonal sign string in the small-time example is an actual
Pauli product in the fixed basis, with phase zero. -/
theorem diagonal (s : SignCube W) :
    ∃ p, GateBound.string s = Native.phased (data W) 0 p := by
  let v : W → Fin 4 := fun i => if s i then 0 else 3
  have he : GateBound.string s = SpinPauli.word v := by
    ext i j
    obtain ⟨x,rfl⟩ := (basis W).surjective i
    obtain ⟨y,rfl⟩ := (basis W).surjective j
    rw [string_entries,SpinPauli.entry]
    exact Finset.prod_congr rfl fun w _ => by
      cases h : s w <;> simp [h,v,SpinPauli.identity_letter,SpinPauli.sign_letter]
  exact ⟨SpinPauli.code v,by simp [he,SpinPauli.word,Native.phased]⟩

theorem admissible (s : Fin m → SignCube W) :
    Printed (input s).energy (data W) ∧
      ∀ i, Printed ((input s).jumps i) (data W) := by
  constructor
  · intro _
    refine ⟨0,0,le_rfl,⟨le_rfl,by positivity⟩,fun _ => 0,by simp [input],?_⟩
    simp [input,Native.phased,SpinPauli.identity_letter,Native.string_one]
  · intro i _
    obtain ⟨p,hp⟩ := diagonal (s i)
    exact ⟨_,0,factor_nonneg _,⟨le_rfl,by positivity⟩,p,rfl,hp⟩

/-- Coefficient size is exactly one in Eq. (7). There is one
Pauli per jump row and each weight is at most one. -/
theorem sites (hn : 0 < n) :
    let L := input (site (n:=n))
    L.scale = 1 ∧ Printed L.energy (data (Fin n)) ∧
    (∀ i, Printed (L.jumps i) (data (Fin n))) ∧
    (∀ j, ‖L.energy.coeff j‖ ≤ 1) ∧ ∀ i j, ‖(L.jumps i).coeff j‖ ≤ 1 := by
  intro L
  obtain ⟨hh,hj⟩ := admissible (site (n:=n))
  refine ⟨input_scale _ hn,hh,hj,fun j => by simp [L,input],fun i j => ?_⟩
  change ‖(GateBound.factor n:ℂ)‖ ≤ 1
  rw [Complex.norm_of_nonneg (factor_nonneg _),GateBound.factor]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hn))

end Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime
