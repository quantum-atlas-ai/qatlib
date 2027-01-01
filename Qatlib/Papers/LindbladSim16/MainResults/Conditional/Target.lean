/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Conditional.Quarter
public import Qatlib.Papers.LindbladSim16.MainResults.Refinement.Result

@[expose] public section

/-!
# Sampling contracts sufficient for the physical channel
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Conditional

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small vacant support support_card count_support)

variable {X Y : Type} {k r h m q D : ℕ}
variable [DecidableEq X] {z : X} {p : Fin k → Fin r × X}

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (Groups)
open Qatlib.Papers.LindbladSim16.MainResults.Mass
  (freeMass normalization activeMass jump background)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation
  (compressed compressed_pos identity_branch bypass)
open scoped Classical

variable (L : Lists D m q) {t : ℝ}

set_option synthInstance.maxSize 4096

open Qatlib.Papers.LindbladSim16.MainResults.Draw
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (labels)
open Qatlib.Concepts.BlockEncoding.EncodingCore

open Qatlib.Papers.LindbladSim16.MainResults.Truncation (address)
open Qatlib.Papers.LindbladSim16.MainResults.Mass (jointMass indicator)

variable {s : Sample (Option (Fin m)) r h}

open Matrix
open Qatlib.Foundations.PureStateMath (Operator)
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (prob Target)
open Qatlib.Papers.LindbladSim16.MainResults.Completion (table)

/-- The physical jump proposal and its acceptance bit. -/
abbrev Jump (m r h : ℕ) := Trial (Option (Fin m)) r h

/-- The conditional draw, with drift slots and jump marks. -/
abbrev Marked (m q r h : ℕ) := Input (Label m q) r h

/-- Physical records before selection. -/
abbrev Record (m q r h : ℕ) := Jump m r h × Marked m q r h

/-- The compressed purifier of a physical record. -/
def purifier (p : Jump m r h) := output none p.2

/-- The joint chronological word of a physical record. -/
def path (x : Record m q r h) : Small (bypass m q) r h :=
  joint none (zeroLabel m q) x.1.2 x.2

/-- The operations need only agree with the canonical table for
distinct, mutually disjoint live positions of positive total weight. -/
def Selects (t : ℝ) (G : Record m q r h → Operator D) :=
  let C := compressed (L.rows t) (bypass m q) r h
  ∀ p x, pass none p → good (purifier p) (zeroLabel m q) x →
    0 < C.mass (purifier p) → C.coeff (purifier p) (path (p,x)) ≠ 0 →
    G (p,x) = table C (purifier p,path (p,x))

variable {G : Record m q r h → Operator D}
  {B : Jump m r h → Matrix (Marked m q r h) (Marked m q r h) ℂ}
  {P : Matrix (Jump m r h) (Jump m r h) ℂ}
  {p₀ : Jump m r h} {a₀ : Marked m q r h}

theorem target (ht : 0 ≤ t) (hr : 0 < r) (hl : r*(t*L.scale) ≤ Real.log 2)
    (hp : prob P p₀ = accepted (jumpTrial L t r h) (pass none))
    (hb : ∀ p, keep none p.2 → 0 < activeMass L t (purifier p) →
      prob (B p) a₀ = accepted (proposal L t p.2) (good (purifier p) (zeroLabel m q)))
    (hg : Selects L t G) : Target G B P p₀ a₀ L t r h := by
  apply (Refinement.target_iff L ht).mpr
  refine ⟨purifier,fun p x => path (p,x),?_,?_⟩
  · rw [hp]
    exact jump_groups L ht hr hl h
  intro p h₁
  have hv : pass none p := by
    by_contra hc
    exact h₁ (by rw [hp,accepted,ite_eq_right hc])
  have hh := reachable L ht hr hl (fun x => sq_nonneg _) hp h₁
  have he := hb p hh.1 hh.2
  have hu := groups L ht hr hl hh.1 hh.2
  erw [←he] at hu
  refine ⟨hu,?_⟩
  intro x h₂
  have hx : good (purifier p) (zeroLabel m q) x := by
    by_contra hc
    exact h₂ (by rw [he,accepted,ite_eq_right hc])
  have hm := (Mass.active_mass L ht (purifier p)).symm ▸
    (show 0 < activeMass L t (purifier p) from hh.2)
  apply hg p x hv hx hm
  have hi := positive_label hu (fun _ => sq_nonneg _) x h₂
  change 0 < indicator L t (purifier p) (purifier p,path (p,x)) at hi
  erw [←Mass.indicator_eq L ht (purifier p) (purifier p,path (p,x)),
    Completion.indicatorProb,ite_eq_left rfl,ite_eq_left hm] at hi
  intro hzero
  rw [hzero,norm_zero,zero_div] at hi
  exact lt_irrefl _ hi

end Qatlib.Papers.LindbladSim16.MainResults.Conditional
