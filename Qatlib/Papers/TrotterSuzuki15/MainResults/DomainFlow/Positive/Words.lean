/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Positive.Dynamics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All active bracket words and an attaining family
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge.Positive
open UniformSpace (Completion)
open scoped ContDiff

/-- Every single outer bracket on a multiplication field advances
the derivative index with a coefficient of modulus one. -/
theorem one_letter (g : Flow Packet) (hg : g ∈ terms) (n : ℕ) :
    ∃ c : ℝ, |c| = 1 ∧ ad g.gen (waves n).gen = c • (waves (n+1)).gen := by
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl
  · exact ⟨1,by norm_num,by rw [one_smul,advance]⟩
  exact ⟨-1,by norm_num,by rw [neg_one_smul,retreat]⟩

/-- Further outer letters leave the magnitude of the initial
coefficient unchanged. -/
theorem continuation (w : List (Flow Packet)) (hw : ∀ f ∈ w, f ∈ terms)
    (m : ℕ) (a : ℝ) :
    ∃ b : ℝ, |b| = |a| ∧ nested (a • (waves m).gen) w =
      b • (waves (m+w.length)).gen := by
  induction w generalizing m a with
  | nil => exact ⟨a,rfl,rfl⟩
  | cons g w ih =>
    obtain ⟨c,hc,he⟩ := one_letter g (hw g List.mem_cons_self) m
    obtain ⟨b,hb,hi⟩ := ih (fun f hf => hw f (List.mem_cons_of_mem _ hf)) (m+1) (a*c)
    refine ⟨b,by rw [hb,abs_mul,hc,mul_one],?_⟩
    change nested (ad g.gen (a • (waves m).gen)) w = _
    rw [map_smul,he,← mul_smul,hi, List.length_cons,show m+1+w.length = m+(w.length+1) by omega]

/-- The first two active letters either cancel or give the first
field with one of the two signs. -/
theorem first_letters (g f : Flow Packet) (hg : g ∈ terms) (hf : f ∈ terms) :
    ∃ c : ℝ, |c| ≤ 1 ∧ ad g.gen f.gen = c • (waves 1).gen := by
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hg hf
  rcases hg with rfl|rfl <;> rcases hf with rfl|rfl
  · exact ⟨0,by norm_num,by rw [zero_smul,ad_self]⟩
  · exact ⟨1,by norm_num,by rw [one_smul,cross]⟩
  · exact ⟨-1,by norm_num,by rw [neg_one_smul,skew_ad,cross]⟩
  exact ⟨0,by norm_num,by rw [zero_smul,ad_self]⟩

/-- The same derivative order governs every possible active word
at positive bracket count. -/
theorem arbitrary_word (g : Flow Packet) (hg : g ∈ terms)
    (w : List (Flow Packet)) (hw : ∀ f ∈ w, f ∈ terms) (hn : 0 < w.length) :
    ∃ a : ℝ, |a| ≤ 1 ∧ nested g.gen w = a • (waves w.length).gen := by
  cases w with
  | nil => simp at hn
  | cons f w =>
    obtain ⟨a,ha,he⟩ := first_letters f g (hw f List.mem_cons_self) hg
    obtain ⟨b,hb,hi⟩ := continuation w (fun f hf => hw f (List.mem_cons_of_mem _ hf)) 1 a
    refine ⟨b,hb.trans_le ha,?_⟩
    change nested (ad f.gen g.gen) w = _
    rw [he,hi,List.length_cons,Nat.add_comm 1]

/-- A fixed repeated translation letter realizes each field
coefficient exactly. -/
theorem drift_word (j : ℕ) :
    nested reversePulse.gen (List.replicate (j+1) drift) = (waves (j+1)).gen := by
  induction j with
  | zero => exact cross
  | succ j ih =>
    rw [List.replicate_succ',nested,List.foldl_append]
    change ad drift.gen (nested reversePulse.gen (List.replicate (j+1) drift)) = _
    rw [ih,advance]

end Gauge.Positive

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
