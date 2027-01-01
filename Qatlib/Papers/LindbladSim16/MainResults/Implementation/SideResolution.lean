/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SideScale
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SideEqual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A fixed-coefficient decomposition from local sparse answers for every positive mesh

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder Classical
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
open Qatlib.Papers.LindbladSim16.MainResults.LocalSlots
open Qatlib.Papers.LindbladSim16.MainResults.Native (sign)
open Padding
variable {D n d b l m : ℕ} {A : Operator D} {γ : ℝ}
open Qatlib.Papers.LindbladSim16.MainResults.Relative (Device Call Moves Compiled)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Signals bits cellPrice)
open Qatlib.Papers.LindbladSim16.MainResults.QueryLogic
open Qatlib.Papers.LindbladSim16.MainResults.SlotLogic (Access Test positions)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Has Constants available)
open Qatlib.Papers.LindbladSim16.MainResults.Native (pair)
variable {Ω I J : Type} {Q : Device Ω} {v : Fin D ≃ Reg n}
  {U : Ω → Ports D} {P : Ω → Plane D} {x : Ω × I → Fin (2*D)}
  {S B : Signals (Ω × I)} {g k a : ℕ}
open Qatlib.Papers.LindbladSim16.MainResults.SlotDevice (Format Input device plane)
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
variable {d₀ : I ↪ Reg b} {ctrl : I → Bool}
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Papers.LindbladSim16.MainResults.DyadicValue (weight axis axis_norm)
open Qatlib.Papers.LindbladSim16.MainResults.QuerySelector (Conditioned)
variable (v : Fin D ≃ Reg n) (M : J → ℝ) (l : ℕ) (T : Ω → J → Input D d) (j : J)


namespace TwoSides

/-- The compiler for a fixed summand can be used under any control test.
The list size and all numerical coefficients are independent of the unknown instance. -/
def LocalRow (γ B : ℝ) (q : ℕ) (L : Ω → Terms (2*D) q) : Prop :=
  (q:ℝ) * γ ≤ 8*d^2*B ∧
  (∀ ω, ‖(L ω).op - sector 0 (T ω j).matrix‖ ≤ 4*d*γ) ∧
  (∀ ω i, (L ω).coeff i = γ ∧ Sparse 1 ((L ω).gate i)) ∧
  ∀ {I : Type} [Fintype I] [DecidableEq I] {b a : ℕ} {e : I ↪ Reg b} {p : I → Bool},
    Test Ω e (wires v) p a → ∀ i,
      Conditioned (oracle v M l T) (wires v) e p a (fun ω => (L ω).gate i)
        (allowance n l b a)

/-- A small operator can be dropped when its entire entry bound lies below γ. -/
def empty (D : ℕ) : Terms D 0 := ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i⟩

theorem small {B : ℝ} (hb : 0 ≤ B) (h : B ≤ γ)
    (hx : ∀ ω r c, ‖(T ω j).matrix r c‖ ≤ B) :
    LocalRow v M l T j γ B 0 (fun _ => empty (2*D)) := by
  refine ⟨by simp; positivity,?_,fun _ i => Fin.elim0 i,?_⟩
  · intro ω
    have he : (empty (2*D)).op = 0 := by simp [empty,Terms.op]
    rw [he,zero_sub,norm_neg,sector_norm]
    refine (schur (from_slots (T ω j).slots) hb (hx ω)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) d),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hb]
  · intro I _ _ b a e p ht i
    exact Fin.elim0 i

/-- The active regime uses genuine one-sparse query words. -/
theorem active {B : ℝ} (hg : 0 < γ) (hb : γ ≤ B)
    (hm : B ≤ M j) (hu : M j ≤ 2*B) (he : unit (M j) l = γ)
    (hx : ∀ ω r c, ‖(T ω j).matrix r c‖ ≤ B) :
    LocalRow v M l T j γ B (length d l) (expanded v M l T j) := by
  refine ⟨(le_div_iff₀ hg).mp (count_bound d l hg he hu),?_,?_,?_⟩
  · intro ω
    rw [←he]
    exact equal_error v M l T j ω (hg.trans_le (hb.trans hm))
      (fun r c => (hx ω r c).trans hm)
  · intro ω i
    exact ⟨congrArg Complex.ofReal he,rotated_sparse v M l T j ω _⟩
  · intro I _ _ b a e p ht
    exact equal_load v M l T j ht

/-- Arbitrary positive γ. The precision is determined by public B and γ, and one
choice of the list format works for all allowed unknown sparse inputs. -/
theorem resolution {B : ℝ} (hg : 0 < γ) (hb : 0 ≤ B)
    (hx : ∀ ω r c, ‖(T ω j).matrix r c‖ ≤ B) :
    ∃ l q : ℕ, (2:ℝ)^l ≤ max 1 (B/γ) ∧ ∃ L : Ω → Terms (2*D) q,
      LocalRow v (fun _ => 2*γ*2^l) l T j γ B q L := by
  by_cases h : γ ≤ B
  · obtain ⟨l,M,hm,hu,he,hl⟩ := adjust hg h
    have hM : M = 2*γ*2^l := by
      rw [←he,unit,DyadicValue.step]
      field_simp
    subst M
    exact ⟨l,length d l,le_max_of_le_right hl,_,active v _ l T j hg h hm hu he hx⟩
  · exact ⟨0,0,by simp,_,small v _ 0 T j hb (le_of_not_ge h) hx⟩

end TwoSides

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
