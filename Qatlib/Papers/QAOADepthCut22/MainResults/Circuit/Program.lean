/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.GateList
public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Layer

@[expose] public section

/-!
# Exact X and ZZ programs for the graph circuit

Use one exponential gate per unordered edge and one per active
vertex. All gates are unitary on at most two sites. Within a
commuting block any enumeration works, by `block_spec`.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Definitions Message
open Matrix

variable {V : Type} [DecidableEq V] [Fintype V] {u v : V}
    {S T' : Finset V} {A B : Matrix (V → Bool) (V → Bool) ℂ}
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath (ApplyGate)

variable {E : Finset (Sym2 V)} {p : ℕ}

/-- The one-site rotations of one mixer layer. -/
def mixerWord (t : ℝ) (S : Finset V) := blockWord bitX t S.toList

/-- One two-site cost gate per edge. Its angle includes the scale
in `interaction`. -/
def edgeWord (D : ℕ) (t : ℝ) (E : Finset (Sym2 V)) :=
  blockWord (fun e => driver (interaction D e)) t E.toList

theorem mixerWord_spec (t : ℝ) (S : Finset V) :
    Implements S (mixerWord t S) (mixAt t S) S.card := by
  have hs (x) (hx : x ∈ S.toList) : ∃ s ⊆ S, s.card ≤ 2 ∧ ActsOn s (bitX x) :=
    ⟨{x},Finset.singleton_subset_iff.mpr (Finset.mem_toList.mp hx), by simp,
      ActsOn.on_x (Finset.mem_singleton_self x)⟩
  simpa only [Finset.toList_toFinset,Finset.length_toList,mixAt,mixerWord] using!
    block_spec bitX t S.toList S.nodup_toList bitX_hermitian bitX_comm hs

theorem edgeWord_spec (D : ℕ) (t : ℝ) (h : ∀ x y, s(x,y) ∈ E → x ∈ S ∧ y ∈ S) :
    Implements S (edgeWord D t E) (driveAt t D E) E.card := by
  let F := fun e : Sym2 V => driver (interaction D e)
  have hs (e : Sym2 V) : e ∈ E.toList → ∃ s ⊆ S, s.card ≤ 2 ∧ ActsOn s (F e) := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      obtain ⟨hx,hy⟩ := h x y (Finset.mem_toList.mp he)
      refine ⟨{x,y},Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩,
        ?_,pair_support (by simp) (by simp) _⟩
      exact (Finset.card_insert_le _ _).trans (by simp)
  have ht := block_spec F t E.toList E.nodup_toList (fun _ => driver_hermitian _)
    (fun _ _ => diagonal_comm _ _) hs
  rw [driveAt,scaled_driver]
  simpa only [Finset.toList_toFinset,Finset.length_toList] using! ht

/-- Execute all `p` layers. The initial state is supplied to `Run`. -/
def fullWord (D : ℕ) (E : Finset (Sym2 V)) :
    (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → List (Step (V → Bool))
  | 0, _, _ => []
  | k+1, β, γ =>
    (edgeWord D (γ 0) E ++ mixerWord (β 0) Finset.univ) ++
      fullWord D E k (fun r => β r.succ) (fun r => γ r.succ)

/-- Exact implementation of the full alternating circuit on the
original register, counting all gates even at zero angle. -/
theorem fullWord_spec (D : ℕ) (E : Finset (Sym2 V)) (β γ : Fin p → ℝ) :
    Implements Finset.univ (fullWord D E p β γ) (circuit p β γ (scaledCost D E))
      (p * (E.card + Fintype.card V)) := by
  induction p with
  | zero => simpa [fullWord,circuit] using! Implements.empty (Finset.univ : Finset V)
  | succ k ih =>
    have hd := edgeWord_spec D (γ 0) (E := E) (S := Finset.univ) (fun _ _ _ => by simp)
    have hm := mixerWord_spec (β 0) (Finset.univ : Finset V)
    rw [fullWord,circuit,step,Nat.succ_mul,Nat.add_comm (k*_)]
    rw [Finset.card_univ] at hm
    exact (hd.append hm).append (ih _ _)

/-- Gate-level Eq. (2.1) from the uniform initial state. -/
theorem run_full (D : ℕ) (E : Finset (Sym2 V)) (β γ : Fin p → ℝ) :
    Run 1 (fullWord D E p β γ) (plus V) = state β γ (scaledCost D E) :=
  (fullWord_spec D E β γ).run _

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
