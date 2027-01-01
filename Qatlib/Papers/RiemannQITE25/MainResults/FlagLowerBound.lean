/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.FlagLimit
public import Qatlib.Papers.RiemannQITE25.MainResults.FlagFeedback
public import Qatlib.Papers.RiemannQITE25.MainResults.TreeCost

@[expose] public section

/-!
# Lower bound for separately implemented AND flags

Each join uses only its two inputs and one fresh target. Compute
by two-qubit layers, apply the single variable phase at the root,
and erase in reverse order by Hadamard measurement and immediate
correction of that pair. The join may use its own phase convention.
For this protocol the lower bound is attained by the explicit words of
`TreePhase`. It does not cover operations spanning different joins,
additional work bits within a join, or nonlocal collective feedback.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.FlagLowerBound

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.RiemannQITE25.MainResults.FlagObstruction
open Qatlib.Papers.RiemannQITE25.MainResults.FlagLayers
open Qatlib.Papers.RiemannQITE25.MainResults.FlagLimit
open Qatlib.Papers.RiemannQITE25.MainResults.FlagFeedback
open Qatlib.Papers.RiemannQITE25.MainResults.BinaryReduction

/-- Two-wire interactions in chronological order on the three-wire block. -/
def compute : List Layer → Operator
  | [] => 1
  | l :: ls => compute ls * layer l

/-- Identity layers permit zero or one interaction to be tested by the
same obstruction as two interactions. -/
theorem detection_cost (ls : List Layer) (h : Detects (slices (compute ls))) : 3 ≤ ls.length := by
  let id : Layer := .both 1 1
  have hid : layer id = 1 := tensorGate_one
  rcases ls with _ | ⟨l, _ | ⟨k, _ | ⟨j, js⟩⟩⟩
  · exact False.elim (cannot_detect id id (by rw [hid, Matrix.one_mul]; exact h))
  · rw [compute, compute, Matrix.one_mul] at h
    exact False.elim (cannot_detect l id (by rw [hid, Matrix.one_mul]; exact h))
  · rw [compute, compute, compute, Matrix.one_mul] at h
    exact False.elim (cannot_detect l k h)
  · simp

/-- A clean target recording the AND in full also costs at least three. -/
theorem three_le (ls : List Layer) (h : Writes (slices (compute ls))) : 3 ≤ ls.length :=
  detection_cost ls (detects_of_writes h)

/-- A feedback word may use arbitrary separate linear maps at zero
two-wire cost, and arbitrary joint linear maps at unit cost. -/
inductive Action where
  | localPair (A B : Matrix Bool Bool ℂ)
  | joint (M : Matrix Pair Pair ℂ)

/-- Action of a feedback word in execution order. -/
def correction : List Action → Matrix Pair Pair ℂ
  | [] => 1
  | .localPair A B :: gs => correction gs * TensorGate A B
  | .joint M :: gs => correction gs * M

/-- Count actual joint operations in the feedback word. -/
def count : List Action → ℕ
  | [] => 0
  | .localPair _ _ :: gs => count gs
  | .joint _ :: gs => count gs + 1

/-- A word with no joint operations factors into two one-wire maps. -/
theorem separate_of_free (gs : List Action) (h : count gs = 0) :
    Separate (correction gs) := by
  induction gs with
  | nil => exact ⟨1,1,tensorGate_one.symm⟩
  | cons g gs ih =>
    cases g with
    | joint M => simp [count] at h
    | localPair A B =>
      obtain ⟨C,D,he⟩ := ih h
      rw [correction, he, tensorGate_mul]
      exact ⟨_,_,rfl⟩

/-- One separately reversible join. The phase passed to the correction
is exactly the one produced by this forward computation. -/
structure Block where
  /-- Chronological forward layers. -/
  gates : List Layer
  /-- Extra phase on each input address. -/
  phase : Pair → ℂ
  /-- Corrections selected by the measurement bit. -/
  fixes : Bool → List Action
  /-- The computed column is unchanged in norm. -/
  unit : ∀ x, ‖phase x‖ = 1
  /-- Only the AND output can have nonzero amplitude. -/
  forward : ∀ x y t, slices (compute gates) t y x =
    if y = x ∧ t = (x.1 && x.2) then phase x else 0
  /-- Each possible measurement erases its address-dependent phase exactly. -/
  inverse : ∀ b, Restores b phase (correction (fixes b))

/-- Mean number of two-wire interactions. Each coefficient is the Born
probability of that outcome even on entangled input, as shown below. -/
def cost (p : Block) : ℝ :=
  p.gates.length + ∑ b, (1 / 2 : ℝ) * count (p.fixes b)

/-- Compute the same cost from the actual pre-correction branch norms. -/
theorem born_cost {ι : Type} [Fintype ι] (p : Block)
    {ψ : QState (Pair × ι)} (hψ : Normalized ψ) :
    p.gates.length + (∑ b, (∑ x : Pair × ι, ‖factor b p.phase x.1 * ψ x‖ ^ 2) *
      count (p.fixes b)) = cost p := by
  simp only [cost, half _ p.unit hψ]

/-- The isolated block requires at least three forward interactions and
a further half interaction in expectation, regardless of its phases. -/
theorem minimum (p : Block) : 7 / 2 ≤ cost p := by
  have hd (x) : p.phase x ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [p.unit]; exact one_ne_zero)
  have hf := three_le p.gates (fun x => ⟨_,hd x,p.forward x⟩)
  have hg := joint_required (M := fun b => correction (p.fixes b)) hd p.inverse
  have hc : 1 ≤ count (p.fixes false) + count (p.fixes true) := by
    by_contra h
    exact hg ⟨separate_of_free _ (by omega), separate_of_free _ (by omega)⟩
  have ha : (3 : ℝ) ≤ p.gates.length := by exact_mod_cast hf
  have hb : (1 : ℝ) ≤ (count (p.fixes false) : ℝ) + count (p.fixes true) := by
    exact_mod_cast hc
  rw [cost, Fintype.sum_bool]
  linarith

/-- The whole schedule is charged once per emitted join. -/
def total {n : ℕ} (s : Schedule n) (p : Merge (n + (n-1)) → Block) : ℝ :=
  (s.ops.map (fun j => cost (p j))).sum

/-- The measured construction meets the lower bound for every pairing.
The printed number is strictly below this protocol's minimum. -/
theorem comparison {n : ℕ} (hn : 2 ≤ n) (s : Schedule n) (r : ℝ)
    {ψ : QState (Reg n)} (hψ : Normalized ψ) (p : Merge (n + (n-1)) → Block) :
    (GateCount.dbqiteEntanglingCount n true : ℝ) + 1 / 2 =
      TreeCost.expected s r ψ ∧ TreeCost.expected s r ψ ≤ total s p := by
  refine ⟨(TreeCost.compare_printed s r hψ hn).1.symm, ?_⟩
  have h (js : List (Merge (n + (n-1)))) :
      (7 / 2 : ℝ) * js.length ≤ (js.map (fun j => cost (p j))).sum := by
    induction js with
    | nil => simp
    | cons j js ih =>
      rw [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
      linarith [minimum (p j)]
  have he := h s.ops
  rw [merge_count, Nat.cast_sub (by omega), Nat.cast_one] at he
  rw [TreeCost.average s r hψ (by omega), total]
  linarith

end Qatlib.Papers.RiemannQITE25.MainResults.FlagLowerBound
