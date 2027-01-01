/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Mass
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Summing complete-graph histories in two blocks

Each vertex receives a complex weight and each unordered pair has a
symmetric kernel. The first block and the second may have different
alphabets. Eliminating a vertex multiplies the remaining weights by
its interaction with that vertex.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


variable {A : Type} (K : A → A → ℂ)

/-- Keep the interaction with the eliminated vertex x. -/
def attach (x : A) (w : A → ℂ) : A → ℂ := fun y => w y * K x y

theorem commute (x y : A) (w : A → ℂ) :
    attach K x (attach K y w) = attach K y (attach K x w) := by
  funext z
  exact mul_right_comm _ _ _

/-- The weighted sum on m labelled vertices. -/
def partition (S : Finset A) : ℕ → (A → ℂ) → ℂ
  | 0,_ => 1
  | m+1,w => ∑ x ∈ S, w x * partition S m (attach K x w)

/-- k vertices in H, then m in S, with all interactions included. -/
def blocks (H S : Finset A) : ℕ → ℕ → (A → ℂ) → (A → ℂ) → ℂ
  | 0,m,_,v => partition K S m v
  | k+1,m,u,v => ∑ x ∈ H, u x * blocks H S k m (attach K x u) (attach K x v)

variable (H S : Finset A) (k m : ℕ)

theorem partition_congr {u v : A → ℂ} (h : ∀ x ∈ S, u x = v x) :
    partition K S m u = partition K S m v := by
  induction m generalizing u v with
  | zero => rfl
  | succ m ih =>
    rw [partition,partition]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [h x hx]
    exact congrArg (v x * ·) (ih (fun y hy => by rw [attach,attach,h y hy]))

/-- A low-block vertex can be exposed before the high block by
symmetry of the cross interaction. -/
theorem from_second (hs : ∀ x y, K x y = K y x) (u v : A → ℂ) :
    blocks K H S k (m+1) u v =
      ∑ y ∈ S, v y * blocks K H S k m (attach K y u) (attach K y v) := by
  induction k generalizing u v with
  | zero => rfl
  | succ k ih =>
    simp only [blocks,ih,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [commute K y x u,commute K y x v]
    simp only [attach,hs x y]
    ring

/-- Scaling only the first block contributes one factor per vertex of H. -/
theorem scale (u v : A → ℂ) (c : ℂ) :
    blocks K H S k m (fun x => c * u x) v = c^k * blocks K H S k m u v := by
  induction k generalizing u v with
  | zero => simp only [blocks,pow_zero,one_mul]
  | succ k ih =>
    rw [blocks,blocks,pow_succ,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have he : attach K x (fun y => c * u y) = fun y => c * (attach K x u y) :=
      funext fun _ => mul_assoc _ _ _
    rw [he,ih]
    ring

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
