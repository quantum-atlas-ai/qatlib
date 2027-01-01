/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Paths
public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.DegreeStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Streaming a tuple of path addresses

For fixed arity q the finite-degree algorithm can stream the
q-address sum, retaining one accumulator at each level. We count
one addition per visited child. The table address is a packed
(2p+1)-bit word as in the binary iteration.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Scan

open Definitions Message.Loops
variable {p : ℕ}

/-- Nested reduction over k ordered paths. -/
def fold : (k : ℕ) → (Paths p k → ℂ × ℕ) → ℂ × ℕ
  | 0, g => g Fin.elim0
  | k+1, g => reduce fun a => fold k fun b => g (Fin.cons a b)

/-- Cost under a uniform inner-cell charge c. -/
def work (p c : ℕ) : ℕ → ℕ
  | 0 => c
  | k+1 => (2*4^p) * (work p c k + 1)

/-- The folded value and its exact count. -/
theorem fold_spec (k c : ℕ) (g : Paths p k → ℂ × ℕ) (v : Paths p k → ℂ)
    (h : ∀ b, g b = (v b,c)) :
    fold k g = (∑ b, v b,work p c k) := by
  induction k with
  | zero =>
    rw [fold,h,work,Fintype.sum_unique]
    exact congrArg (fun b => (v b,c)) (Subsingleton.elim _ _)
  | succ k ih =>
    rw [fold,reduce_spec _ (fun a => ∑ b, v (Fin.cons a b))
      (fun a => ih _ (fun b => v (Fin.cons a b)) (fun b => h _))]
    rw [← (Fin.consEquiv (n := k) (fun _ => Bits p)).sum_comp v,Fintype.sum_prod_type,work]
    rfl

/-- The nested scan needs less than two extra cells of work per
full tuple, in addition to the leaf charge. -/
theorem work_bound (k c : ℕ) :
    work p c k + 2 ≤ (2*4^p)^k * (c+2) := by
  induction k with
  | zero => simp [work]
  | succ k ih =>
    have hb : 2 ≤ 2*4^p := Nat.le_mul_of_pos_right _ (by positivity)
    rw [work,pow_succ']
    have hh := Nat.mul_le_mul_left (2*4^p) ih
    linarith only [hb,hh]

/-- Encode the spin product and accumulate all single-site weights.
The three charged operations per site are XOR and two scalar products. -/
def pack (F v : Bits p → ℂ) : (k : ℕ) → Paths p k → (Bits p × ℂ) × ℕ
  | 0,_ => ((fun _ => false,1),0)
  | k+1,b =>
    let t := pack F v k fun i => b i.succ
    ((pairIndex (b 0) t.1.1,(F (b 0) * v (b 0)) * t.1.2),t.2+3)

/-- The packed address realizes the parity of a tuple at every
coordinate and the weight is its full product. -/
theorem pack_spec (β : Fin p → ℝ) (v : Bits p → ℂ) (k : ℕ) (b : Paths p k) :
    (∀ j, spin ((pack (f β) v k b).1.1 j) = product b j) ∧
    (pack (f β) v k b).1.2 = weight β v b ∧ (pack (f β) v k b).2 = 3*k := by
  induction k with
  | zero => simp [pack,product,spin,weight]
  | succ k ih =>
    obtain ⟨hs,hw,hc⟩ := ih fun i => b i.succ
    refine ⟨fun j => ?_,?_,?_⟩
    · have h (x y : Bool) : spin (x ^^ y) = spin x * spin y := by
        cases x <;> cases y <;> simp [spin]
      rw [pack,product,Fin.prod_univ_succ]
      simp only [pairIndex,h,hs]
      rfl
    · rw [pack,weight,Fin.prod_univ_succ]
      simp only [hw]
      rfl
    · simp only [pack,hc,Nat.mul_succ]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Scan
