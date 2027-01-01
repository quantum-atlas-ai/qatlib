/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags

@[expose] public section

/-!
# Obstructions to a two-interaction AND on a fresh target

For the last flag in Section 3.1 of arXiv:2504.01065v1, consider
two independent control bits and one clean target. The control outputs
may even change during the computation. A target coupled to only one other
wire in one gate gives a rank obstruction even with arbitrary unitaries
on the control pair before and after. Coupling to each control once
gives a different obstruction from reversibility. These are local
results, with no bound on a compiler that fuses gates across flags.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.FlagObstruction

open Matrix

/-- The two controls, ordered so that the second is coupled to the last gate. -/
abbrev Pair := Bool × Bool

/-- The two slices of a gate with input target zero, indexed by the
output target. Both slices have one row and column per control pair. -/
abbrev Slices := Bool → Matrix Pair Pair ℂ

/-- Correct AND computation preserves the controls, even if each
computational basis column is multiplied by its own phase. -/
def Writes (F : Slices) : Prop :=
  ∀ x : Pair, ∃ z : ℂ, z ≠ 0 ∧ ∀ (y : Pair) (t : Bool),
    F t y x = if y = x ∧ t = (x.1 && x.2) then z else 0

/-- A local operation on the second control with the first a spectator. -/
def onSecond (C : Matrix Bool Bool ℂ) : Matrix Pair Pair ℂ :=
  Matrix.of fun y x => if y.1 = x.1 then C y.2 x.2 else 0

/-- A weak flag specification. The outcome one identifies address
11 unambiguously, with nonzero amplitude there. The input 00 also
has a nonzero output. No restriction is placed on either output
control wire or on the probability of detecting 11. -/
def Detects (F : Slices) : Prop :=
  (∀ x : Pair, x ≠ (true,true) → ∀ y, F true y x = 0) ∧
    (∃ y, F true y (true,true) ≠ 0) ∧ (∃ y, F false y (false,false) ≠ 0)

/-- A clean AND satisfies the weaker flag requirement. -/
theorem detects_of_writes {F : Slices} (h : Writes F) : Detects F := by
  obtain ⟨z,hz,he⟩ := h (true,true)
  obtain ⟨w,hw,hf⟩ := h (false,false)
  refine ⟨?_,⟨(true,true),by simpa [he] using hz⟩,⟨(false,false),by simpa [hf] using hw⟩⟩
  rintro ⟨x,y⟩ hxy t
  obtain ⟨_,_,ht⟩ := h (x,y)
  rw [ht]
  cases x <;> cases y <;> simp at hxy ⊢

/-- The target-one slice of a detector has rank one. -/
theorem rank_one {F : Slices} (h : Detects F) :
    F true ≠ 0 ∧ ∃ u v : Pair → ℂ, F true = vecMulVec u v := by
  obtain ⟨t,ht⟩ := h.2.1
  refine ⟨fun h0 => ht (by rw [h0]; rfl), fun y => F true y (true,true),
    fun x => if x = (true,true) then 1 else 0, ?_⟩
  ext y x
  rw [Matrix.vecMulVec_apply]
  by_cases hx : x = (true,true)
  · simp [hx]
  · simp [hx, h.1 x hx]

private theorem repeated_block_zero {C : Matrix Bool Bool ℂ} {u v : Pair → ℂ}
    (h : onSecond C = vecMulVec u v) : C = 0 := by
  ext i j
  have entry (x y : Bool) :
      (if x = y then C i j else 0) = u (x,i) * v (y,j) :=
    congrArg (fun M : Matrix Pair Pair ℂ => M (x,i) (y,j)) h
  have he : (C i j) ^ 2 = 0 := by
    have e₀ : C i j = u (false,i) * v (false,j) := entry false false
    have e₁ : C i j = u (true,i) * v (true,j) := entry true true
    have e₂ : 0 = u (false,i) * v (true,j) := entry false true
    rw [sq, e₀]
    conv_lhs => rhs; rw [← e₀, e₁]
    calc
      _ = u (false,i) * v (true,j) * (u (true,i) * v (false,j)) := by ring
      _ = 0 := by rw [← e₂, zero_mul]
  exact sq_eq_zero_iff.mp he

/-- If the flag couples just once, its target-one slice has the form
`L (I ⊗ C) R`. Even arbitrary control unitaries on both sides do not
allow such a slice to implement the AND predicate. -/
theorem one_contact {F : Slices} (h : Detects F)
    (L R : Matrix.unitaryGroup Pair ℂ) (C : Matrix Bool Bool ℂ) :
    F true ≠ L.val * onSecond C * R.val := by
  intro hf
  obtain ⟨hne,u,v,hu⟩ := rank_one h
  have ha := Matrix.mem_unitaryGroup_iff'.mp L.property
  have hb := Matrix.mem_unitaryGroup_iff.mp R.property
  have he : onSecond C = vecMulVec (star L.val *ᵥ u) (v ᵥ* star R.val) := by
    have ht := congrArg (fun M : Matrix Pair Pair ℂ => star L.val * M * star R.val) hu
    rw [hf, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ha, Matrix.one_mul,
      Matrix.mul_assoc, hb, Matrix.mul_one, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul] at ht
    exact ht
  have hc := repeated_block_zero he
  have hz : onSecond (0 : Matrix Bool Bool ℂ) = 0 := by ext; simp [onSecond]
  exact hne (by rw [hf, hc, hz, Matrix.mul_zero, Matrix.zero_mul])

/-- First interact with the first control, then with the second.
The intermediate computational basis value of the flag is summed out. -/
def sequential (A B : Matrix Pair Pair ℂ) : Slices :=
  fun t => Matrix.of fun y x => ∑ k : Bool, B (y.2,t) (x.2,k) * A (y.1,k) (x.1,false)

private theorem zero_row {u v p q : Bool → ℂ} (hu : u ≠ 0)
    (hpu : p ⬝ᵥ u = 0) (hpv : p ⬝ᵥ v ≠ 0) (hqu : q ⬝ᵥ u = 0) (hqv : q ⬝ᵥ v = 0) :
    q = 0 := by
  simp only [dotProduct, Fintype.sum_bool] at hpu hpv hqu hqv
  have hd : p true * q false - p false * q true = 0 := by
    by_cases h : u true = 0
    · have hf : u false ≠ 0 := by
        intro hf
        exact hu (by funext b; cases b <;> assumption)
      apply (mul_eq_zero.mp (show _ * u false = 0 from ?_)).resolve_right hf
      linear_combination p true * hqu - q true * hpu
    · apply (mul_eq_zero.mp (show _ * u true = 0 from ?_)).resolve_right h
      linear_combination q false * hpu - p false * hqu
  funext b
  change q b = 0
  apply (mul_eq_zero.mp (show _ * (p true * v true + p false * v false) = 0 from ?_)).resolve_right hpv
  cases b
  · linear_combination p false * hqv + v true * hd
  · linear_combination p true * hqv - v false * hd

/-- Detecting 11 at the second contact would require two linearly
independent intermediate flag states. For second control zero the
flag-one block must then vanish. Unitarity makes the remaining
block invertible, so 01 cannot be rejected. -/
theorem two_contacts (A : Matrix Pair Pair ℂ) (B : Matrix.unitaryGroup Pair ℂ) :
    ¬ Detects (sequential A B.val) := by
  rintro ⟨hz,⟨⟨a,b⟩,hab⟩,⟨⟨c,d⟩,hcd⟩⟩
  let u (k : Bool) := A (c,k) (false,false)
  let v (k : Bool) := A (a,k) (true,false)
  let p (k : Bool) := B.val (b,true) (true,k)
  have hu : u ≠ 0 := by
    intro he
    apply hcd
    change ∑ k : Bool, B.val (d,false) (false,k) * u k = 0
    simp [he]
  have hp : p ⬝ᵥ u = 0 := hz (false,true) (by decide) (c,b)
  have hn : p ⬝ᵥ v ≠ 0 := hab
  have hzero (y k : Bool) : B.val (y,true) (false,k) = 0 := by
    let q (t : Bool) := B.val (y,true) (false,t)
    have h₁ : q ⬝ᵥ u = 0 := hz (false,false) (by decide) (c,y)
    have h₂ : q ⬝ᵥ v = 0 := hz (true,false) (by decide) (a,y)
    exact congrFun (zero_row hu hp hn h₁ h₂) k
  let D : Matrix Bool Bool ℂ := Matrix.of fun i j => B.val (i,true) (true,j)
  have hD : D ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    have he := Matrix.mem_unitaryGroup_iff.mp B.property
    rw [Matrix.star_eq_conjTranspose] at he
    have hh := congrArg (fun M => M (i,true) (j,true)) he
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, hzero, D] using hh
  have hDu : D *ᵥ u = 0 := by
    funext i
    exact hz (false,true) (by decide) (c,i)
  apply hu
  have ht := congrArg (fun t => star D *ᵥ t) hDu
  rwa [Matrix.mulVec_mulVec, Matrix.mem_unitaryGroup_iff'.mp hD, Matrix.one_mulVec,
    Matrix.mulVec_zero] at ht

end Qatlib.Papers.RiemannQITE25.MainResults.FlagObstruction
