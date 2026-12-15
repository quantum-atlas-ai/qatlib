/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Ring.AddAut
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Tactic.Ring
public import Qatlib.Concepts.Algebraic.HiddenStructure.SemidirectHSP.GroupActions.DihedralAction

/-!
# Blockwise multiplication and involutive actions

Builds scalar multipliers on a product of two cyclic groups and extends an
involutive multiplier to an action of the two-element complement.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Concepts.SemidirectHSP.BlockInvolution
open CyclicActions (coe_negUnit eq_ofAdd mult_zmod_two_cases negUnit zmod_two_cases)

/-- Block group. -/
abbrev BlockGroup (N1 N2 : ℕ) : Type :=
  Multiplicative (ZMod N1) × Multiplicative (ZMod N2)

/-- Block multiplication aut. -/
def blockMulAut {N1 N2 : ℕ} (μ1 : (ZMod N1)ˣ) (μ2 : (ZMod N2)ˣ) :
    MulAut (BlockGroup N1 N2) :=
  MulEquiv.prodCongr
    (AddEquiv.toMultiplicative (AddAut.mulLeft μ1))
    (AddEquiv.toMultiplicative (AddAut.mulLeft μ2))

/-- Block multiplication aut apply. -/
@[simp] lemma blockMulAut_apply {N1 N2 : ℕ} (μ1 : (ZMod N1)ˣ) (μ2 : (ZMod N2)ˣ)
    (a1 : ZMod N1) (a2 : ZMod N2) :
    blockMulAut μ1 μ2 (Multiplicative.ofAdd a1, Multiplicative.ofAdd a2)
      = (Multiplicative.ofAdd ((μ1 : ZMod N1) * a1),
         Multiplicative.ofAdd ((μ2 : ZMod N2) * a2)) := rfl

/-- Block multiplication aut multiplication self. -/
lemma blockMulAut_mul_self {N1 N2 : ℕ} (μ1 : (ZMod N1)ˣ) (μ2 : (ZMod N2)ˣ)
    (h1 : μ1 * μ1 = 1) (h2 : μ2 * μ2 = 1) :
    blockMulAut μ1 μ2 * blockMulAut μ1 μ2 = 1 := by
  have hpt : ∀ q : BlockGroup N1 N2,
      blockMulAut μ1 μ2 (blockMulAut μ1 μ2 q) = q := by
    intro q
    obtain ⟨q1, q2⟩ := q
    obtain ⟨a1, ha1⟩ := eq_ofAdd q1
    obtain ⟨a2, ha2⟩ := eq_ofAdd q2
    rw [ha1, ha2, blockMulAut_apply, blockMulAut_apply,
      ← mul_assoc, ← Units.val_mul, h1, Units.val_one, one_mul,
      ← mul_assoc, ← Units.val_mul, h2, Units.val_one, one_mul]
  refine MulEquiv.ext fun q => ?_
  have hcomp : (blockMulAut μ1 μ2 * blockMulAut μ1 μ2) q
      = blockMulAut μ1 μ2 (blockMulAut μ1 μ2 q) := rfl
  rw [hcomp, hpt q]
  rfl

/-- Inverse action fun. -/
def invActionFun {A : Type*} [Group A] (f : MulAut A) (b : Multiplicative (ZMod 2)) :
    MulAut A :=
  if Multiplicative.toAdd b = 0 then 1 else f

/-- Inverse aut action. -/
def invAutAction {A : Type*} [Group A] (f : MulAut A) (hf : f * f = 1) :
    Multiplicative (ZMod 2) →* MulAut A where
  toFun := invActionFun f
  map_one' := by simp [invActionFun]
  map_mul' := by
    intro a b
    rcases mult_zmod_two_cases a with rfl | rfl <;>
      rcases mult_zmod_two_cases b with rfl | rfl
    · simp [invActionFun]
    · simp [invActionFun]
    · simp [invActionFun]
    · have hab : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)
          = Multiplicative.ofAdd 0 := by
        show Multiplicative.ofAdd ((1 : ZMod 2) + 1) = _
        rw [show ((1 : ZMod 2) + 1) = 0 from by decide]
      rw [hab]
      simp [invActionFun, hf]

/-- Inverse aut action of addition zero. -/
lemma invAutAction_ofAdd_zero {A : Type*} [Group A] (f : MulAut A) (hf : f * f = 1) :
    invAutAction f hf (Multiplicative.ofAdd 0) = 1 := by
  show invActionFun f (Multiplicative.ofAdd 0) = 1
  exact ite_eq_left rfl

/-- Inverse aut action of addition one. -/
lemma invAutAction_ofAdd_one {A : Type*} [Group A] (f : MulAut A) (hf : f * f = 1) :
    invAutAction f hf (Multiplicative.ofAdd 1) = f := by
  show invActionFun f (Multiplicative.ofAdd 1) = f
  exact ite_eq_right one_ne_zero

/-- Block action. -/
def blockAction {N1 N2 : ℕ} (μ1 : (ZMod N1)ˣ) (μ2 : (ZMod N2)ˣ)
    (h1 : μ1 * μ1 = 1) (h2 : μ2 * μ2 = 1) :
    Multiplicative (ZMod 2) →* MulAut (BlockGroup N1 N2) :=
  invAutAction (blockMulAut μ1 μ2) (blockMulAut_mul_self μ1 μ2 h1 h2)

/-- Block action of addition zero. -/
lemma blockAction_ofAdd_zero {N1 N2 : ℕ} (μ1 : (ZMod N1)ˣ) (μ2 : (ZMod N2)ˣ)
    (h1 : μ1 * μ1 = 1) (h2 : μ2 * μ2 = 1) :
    blockAction μ1 μ2 h1 h2 (Multiplicative.ofAdd 0) = 1 :=
  invAutAction_ofAdd_zero _ _

/-- Block action of addition one apply. -/
lemma blockAction_ofAdd_one_apply {N1 N2 : ℕ} (μ1 : (ZMod N1)ˣ) (μ2 : (ZMod N2)ˣ)
    (h1 : μ1 * μ1 = 1) (h2 : μ2 * μ2 = 1) (a1 : ZMod N1) (a2 : ZMod N2) :
    blockAction μ1 μ2 h1 h2 (Multiplicative.ofAdd 1)
        (Multiplicative.ofAdd a1, Multiplicative.ofAdd a2)
      = (Multiplicative.ofAdd ((μ1 : ZMod N1) * a1),
         Multiplicative.ofAdd ((μ2 : ZMod N2) * a2)) :=
  rfl

/-- Block semidirect product. -/
def BlockSemidirectProduct (N1 N2 : ℕ) (μ1 : (ZMod N1)ˣ) (μ2 : (ZMod N2)ˣ)
    (h1 : μ1 * μ1 = 1) (h2 : μ2 * μ2 = 1) : Type :=
  BlockGroup N1 N2 ⋊[blockAction μ1 μ2 h1 h2] (Multiplicative (ZMod 2))

/-- Cardinality block group. -/
lemma card_blockGroup (N1 N2 : ℕ) : Nat.card (BlockGroup N1 N2) = N1 * N2 := by
  rw [Nat.card_prod, ← Nat.card_congr (Multiplicative.ofAdd (α := ZMod N1)),
    ← Nat.card_congr (Multiplicative.ofAdd (α := ZMod N2)), Nat.card_zmod, Nat.card_zmod]

/-- Cardinality block semidirect product. -/
lemma card_blockSemidirectProduct (N1 N2 : ℕ) (μ1 : (ZMod N1)ˣ) (μ2 : (ZMod N2)ˣ)
    (h1 : μ1 * μ1 = 1) (h2 : μ2 * μ2 = 1) :
    Nat.card (BlockSemidirectProduct N1 N2 μ1 μ2 h1 h2) = 2 * (N1 * N2) := by
  show Nat.card (BlockGroup N1 N2 ⋊[blockAction μ1 μ2 h1 h2] (Multiplicative (ZMod 2)))
    = 2 * (N1 * N2)
  rw [SemidirectProduct.card, card_blockGroup,
    ← Nat.card_congr (Multiplicative.ofAdd (α := ZMod 2)), Nat.card_zmod]
  ring

/-- Multiplication left mem of subgroup. -/
lemma mulLeft_mem_of_subgroup {N : ℕ} [NeZero N] (μ : (ZMod N)ˣ)
    (S : Subgroup (Multiplicative (ZMod N))) {x : ZMod N}
    (hx : (Multiplicative.ofAdd x : Multiplicative (ZMod N)) ∈ S) :
    Multiplicative.ofAdd ((μ : ZMod N) * x) ∈ S := by
  have hpow : ∀ n : ℕ, (Multiplicative.ofAdd x : Multiplicative (ZMod N)) ^ n
      = Multiplicative.ofAdd (((n : ℕ) : ZMod N) * x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, ← ofAdd_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hround0 : ((μ.val.val : ℕ) : ZMod N) = (μ : ZMod N) := by
    apply ZMod.val_injective N
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt μ.val)]
  have hround : ((μ.val.val : ℕ) : ZMod N) * x = ((μ : ZMod N) * x) := by rw [hround0]
  rw [← hround, ← hpow (ZMod.val μ.val)]
  exact Subgroup.pow_mem S hx (ZMod.val μ.val)

/-- Block prod invariant. -/
theorem blockProd_invariant {N1 N2 : ℕ} [NeZero N1] [NeZero N2]
    (μ1 : (ZMod N1)ˣ) (μ2 : (ZMod N2)ˣ) (h1 : μ1 * μ1 = 1) (h2 : μ2 * μ2 = 1)
    (S1 : Subgroup (Multiplicative (ZMod N1))) (S2 : Subgroup (Multiplicative (ZMod N2))) :
    ∀ b : Multiplicative (ZMod 2),
      (blockAction μ1 μ2 h1 h2 b) '' (↑(Subgroup.prod S1 S2) : Set (BlockGroup N1 N2))
        ⊆ (↑(Subgroup.prod S1 S2) : Set (BlockGroup N1 N2)) := by
  intro b y hy
  rcases mult_zmod_two_cases b with rfl | rfl
  · rw [show (blockAction μ1 μ2 h1 h2 (Multiplicative.ofAdd 0)
        : MulAut (BlockGroup N1 N2)) = 1 from blockAction_ofAdd_zero μ1 μ2 h1 h2] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa using hx
  · obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨x1, x2⟩ := x
    obtain ⟨a1, ha1⟩ := eq_ofAdd x1
    obtain ⟨a2, ha2⟩ := eq_ofAdd x2
    rw [ha1, ha2] at hx ⊢
    obtain ⟨hm1, hm2⟩ := Subgroup.mem_prod.mp hx
    rw [blockAction_ofAdd_one_apply]
    exact Subgroup.mem_prod.mpr
      ⟨mulLeft_mem_of_subgroup μ1 S1 hm1, mulLeft_mem_of_subgroup μ2 S2 hm2⟩

/-- Invariant equivalence image one. -/
theorem invariant_iff_image_one {A : Type*} [Group A]
    (φ : Multiplicative (ZMod 2) →* MulAut A) (S : Subgroup A) :
    (∀ b : Multiplicative (ZMod 2), (φ b) '' (S : Set A) ⊆ (S : Set A))
      ↔ ∀ x ∈ S, φ (Multiplicative.ofAdd 1) x ∈ S := by
  constructor
  · intro h x hx
    exact h (Multiplicative.ofAdd 1) (Set.mem_image_of_mem _ hx)
  · intro h b y hy
    rcases mult_zmod_two_cases b with rfl | rfl
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [ofAdd_zero, map_one]
      simpa using hx
    · obtain ⟨x, hx, rfl⟩ := hy
      exact h x hx

/-- Block invariant equivalence coord action. -/
theorem blockInvariant_iff_coordAction {N1 N2 : ℕ} [NeZero N1] [NeZero N2]
    (μ1 : (ZMod N1)ˣ) (μ2 : (ZMod N2)ˣ) (h1 : μ1 * μ1 = 1) (h2 : μ2 * μ2 = 1)
    (S : Subgroup (BlockGroup N1 N2)) :
    (∀ b : Multiplicative (ZMod 2),
        (blockAction μ1 μ2 h1 h2 b) '' (S : Set (BlockGroup N1 N2))
          ⊆ (S : Set (BlockGroup N1 N2)))
      ↔ ∀ x1 : ZMod N1, ∀ x2 : ZMod N2,
          (Multiplicative.ofAdd x1, Multiplicative.ofAdd x2) ∈ S →
          (Multiplicative.ofAdd ((μ1 : ZMod N1) * x1),
            Multiplicative.ofAdd ((μ2 : ZMod N2) * x2)) ∈ S := by
  constructor
  · intro h x1 x2 hx
    exact h (Multiplicative.ofAdd 1) (Set.mem_image_of_mem _ hx)
  · intro h b y hy
    rcases mult_zmod_two_cases b with rfl | rfl
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [ofAdd_zero, map_one]
      simpa using hx
    · obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨x1, x2⟩ := x
      obtain ⟨a1, ha1⟩ := eq_ofAdd x1
      obtain ⟨a2, ha2⟩ := eq_ofAdd x2
      rw [ha1, ha2] at hx ⊢
      rw [blockAction_ofAdd_one_apply]
      exact h a1 a2 hx

/-- Diag subgroup. -/
def diagSubgroup (N : ℕ) : Subgroup (BlockGroup N N) where
  carrier := {p | p.1 = p.2}
  mul_mem' := by
    intro a b ha hb
    show a.1 * b.1 = a.2 * b.2
    rw [ha, hb]
  one_mem' := rfl
  inv_mem' := by
    intro a ha
    show a.1⁻¹ = a.2⁻¹
    rw [ha]

/-- Mem diag subgroup. -/
lemma mem_diagSubgroup {N : ℕ} (p : BlockGroup N N) (h : p.1 = p.2) :
    p ∈ diagSubgroup N := h

/-- Diag pair. -/
def diagPair (N : ℕ) (g : ZMod N) : BlockGroup N N :=
  (Multiplicative.ofAdd g, Multiplicative.ofAdd g)

/-- Diag gen. -/
def diagGen (N : ℕ) : BlockGroup N N :=
  diagPair N (1 : ZMod N)

/-- Diag dpow. -/
def diagDPow (N : ℕ) (g : ZMod N) : Subgroup (BlockGroup N N) :=
  Subgroup.zpowers (diagPair N g)

/-- Diag dpow upper bound diag subgroup. -/
lemma diagDPow_le_diagSubgroup {N : ℕ} {g : ZMod N} :
    diagDPow N g ≤ diagSubgroup N :=
  Subgroup.zpowers_le.mpr (mem_diagSubgroup _ rfl)

/-- Diag swap. -/
def diagSwap (N : ℕ) : BlockGroup N N :=
  (Multiplicative.ofAdd ((-1 : ZMod N) * 1), Multiplicative.ofAdd ((1 : ZMod N) * 1))

/-- Neg unit multiplication self. -/
lemma negUnit_mul_self (N : ℕ) : negUnit N * negUnit N = 1 := by
  apply Units.ext
  show (-1 : ZMod N) * (-1 : ZMod N) = 1
  ring

/-- Neg block action. -/
abbrev negBlockAction (N : ℕ) : Multiplicative (ZMod 2) →* MulAut (BlockGroup N N) :=
  blockAction (negUnit N) (1 : (ZMod N)ˣ) (negUnit_mul_self N)
    (mul_one (1 : (ZMod N)ˣ))

/-- Diag swap image. -/
lemma diagSwap_image (N : ℕ) :
    negBlockAction N (Multiplicative.ofAdd 1) (diagGen N) = diagSwap N := by
  show (blockAction (negUnit N) (1 : (ZMod N)ˣ) (negUnit_mul_self N)
      (mul_one (1 : (ZMod N)ˣ)) (Multiplicative.ofAdd 1))
      (Multiplicative.ofAdd (1 : ZMod N), Multiplicative.ofAdd (1 : ZMod N))
    = diagSwap N
  rw [blockAction_ofAdd_one_apply]
  simp [coe_negUnit, diagSwap]

/-- Diag swap not mem. -/
theorem diagSwap_not_mem {N : ℕ} (h2 : (1 : ZMod N) + 1 ≠ 0) :
    diagSwap N ∉ diagDPow N (1 : ZMod N) := by
  intro hmem
  have hin : diagSwap N ∈ diagSubgroup N := diagDPow_le_diagSubgroup hmem
  have heq : Multiplicative.ofAdd ((-1 : ZMod N) * 1)
      = Multiplicative.ofAdd ((1 : ZMod N) * 1) := hin
  have hcoord : ((-1 : ZMod N) * 1) = ((1 : ZMod N) * 1) :=
    congrArg Multiplicative.toAdd heq
  simp at hcoord
  have e : (1 : ZMod N) + (-1 : ZMod N) = 0 := add_neg_cancel 1
  rw [hcoord] at e
  exact h2 e

/-- Diag not invariant. -/
theorem diag_not_invariant {N : ℕ} (h2 : (1 : ZMod N) + 1 ≠ 0) :
    ¬ ∀ b : Multiplicative (ZMod 2),
      (negBlockAction N b) '' (↑(diagDPow N (1 : ZMod N)) : Set (BlockGroup N N))
        ⊆ (↑(diagDPow N (1 : ZMod N)) : Set (BlockGroup N N)) := by
  intro h
  have hgen : diagGen N ∈ diagDPow N (1 : ZMod N) := Subgroup.mem_zpowers _
  have himg : (negBlockAction N (Multiplicative.ofAdd 1)) (diagGen N)
      ∈ (↑(diagDPow N (1 : ZMod N)) : Set (BlockGroup N N)) :=
    h (Multiplicative.ofAdd 1) (Set.mem_image_of_mem _ hgen)
  rw [diagSwap_image] at himg
  exact diagSwap_not_mem h2 himg

/-- Diag counterexample zmod5. -/
theorem diagCounterexample_zmod5 :
    ¬ ∀ b : Multiplicative (ZMod 2),
      (negBlockAction 5 b) '' (↑(diagDPow 5 (1 : ZMod 5)) : Set (BlockGroup 5 5))
        ⊆ (↑(diagDPow 5 (1 : ZMod 5)) : Set (BlockGroup 5 5)) :=
  diag_not_invariant (by decide)

/-- Invariant diag forces coord identity. -/
theorem invariant_diag_forces_coordEq {N : ℕ} (μ1 μ2 : (ZMod N)ˣ)
    (h1 : μ1 * μ1 = 1) (h2 : μ2 * μ2 = 1) (g : ZMod N)
    (hinv : ∀ b : Multiplicative (ZMod 2),
      (blockAction μ1 μ2 h1 h2 b) '' (↑(diagDPow N g) : Set (BlockGroup N N))
        ⊆ (↑(diagDPow N g) : Set (BlockGroup N N))) :
    (μ1 : ZMod N) * g = (μ2 : ZMod N) * g := by
  have hmem : (Multiplicative.ofAdd g, Multiplicative.ofAdd g)
      ∈ diagDPow N g := Subgroup.mem_zpowers _
  have himg : (blockAction μ1 μ2 h1 h2 (Multiplicative.ofAdd 1))
      (Multiplicative.ofAdd g, Multiplicative.ofAdd g)
      ∈ (↑(diagDPow N g) : Set (BlockGroup N N)) :=
    hinv (Multiplicative.ofAdd 1) (Set.mem_image_of_mem _ hmem)
  rw [blockAction_ofAdd_one_apply] at himg
  exact diagDPow_le_diagSubgroup himg

end Qatlib.Concepts.SemidirectHSP.BlockInvolution
