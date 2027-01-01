/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Rows
public import Qatlib.Papers.AdiabVsAnn02.MainResults.WeightPath
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Intertwining the root-bit blocks and the layer basis

Lift the ordinary-bit relation already used for the cubic and spike
examples separately on each root branch. The root interaction acts
identically on both sets of leaf coordinates.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

open Annealing

/-- The root, in the matrix order of Eq. (44), and all n ordinary bits. -/
abbrev FullSite (n : ℕ) := Fin 2 × Bits n

/-- A root Hamiltonian and a possibly different ordinary-bit block
for each value of the root. -/
def blocks {ι : Type} [DecidableEq ι] (K : Matrix (Fin 2) (Fin 2) ℝ)
    (A : Fin 2 → Matrix ι ι ℝ) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ :=
  fun z y => K z.1 y.1 * (if z.2 = y.2 then 1 else 0) +
    (if z.1 = y.1 then A z.1 z.2 y.2 else 0)

/-- Extend a basis map by the identity on the root. -/
def both {ι κ : Type} (B : Matrix ι κ ℝ) : Matrix (Fin 2 × ι) (Fin 2 × κ) ℝ :=
  fun z y => if z.1 = y.1 then B z.2 y.2 else 0

/-- The two-branch matrix commutes with any common embedding
intertwining its two leaf blocks. -/
theorem block_transfer {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (K : Matrix (Fin 2) (Fin 2) ℝ) (A : Fin 2 → Matrix ι ι ℝ)
    (C : Fin 2 → Matrix κ κ ℝ) (B : Matrix ι κ ℝ) (h : ∀ a, A a * B = B * C a) :
    blocks K A * both B = both B * blocks K C := by
  ext ⟨a,z⟩ ⟨b,i⟩
  have he (q) : (∑ x, B x i*A q z x) = ∑ j, B z j*C q j i := by
    simpa only [mul_apply,mul_comm] using congrFun (congrFun (h q) z) i
  fin_cases a <;> fin_cases b <;>
    simp [mul_apply,Fintype.sum_prod_type,blocks,both,mul_add,
      sum_add_distrib,mul_ite,ite_mul,he,mul_comm]

/-- Hermiticity is inherited from the root field and the two leaf blocks. -/
theorem blocks_hermitian {ι : Type} [DecidableEq ι]
    {K : Matrix (Fin 2) (Fin 2) ℝ} {A : Fin 2 → Matrix ι ι ℝ}
    (hK : K.IsHermitian) (hA : ∀ a, (A a).IsHermitian) : (blocks K A).IsHermitian := by
  apply Matrix.IsHermitian.ext
  rintro ⟨a,z⟩ ⟨b,y⟩
  have hr : K b a = K a b := by simpa using hK.apply a b
  have hl : A a y z = A a z y := by simpa using (hA a).apply z y
  by_cases h : a = b
  · subst b
    simp [blocks,hl,eq_comm]
  · simp [blocks,h,Ne.symm h,hr,eq_comm]

/-- The complete original root-dependent leaf cost. -/
def clause (n : ℕ) (a : Fin 2) (w : ℕ) := bushCost n (decide (a = 0)) w

/-- Full computational-basis linear path with physical root strength
λ(n+1) and unit fields on the ordinary bits. -/
def fullMatrix (n : ℕ) (d s : ℝ) : Matrix (FullSite n) (FullSite n) ℝ :=
  blocks (((1-s)*strength n d) • bushBitA)
    (fun a => WeightSector.full n (clause n a) 1 s)

/-- The full generator is Hermitian at all parameter values. -/
theorem full_hermitian (n : ℕ) (d s : ℝ) : (fullMatrix n d s).IsHermitian :=
  blocks_hermitian (bushBitA_isHermitian.smul (by simp [IsSelfAdjoint]))
    (fun a => WeightSector.hermitian _ _ _ _)

/-- Rewriting the stored sector Hamiltonian as the corresponding
two root blocks keeps the same field coefficients. -/
theorem sector_blocks (n : ℕ) (d s : ℝ) : bushHLam n d s =
    blocks (((1-s)*strength n d) • bushBitA)
      (fun a => WeightSector.reduced n (clause n a) 1 s) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a = b <;> by_cases hh : i = j <;>
    simp [bushHLam,bushH0Lam,bushB,bushHP,blocks,WeightSector.reduced,unitDriver,
      strength,clause,h,hh] <;> ring

/-- Exact restriction to both normalized leaf-weight chains. -/
theorem intertwine (n : ℕ) (d s : ℝ) :
    fullMatrix n d s * both (WeightSector.basis n) =
      both (WeightSector.basis n) * bushHLam n d s := by
  rw [sector_blocks,fullMatrix]
  exact block_transfer _ _ _ _ (fun _ => WeightSector.intertwines _ _ _ _)

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
