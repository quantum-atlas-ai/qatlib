/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoIndependent
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.SiteTest
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Minimality of all advertised supports

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace EchoFamily

variable {a r : ℕ}
variable {ρ : Fin D ≃ (Fin (size a + 1) → Bool)} {p q : Fin D}


/-- Every listed spectator is essential, as witnessed by removing just that spectator. -/
theorem leaf_required {w : Tag a} {S : Finset (Fin (size a + 1))}
    (hl : LocalOn ρ S (term ρ w)) {j : Fin (size a)} (hj : j ∈ leaves w) : j.succ ∈ S := by
  have hp : (coefficient w:ℂ) ≠ 0 := by
    rcases w with (⟨b,u⟩|(_|i))
    · exact_mod_cast (charge_bounds (size a) (a^3)).1.ne'
    · simp [leaves] at hj
    exact_mod_cast (weight_bounds i).1.ne'
  let T := leaves w
  have hx : ¬ T ⊆ T.erase j := fun h => Finset.notMem_erase j T (h hj)
  have hs := response ρ w T
  have he := response ρ w (T.erase j)
  rw [ite_eq_left (Finset.Subset.refl _)] at hs
  rw [ite_eq_right hx] at he
  by_contra hh
  have hi : ∀ k, k ≠ j.succ → ρ (probe ρ T) k = ρ (probe ρ (T.erase j)) k := by
    intro k
    cases k using Fin.cases with
    | zero => simp [probe,cell]
    | succ i =>
      intro h
      have hn : i ≠ j := fun e => h (congrArg Fin.succ e)
      simp [probe,cell,hn]
  rw [OneSite.same_diagonal hl hh hi,he] at hs
  exact hp hs.symm

/-- The central rotations, field and special one-leaf correction really use the central bit. -/
theorem centre_required {w : Tag a} {S : Finset (Fin (size a + 1))}
    (hl : LocalOn ρ S (term ρ w)) (hc : central w = true) : 0 ∈ S := by
  let p := top ρ
  let q := Star.flip ρ p
  have hp : ρ p 0 = false := by simp [p,top,cell]
  have hq : ρ q 0 = true := by simp [q,Star.center,hp]
  have hn : ρ p 0 ≠ ρ q 0 := by rw [hp,hq]; decide
  have he : p ≠ q := fun h => hn (by rw [h])
  have hi : ∀ k, k ≠ 0 → ρ p k = ρ q k := fun k hk => (Star.other hk ρ p).symm
  have hx : word ρ p = word ρ q := funext fun i => hi _ i.succ_ne_zero
  rcases w with (⟨b,u⟩|(_|j))
  · refine OneSite.required hl hn ?_
    have h : pulse ρ p q = 1 := by simp [pulse,OneSite.bitFlip,Star.switch,q]
    cases b <;> norm_num [term,drive,Matrix.smul_apply,half,h,data_entry,he]
  · by_contra hm
    have hh := OneSite.same_diagonal hl hm hi
    norm_num [term,field,data_entry,Star.sign,hp,hq] at hh
  have hj : j.val = 0 := by simpa [central] using hc
  by_contra hm
  have hh := OneSite.same_diagonal hl hm hi
  simp [term,trim,data_entry,correction,hj,Star.sign,hp,hq,bias,hx] at hh
  linarith

/-- The chosen set is the smallest physical support. -/
theorem minimal {w : Tag a} {S : Finset (Fin (size a + 1))} :
    LocalOn ρ S (term ρ w) ↔ wires w ⊆ S := by
  refine ⟨fun hl j hj => ?_,fun h j hj => local_term ρ w j (fun he => hj (h he))⟩
  cases j using Fin.cases with
  | zero => exact centre_required hl ((mem_zero _).mp hj)
  | succ i => exact leaf_required hl ((mem_succ _ _).mp hj)

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
