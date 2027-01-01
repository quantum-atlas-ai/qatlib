/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoTriples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Contributions of active triples to the leaf energies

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


/-- Spectator shift of a single triple in a bank. -/
def tap (b : Bool) (p : Triple a) (x : Fin (size a) → Bool) : ℝ :=
  if ∀ i ∈ tags b p, x i = true then charge (size a) (a^3) else 0

/-- Total shift from a bank. -/
def bank (b : Bool) (x : Fin (size a) → Bool) := ∑ p : Triple a, tap b p x

/-- Sum of all the leaf contributions, measured down from either unshifted level. -/
def drop (x : Fin (size a) → Bool) :=
  unit (size a) * index x + (bank false x + bank true x)

/-- Small changes from individual activated triples. -/
theorem tap_bound (b : Bool) (p : Triple a) (x : Fin (size a) → Bool) :
    0 ≤ tap b p x ∧ tap b p x ≤ charge (size a) (a^3) := by
  have hp := (charge_bounds (size a) (a^3)).1.le
  unfold tap
  split <;> exact ⟨by first | exact hp | exact le_rfl,by first | exact hp | exact le_rfl⟩

/-- The accumulated charges of the two banks do not reach one label unit. -/
theorem banks_bound (x : Fin (size a) → Bool) :
    0 ≤ bank false x + bank true x ∧ bank false x + bank true x < unit (size a) := by
  have hp (b : Bool) : 0 ≤ bank b x := Finset.sum_nonneg fun p _ => (tap_bound b p x).1
  have hu (b : Bool) : bank b x ≤ ((a^3:ℕ):ℝ)*charge (size a) (a^3) := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => (tap_bound b p x).2)
    simpa only [bank,Finset.sum_const,Finset.card_univ,triple_card,nsmul_eq_mul] using h
  refine ⟨add_nonneg (hp _) (hp _),?_⟩
  linarith only [hu false,hu true,(charge_bounds (size a) (a^3)).2.2]

/-- The entire shift determines the spectator word. -/
theorem drop_unique (a : ℕ) : Function.Injective (drop (a:=a)) :=
  disturb _ (banks_bound (a:=a))

/-- All shifts lie in a quarter interval. Nonempty words have a uniform separation from zero. -/
theorem drop_bounds (x : Fin (size a) → Bool) :
    0 ≤ drop x ∧ drop x < 1/4 ∧ (x ≠ (fun _ => false) → spacing (size a) ≤ drop x) :=
  shifted x (banks_bound x).1 (banks_bound x).2

/-- At the empty word every spectator is inactive. -/
theorem drop_zero (a : ℕ) : drop (a:=a) (fun _ => false) = 0 := by
  have hz (b : Bool) (p : Triple a) : tap b p (fun _ => false) = 0 := by
    apply ite_eq_right
    intro hc
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (tags b p).card by rw [tags_card]; decide)
    exact Bool.false_ne_true (hc i hi)
  simp [drop,index,bank,hz]

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
