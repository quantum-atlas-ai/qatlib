/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedRoot
public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedLevels
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Even and odd bridge equations with arbitrary eigenfunctions

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Joined

variable {i j l : Fin m} {p q : Bool} {z : ℂ}

variable {f : Vertex m → ℂ}

/-- Residual on the two exceptional vertices. -/
def endpoint (m : ℕ) (a b x : ℝ) (z : Bool → ℂ) (p : Bool) :=
  (((m:ℂ)-b*x)*(1-a*x)-((m:ℂ)-1))*z p - (1-a*x)*z (!p)

/-- The equations at the two endpoints are the only conditions left
on a profile. This uses the true Laplacian on all 2m vertices. -/
theorem endpoint_iff (j : Fin m) (a b x : ℝ) (z : Bool → ℂ) :
    weighted (laplacian j) (weights j a b) x (profile j (1-a*x) z) ↔
      ∀ p, endpoint m a b x z p = 0 := by
  constructor
  · intro h p
    have he := h (p,j)
    rw [laplace_at,sum_profile] at he
    simp only [weights,profile] at he
    push_cast at he
    unfold endpoint
    linear_combination he
  · rintro h ⟨p,i⟩
    rw [laplace_at,sum_profile]
    by_cases hi : i = j
    · subst i
      have he := h p
      unfold endpoint at he
      simp only [weights,profile]
      push_cast
      linear_combination he
    · simp only [weights,profile,ite_eq_right hi,add_zero]
      push_cast
      ring

/-- An antisymmetric profile at every root gives a genuine nonzero
eigenvector, without a regular-degree approximation. -/
theorem level (hi : i ≠ j) (hx : 0 < x) (he : secular m a b x = 0) :
    x ∈ levels (laplacian j) (weights j a b) := by
  let z : Bool → ℂ := fun p => if p then -1 else 1
  refine ⟨hx,profile j (1-a*x) z,?_,(endpoint_iff _ _ _ _ _).mpr ?_⟩
  · intro h
    have ha := congrFun h (false,i)
    simp [profile,z,hi] at ha
  · have ha := congrArg Complex.ofReal he
    unfold secular at ha
    push_cast at ha
    rintro (_ | _)
    · simp [endpoint,z]
      linear_combination ha
    · simp [endpoint,z]
      linear_combination -ha

/-- Subtracting the two endpoint equations forces equal amplitudes
when the odd secular polynomial is nonzero. -/
theorem balanced {z : Bool → ℂ} (he : ∀ p, endpoint m a b x z p = 0)
    (hs : secular m a b x ≠ 0) : z false = z true := by
  have hn := Complex.ofReal_ne_zero.mpr hs
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (secular m a b x:ℂ) * (z false-z true) = 0 from ?_)).resolve_left hn
  have hf := he false
  have ht := he true
  simp only [endpoint,Bool.not_false,Bool.not_true] at hf ht
  unfold secular
  push_cast
  linear_combination hf - ht

/-- There is no nonzero eigenmode below the first odd root except
at zero. In particular there is no lower eigenvalue in an omitted subspace. -/
theorem excluded (hm : 2 ≤ m) (hi : i ≠ j) (ha : 0 < a) (hb : 0 < b)
    (hx : a*x < 1) (hne : x ≠ 0) (hs : secular m a b x ≠ 0)
    (hw : weighted (laplacian j) (weights j a b) x f) : f = 0 := by
  let z := fun p => f (p,i)
  have eq : f = profile j (1-a*x) z := recover hm hi hx hw
  have he := (endpoint_iff j a b x z).mp (eq ▸ hw)
  have hz := balanced he hs
  have hn := Complex.ofReal_ne_zero.mpr (even_ne hm ha hb hx hne)
  have hf := he false
  simp only [endpoint,Bool.not_false,hz] at hf
  have ht : z true = 0 := by
    apply (mul_eq_zero.mp (show (((m:ℝ)-1-b*x)*(1-a*x)-((m:ℝ)-1):ℝ) *
      z true = (0:ℂ) from ?_)).resolve_left hn
    push_cast
    linear_combination hf
  have hall : z = 0 := by
    funext p
    cases p
    · exact hz.trans ht
    · exact ht
  rw [eq,hall]
  ext1 v
  simp [profile]

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
