/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Banks

@[expose] public section

/-!
# Packed indices and finite-degree tables

A table address is one (2p+1)-bit word. The spin product is bitwise
XOR. Precompute the mixer factors and both kernels once, so a pair
access never scans all p angles. Work is in the scalar RAM model with
constant-time XOR on one address, not constant-time on a bit machine.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


namespace Loops

/-- Address of the componentwise spin product. -/
def pairIndex (a b : Bits p) : Bits p := fun j => a j ^^ b j

theorem pair_sign (a b : Bits p) (j : Pos p) :
    sgn (pairIndex a b j) false = sgn (a j) (b j) := by
  unfold pairIndex
  cases a j <;> cases b j <;> rfl

theorem pair_dot (γ : Fin p → ℝ) (a b : Bits p) :
    dot (Gamma γ) (pairIndex a b) (fun _ => false) = dot (Gamma γ) a b := by
  simp only [dot,pair_sign]

/-- Materialize each entry once and sum its evaluation counter. -/
def tabulate {A : Type} (g : Bits p → A × ℕ) : (Bits p → A) × ℕ :=
  ((fun a => (g a).1),∑ a, ((g a).2 + 1))

theorem tabulate_spec {A : Type} {k : ℕ} (g : Bits p → A × ℕ) (v : Bits p → A)
    (h : ∀ a, g a = (v a,k)) :
    tabulate g = (v,(2*4^p)*(k+1)) := by
  simp only [tabulate,h,Finset.sum_const,Finset.card_univ,smul_eq_mul,count]

/-- Summation across addresses using a scalar accumulator and a counter. -/
def reduce (g : Bits p → ℂ × ℕ) :=
  walk (2*p+1) (fun a x => x + ((g a).1,(g a).2+1)) 0

theorem reduce_spec {k : ℕ} (g : Bits p → ℂ × ℕ) (v : Bits p → ℂ)
    (h : ∀ a, g a = (v a,k)) :
    reduce g = (∑ a, v a,(2*4^p)*(k+1)) := by
  let u (a : Bits p) := ((g a).1,(g a).2+1)
  change walk (2*p+1) (fun a x => x + u a) 0 = _
  rw [walk_sum _ _ u (fun _ _ => rfl),zero_add]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sum,u,h]
  · simp only [Prod.snd_sum,u,h,Finset.sum_const,Finset.card_univ,smul_eq_mul,count]

variable (β γ : Fin p → ℝ) (D : ℕ)

def anglesScan (a : Bits p) :=
  let x := sum (2*p+1) fun j => ((Gamma γ j : ℂ) * zz (a j) false,0)
  let θ := x.1.re / Real.sqrt D
  (((Real.cos θ : ℂ),(Real.sin θ : ℂ)),x.2+1)

def lookup (a : Bits p) : ℂ × ℂ :=
  let θ := dot (Gamma γ) a (fun _ => false) / Real.sqrt D
  (Real.cos θ, Real.sin θ)

theorem anglesScan_spec (a : Bits p) :
    anglesScan γ D a = (lookup γ D a,(2*p+1)+1) := by
  let g := fun j => (Gamma γ j : ℂ) * zz (a j) false
  have he := sum_spec (fun j => (g j,0)) g (fun _ => rfl)
  have h : ∑ j, g j = (dot (Gamma γ) a (fun _ => false) : ℂ) :=
    (dot_complex γ a (fun _ => false)).symm
  rw [h] at he
  unfold g at he
  simp only [anglesScan,he,Complex.ofReal_re,lookup,Nat.zero_add,mul_one]

def setup :=
  let x := tabulate (factor β)
  let u := tabulate (anglesScan γ D)
  ((x.1,u.1),x.2+u.2)

theorem setup_spec : setup β γ D =
    ((f β,lookup γ D),2*4^p*(2*p+2)+2*4^p*(2*p+3)) := by
  simp only [setup,tabulate_spec _ _ (factor_spec β),tabulate_spec _ _ (anglesScan_spec γ D)]

end Loops

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
