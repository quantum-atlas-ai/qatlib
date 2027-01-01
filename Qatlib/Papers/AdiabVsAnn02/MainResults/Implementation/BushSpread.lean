/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushOrderLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomially weighted errors on the whole physical lattice

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}

/-- The polynomial weight is at least one, even on a site exactly at the critical center. -/
def scaleAt (n i : ℕ) := 1+|point n i|

/-- Uniform lower bound of one. -/
theorem scaleAt_ge (n i : ℕ) : 1 ≤ scaleAt n i :=
  le_add_of_nonneg_right (abs_nonneg _)

/-- Strict positivity on all sites. -/
theorem scaleAt_pos (n i : ℕ) : 0 < scaleAt n i := zero_lt_one.trans_le (scaleAt_ge n i)

/-- A fixed power of the critical scale times at most polynomial growth
in the physical coordinate. The polynomial degree is independent of size. -/
def Spread (p : ℕ) (F : ℕ → ℕ → ℝ) :=
  ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ i, i ≤ n →
    |F n i| ≤ C*core n^p*scaleAt n i^k

/-- A bound for a scalar transfers to every site. -/
theorem Rate.spread (h : Rate p X) : Spread p (fun n _ => X n) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨0,C,hC,h.mono fun n hn _ _ => by rwa [pow_zero,mul_one]⟩

/-- The site coordinate itself has linear growth. -/
theorem point_spread : Spread 0 point := by
  refine ⟨1,1,zero_lt_one,Eventually.of_forall fun n i _ => ?_⟩
  rw [pow_zero,one_mul,one_mul,pow_one,scaleAt]
  exact le_add_of_nonneg_left zero_le_one

/-- Pointwise domination on the physical range. -/
theorem Spread.le (h : Spread p H) (e : ∀ᶠ n in atTop, ∀ i, i ≤ n → |G₁ n i| ≤ |H n i|) :
    Spread p G₁ := by
  obtain ⟨k,C,hC,h⟩ := h
  exact ⟨k,C,hC,(e.and h).mono fun _ hh i hi => (hh.1 i hi).trans (hh.2 i hi)⟩

/-- Rewriting on the physical range leaves all error bounds unchanged. -/
theorem Spread.congr (h : Spread p H) (e : ∀ᶠ n in atTop, ∀ i, i ≤ n → H n i = G₁ n i) :
    Spread p G₁ := h.le (e.mono fun _ hh i hi => by rw [hh i hi])

/-- The degree of the weight can be increased to any given larger value. -/
theorem Spread.bound (h : Spread p H) :
    ∃ k, ∀ l : ℕ, k ≤ l → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ i, i ≤ n →
      |H n i| ≤ C*core n^p*scaleAt n i^l := by
  obtain ⟨k,C,hC,h⟩ := h
  refine ⟨k,fun l hl => ⟨C,hC,?_⟩⟩
  filter_upwards [h] with n hn i hi
  exact (hn i hi).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (scaleAt_ge _ _) hl)
    (mul_pos hC (pow_pos (core_pos n) p)).le)

/-- Sum of polynomially weighted errors. -/
theorem Spread.add (h : Spread p H) (g : Spread p G₁) :
    Spread p (fun n i => H n i+G₁ n i) := by
  obtain ⟨k,hk⟩ := h.bound
  obtain ⟨l,hl⟩ := g.bound
  obtain ⟨C,hC,hc⟩ := hk (k+l) (by omega)
  obtain ⟨D,hD,hd⟩ := hl (k+l) (by omega)
  refine ⟨k+l,C+D,add_pos hC hD,?_⟩
  filter_upwards [hc,hd] with n hn hm i hi
  rw [add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hn i hi) (hm i hi))

/-- Multiplication adds both the error orders and the polynomial degrees. -/
theorem Spread.mul (h : Spread p H) (g : Spread k G₁) :
    Spread (p+k) (fun n i => H n i*G₁ n i) := by
  obtain ⟨l,C,hC,h⟩ := h
  obtain ⟨j,D,hD,g⟩ := g
  refine ⟨l+j,C*D,mul_pos hC hD,?_⟩
  filter_upwards [h,g] with n hn hm i hi
  rw [abs_mul]
  refine (mul_le_mul (hn i hi) (hm i hi) (abs_nonneg _)
    ((abs_nonneg _).trans (hn i hi))).trans_eq ?_
  rw [pow_add,pow_add]
  ring

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
