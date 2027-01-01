/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Mass
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Hyperedge path products in Section 8

For arXiv:2110.14206v3, Eqs. (8.7)–(8.10), a hyperedge of size
q has k = q−1 paths in a message to its remaining incident vertex.
The final sine sum instead uses all q paths. The central coordinate
is the bit at the measured time. At q = 2 the prefactor specializes
to the one printed in Eq. (3.8).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Definitions Message

variable {p k : ℕ}

/-- An ordered tuple of complete paths, one per site. -/
abbrev Paths (p k : ℕ) := Fin k → Bits p

/-- The computational bit zero carries spin +1. -/
def spin (b : Bool) : ℝ := if b then -1 else 1

/-- Spin products agree with the sign convention of the two-site messages. -/
theorem pair_spin (b c : Bool) : spin b * spin c = sgn b c := by
  cases b <;> cases c <;> simp [spin,sgn]

/-- A product of all spins at one path position. -/
def product (b : Paths p k) (j : Pos p) : ℝ := ∏ u, spin (b u j)

/-- The unscaled part of the phase on a complete hyperedge. -/
def phase (γ : Fin p → ℝ) (b : Paths p k) : ℝ := ∑ j, Gamma γ j * product b j

/-- Phase for an incoming hyperedge with the parent held fixed. -/
def attached (γ : Fin p → ℝ) (a : Bits p) (b : Paths p k) : ℝ :=
  ∑ j, Gamma γ j * (spin (a j) * product b j)

/-- Join the parent and the other paths into one complete hyperedge. -/
theorem phase_cons (γ : Fin p → ℝ) (a : Bits p) (b : Paths p k) :
    phase γ (Fin.cons a b : Paths p (k+1)) = attached γ a b := by
  simp only [phase,attached,product,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

/-- Product of the weighted path entries on distinct sites. -/
def weight (β : Fin p → ℝ) (h : Bits p → ℂ) (b : Paths p k) : ℂ :=
  ∏ u, f β (b u) * h (b u)

/-- The finite-degree recursion for a hypertree with k new child sites
on each incoming hyperedge, Eq. (8.7). -/
def message (k : ℕ) (β γ : Fin p → ℝ) (D : ℕ) : ℕ → Bits p → ℂ
  | 0, _ => 1
  | m+1, a =>
    (∑ b : Paths p k, weight β (message k β γ D m) b *
      (Real.cos (attached γ a b / Real.sqrt D) : ℂ)) ^ D

/-- The coefficient ν with q=k+1 in Eq. (8.8), for the all-negative couplings. -/
def finiteValue (k : ℕ) (β γ : Fin p → ℝ) (D : ℕ) : ℂ :=
  Complex.I * (Real.sqrt ((D:ℝ) / (2 * ((k:ℝ)+1))) : ℂ) *
    ∑ b : Paths p (k+1), (Real.sin (phase γ b / Real.sqrt D) : ℂ) *
      ((product b (middle p) : ℂ) * weight β (message k β γ D p) b)

/-- The matrix exponent in Eq. (8.9), with entrywise k-th powers. -/
def exponent (k : ℕ) (γ : Fin p → ℝ) (C : Pos p → Pos p → ℂ) (a : Bits p) : ℂ :=
  -(1/2:ℂ) * ∑ j, ∑ l, C j l ^ k * (Gamma γ j : ℂ) * (Gamma γ l : ℂ) *
    (sgn (a j) (a l) : ℂ)

/-- The two-position spin moment of a path table, Eq. (8.20). -/
def moment (β : Fin p → ℝ) (h : Bits p → ℂ) (j l : Pos p) : ℂ :=
  ∑ a, f β a * h a * (sgn (a j) (a l) : ℂ)

/-- The degree-independent sequence in Eqs. (8.9) and (8.22). -/
def correlation (k : ℕ) (β γ : Fin p → ℝ) : ℕ → Pos p → Pos p → ℂ
  | 0 => moment β (fun _ => 1)
  | m+1 => moment β (fun a => Complex.exp (exponent k γ (correlation k β γ m) a))

/-- The proposed infinite-degree coefficient in Eq. (8.10). -/
def infiniteValue (k : ℕ) (β γ : Fin p → ℝ) : ℂ :=
  (Complex.I / (Real.sqrt (2 * ((k:ℝ)+1)) : ℂ)) *
    ∑ j, (Gamma γ j : ℂ) * correlation k β γ p (middle p) j ^ (k+1)

/-- Regrouping q independent paths at the same position gives the
q-th power of a single-site sum. No probability interpretation is used. -/
theorem factor_sum {α : Type} [Fintype α] (k : ℕ) (w : α → ℂ) :
    ∑ b : Fin k → α, (∏ i, w (b i)) = (∑ x, w x)^k := by
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    using (Fintype.prod_sum (fun _ : Fin k => w)).symm

/-- In particular an exactly normalized table stays normalized on tuples. -/
theorem weight_sum (k : ℕ) (β : Fin p → ℝ) {h : Bits p → ℂ}
    (hm : ∑ a, f β a * h a = 1) : ∑ b : Paths p k, weight β h b = 1 := by
  rw [show ∑ b : Paths p k, weight β h b = (∑ a, f β a * h a)^k from
    factor_sum k (fun a => f β a * h a),hm,one_pow]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
