/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.FittedProgram
public import Qatlib.Papers.QImagTime19.MainResults.Resource.GrowthClass
public import Qatlib.Papers.QImagTime19.MainResults.Resource.KnownCost

@[expose] public section

/-!
# The cost envelope after acquiring the ideal moments

Equation (36) of arXiv:1901.07653v3 gives a domain-size envelope.
Acquiring the input data by ordered contraction introduces an additional
factor. The explicit dependence on spatial cut width and time load
is important when either grows with the system size.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Matrix Resource LocalSupport LocalFilter LatticeSupport FinalSupport
open LatticeEvolution (index radius)
open LocalSolver ComputedTrajectory DenseElimination
open Qatlib.Foundations.PureStateMath (HamiltonianEvolution)
open scoped Matrix.Norms.L2Operator

variable {N m n d k L q r w : ℕ} [NeZero m] {S : Fin m → Finset (Fin N)}
  (h : ∀ j, (S j).Nonempty) (a : Fin N → State Bool) (A : Filters S)
  (τ : ℝ) (rule : FitRule) (T : ℕ → Finset (Fin N))

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open CorrelationStep ComputedCircuit Sequence

open GlobalCost

/-- The additional coefficient depends exponentially on the product
of a cut-width parameter and the time load of a single site. -/
def overhead (w r : ℕ) : ℕ := 2 * evaluationWork 1 w r + 161

/-- A local table contraction followed by fitting and compilation. -/
theorem readout_plus (N w r q : ℕ) :
    readoutWork N w r q + 150 * 64^q ≤ ((N+1) * overhead w r) * 64^q := by
  let E := evaluationWork N w r
  have h₁ : 1 ≤ (64:ℕ) ^ q := Nat.one_le_pow _ _ (by decide)
  have h₂ : (4:ℕ)^q ≤ 64^q := Nat.pow_le_pow_left (by decide) q
  have he : E = N * evaluationWork 1 w r := by simp [E, evaluationWork, work]
  change E + 4^q * (E+11) + 150 * 64^q ≤ _
  calc
    _ ≤ E * 64^q + 64^q * (E+11) + 150 * 64^q := by
      refine Nat.add_le_add_right (Nat.add_le_add ?_ (Nat.mul_le_mul_right _ h₂)) _
      simpa using Nat.mul_le_mul_left E h₁
    _ = (2*E + 161) * 64^q := by ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      rw [he, overhead]
      ring_nf
      omega

omit [NeZero m] in
/-- The enlarged envelope for an actual expenditure bounded by the
sum of the newly computed data and native execution charges. -/
theorem envelope {C ε : ℝ} {t : ℕ} (hC : 0 < C) (hε : 0 < ε)
    (hn : 0 < n) (hm : 0 < m)
    (ht : t ≤ (n*m) * (readoutWork N w (n*r) (sites N k d n m C ε) +
      150 * 64 ^ sites N k d n m C ε)) :
    (t : ℝ) ≤ ((N:ℝ)+1) * overhead w (n*r) * curve (exponent C ε k d) d (n*m) := by
  have h := ht.trans (Nat.mul_le_mul_left _ (readout_plus _ _ _ _))
  refine (Nat.cast_le.mpr h).trans ?_
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
    GlobalCost.envelope N k d ((N+1) * overhead w (n*r)) hC hε hn hm

/-- The envelope applies to the very pulse sequence fitted from the
input. It keeps the prefactor visible in arbitrary spatial dimensions. -/
theorem fitted_envelope {p : Fin N ↪ (Fin d → ℤ)} {C β ε : ℝ} (i : Fin N)
    (ha : ∀ j, ‖a j‖ = 1) (hh : ∀ j, (A j).IsHermitian) (hnorm : ∀ j, ‖A j‖ ≤ 1)
    (hw : Width S w) (hr : LayerColoring.Incidence S r) (hk : ∀ j, (S j).card ≤ k)
    (hC : 0 < C) (hn : 0 < n) (hβ : 0 ≤ β) (ht : 2*β ≤ n) (hε : 0 < ε)
    (hc : ∀ t < n*m, Clustering p C (trotterSeq (embedded A) (β/n) (tensor a) t))
    (hfit : 2 * m * β^2 * rule.rate (2^sites N k d n m C (ε/2)) ≤ n * ε) :
    let T := regions p S (radius C n m (ε/2))
    let U := pulse h a A (β/n) rule T
    (charged h a A (β/n) rule T i (n*m) U : ℝ) ≤
      ((N:ℝ)+1) * overhead w (n*r) * curve (exponent C (ε/2) k d) d (n*m) :=
  envelope (N := N) (r := r) (w := w) (k := k) (d := d) hC (half_pos hε) hn (Nat.pos_of_neZero _)
    (fitted_program h a A rule i ha hh hnorm hw hr hk hC hn hβ ht hε hc hfit).2.2.2.2.1

include h in
/-- On a chain with at most r terms at a site, the envelope has a concrete
polynomial bound in N for fixed sweep count, range, incidence, correlation
length, term size and tolerance. -/
theorem chain_polynomial (C ε : ℝ) (hn : 0 < n) (hr : LayerColoring.Incidence S r)
    (k w : ℕ) :
    let b := exponent C ε k 1
    ((N:ℝ)+1) * overhead w (n*r) * curve b 1 (n*m) ≤
      ((overhead w (n*r) : ℝ) * Real.exp b * ((n*r : ℕ) : ℝ)^(⌈b⌉₊+1)) *
        ((N:ℝ)+1)^(⌈b⌉₊+2) := by
  intro b
  have hm := Resource.KnownCost.term_count h hr
  have hle : ((n*m : ℕ) : ℝ) ≤ ((n*r : ℕ) : ℝ) * ((N:ℝ)+1) := by
    exact_mod_cast (show n*m ≤ n*r*(N+1) from (Nat.mul_le_mul_left n hm).trans
      (by rw [mul_comm N, ← mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)))
  have hu := GrowthClass.line b (Nat.mul_pos hn (Nat.pos_of_neZero m))
  refine (mul_le_mul_of_nonneg_left hu (by positivity :
    0 ≤ ((N:ℝ)+1) * overhead w (n*r))).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hle (⌈b⌉₊+1)) (Real.exp_pos b).le)
    (by positivity : 0 ≤ ((N:ℝ)+1) * overhead w (n*r))).trans_eq ?_
  rw [mul_pow, pow_succ _ (⌈b⌉₊ + 1)]
  ring

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
