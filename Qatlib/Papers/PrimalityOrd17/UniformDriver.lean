/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.PrimalityOrd17.MainResults.ScreenedRetries

/-! # Uniformly sampled, screened order-finding trials

Algorithm 1 of arXiv:1711.02616v1 draws from 2 through N−1 before performing
the gcd and half-power screens. The order-finding instruction is interpreted
as an ideal exact-order black box on units.
-/

@[expose] public section

namespace Qatlib.Papers.PrimalityOrd17.UniformDriver

open Qatlib.Papers.PrimalityOrd17.MainResults.ScreenedRetries
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass independent)

noncomputable section

/-- Relabel the uniform seed space bijectively by the admissible candidate integers. -/
def candidateEquiv (N : ℕ) : Fin (N - 2) ≃ {a : ℕ // 1 < a ∧ a < N} where
  toFun i := ⟨i.val + 2, by have := i.isLt; omega⟩
  invFun a := ⟨a.val - 2, by have := a.property; omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv a := Subtype.ext (by have := a.property; dsimp; omega)

/-- Draw one of the N−2 candidates with equal probability. -/
def seedLaw {N : ℕ} (hN : 3 ≤ N) : FinDist (Fin (N - 2)) where
  prob _ := ((N - 2 : ℕ) : ℝ)⁻¹
  nonneg _ := by positivity
  sum_one := by
    have h : (N - 2 : ℕ) ≠ 0 := by omega
    simp [nsmul_eq_mul, h]

/-- On a unit, the ideal order-finding instruction returns its multiplicative order. -/
def orderReply (N a : ℕ) : Option ℕ :=
  if h : a.Coprime N then some (orderOf (ZMod.unitOfCoprime a h)) else none

/-- The exact order black box satisfies the contract of the screened controller. -/
theorem exact_reply_verified (N : ℕ) : VerifiedFullOrder N (orderReply N) := by
  intro a ha hr
  unfold orderReply at hr
  rw [dite_eq_left ha] at hr
  exact Option.some.inj hr

/-- Interpret k uniform independent seeds through the candidate sampler and execute
only the order calls reached by the controller. -/
def execute {N k : ℕ} (seeds : Fin k → Fin (N - 2)) : Option Witness × ℕ :=
  run N (orderReply N) (List.ofFn fun i => (candidateEquiv N (seeds i)).val)

/-- A certificate returned on an odd input is valid for every tape of uniform seeds. -/
theorem sampled_witness_sound {N k : ℕ} (hN : 3 ≤ N) (ho : Odd N)
    (seeds : Fin k → Fin (N - 2)) {w : Witness} (hw : (execute seeds).1 = some w) :
    w.Valid N := by
  apply run_sound hN ho _ (exact_reply_verified N) _ _ hw
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact (candidateEquiv N (seeds i)).property

open scoped Classical in
/-- For the actual uniform sampler, the probability that a bounded run returns no
certificate is exactly the kth power of the fraction of single-trial retry seeds. -/
theorem uniform_retry_probability {N : ℕ} (hN : 3 ≤ N) (k : ℕ) :
    eventMass (independent (fun _ : Fin k => seedLaw hN))
        (fun seeds => (execute (N := N) seeds).1 = none) =
      ((Finset.univ.filter (fun i : Fin (N - 2) =>
          (trial N (orderReply N) (candidateEquiv N i).val).1 = none)).card : ℝ) ^ k /
        ((N - 2 : ℕ) : ℝ) ^ k := by
  classical
  unfold execute
  rw [independent_exhaustion_mass N k (orderReply N) (fun i : Fin (N - 2) =>
    (candidateEquiv N i).val) (seedLaw hN), ← div_pow]
  congr 1
  simp [eventMass, seedLaw, nsmul_eq_mul, div_eq_mul_inv]

end
end Qatlib.Papers.PrimalityOrd17.UniformDriver
