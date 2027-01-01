/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.BoundedGenerator
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.Feedback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Running a QITE trajectory with the bounded generators

For Eq. (35) of arXiv:1901.07653v3, the exponential pulses reproduce
the selected gate on each input used to design it. This permits
substitution in both the estimate obtained from ideal Trotter inputs
and the exact feedback recursion. When the domain grows, the explicit
constant may grow with it. No gate synthesis or identification of the
generator with a solution of a linear system is assumed here.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open scoped ComplexOrder
open LatticeSupport CorrelationStep
open LatticeEvolution (index radius propagate)

variable {N d m n : ℕ}

/-- Physical exponentials on the specified domains. Each matrix in
the generator table acts on the local Hilbert space only. -/
def pulses (T : ℕ → Finset (Fin N)) (n : ℕ) (A : Table T) : ℕ → Matrix (Bits N) (Bits N) ℂ :=
  fun s => lift (splitSites (T s)) (pulse n (A s))

/-- On the pure state supplying the true marginal, the exponential
pulse produces exactly the output of the original gate. -/
theorem pulse_action (T : Finset (Fin N)) (H : Matrix (T → Bool) (T → Bool) ℂ)
    (β : ℝ) (hn : 0 < n) (ψ : State (Bits N)) :
    let ρ := marginal T ψ
    act (lift (splitSites T) (pulse n (generator H β n ρ))) ψ =
      act (update T H (β/n) ρ) ψ := by
  intro ρ
  apply act_eq_of_density (splitSites T) ψ
  rw [domain_density]
  exact (generator_action H β hn ρ).2

/-- Under exact feedback the entire recursive state history is
unchanged when the specified exponential pulses replace the gates.
The inputs in this formula are the actual visited states. -/
theorem pulse_feedback (T : ℕ → Finset (Fin N)) (H : Table T) (β : ℝ)
    (hn : 0 < n) (ψ : State (Bits N)) :
    let Φ := feedback T H (β / n) ψ (fun _ X => X)
    let A : Table T := fun s => generator (H s) β n (readouts T Φ s)
    Φ = qiteSeq (pulses T n A) ψ := by
  intro Φ A
  funext s
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [qiteSeq, ← ih]
    exact (pulse_action (T s) (H s) β hn (Φ s)).symm

variable [NeZero m]
    {p : Fin N ↪ (Fin d → ℤ)} {S : Fin m → Finset (Fin N)}
    {H : Fin m → Matrix (Bits N) (Bits N) ℂ} {ψ : State (Bits N)} {C β ε : ℝ}

/-- The same pulses provide the bounded Hermitian generators, explicit
Taylor errors, qubit counts and final state accuracy. The input table
comes from the ideal Trotter trajectory, while the pulses run on their
own approximate states. The constant uses the true local dimension
`2 ^ (T s).card`, with no smallest-eigenvalue parameter. -/
theorem pulse_trajectory {k : ℕ}
    (hs : ∀ i, Supported (S i) (H i)) (hk : ∀ i, (S i).card ≤ k)
    (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1)
    (hC : 0 < C) (hn : 0 < n) (hβ : 0 ≤ β) (ht : 2 * β ≤ n) (hε : 0 < ε)
    (hc : ∀ s < n * m, Clustering p C (trotterSeq H (β/n) ψ s)) :
    let v := radius C n m ε
    let T := regions p S v
    let Φ := trotterSeq H (β/n) ψ
    let A : Table T := fun s => generator (terms T H s) β n (readouts T Φ s)
    let U := pulses T n A
    (∀ s < n*m,
      let K := Real.pi * Real.sqrt (2 * (2:ℝ) ^ (T s).card) * β
      (A s).IsHermitian ∧ ‖A s‖ ≤ K ∧
      ‖pulse n (A s) - (1 + (Complex.I / n) • A s)‖ ≤
        Real.exp (K / n) * (K / n)^2 / 2 ∧
      LocalUnitary (splitSites (T s)) (U s) ∧ U s ∈ Matrix.unitaryGroup (Bits N) ℂ ∧
      ActsOnAtMost (min N (k * (2 * ⌊v⌋₊ + 1) ^ d)) (U s)) ∧
    ‖Φ (n*m) - qiteSeq U ψ (n*m)‖ ≤ ε := by
  intro v T Φ A U
  have ht' : |β / (n:ℝ)| ≤ 1/2 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity : (0:ℝ) < n)]
    linarith
  have hv : 0 ≤ v := le_max_left _ _
  have hu (s : ℕ) : LocalUnitary (splitSites (T s)) (U s) ∧
      U s ∈ Matrix.unitaryGroup (Bits N) ℂ := by
    have h := (generator_action (terms T H s) β hn (readouts T Φ s)).1
    exact ⟨⟨_, h, rfl⟩, lift_unitary _ h⟩
  refine ⟨?_, ?_⟩
  · intro s _ K
    have ha : ‖terms T H s‖ ≤ 1 :=
      (block_norm (splitSites (T s)) (fun _ => false) (H (index m s))).trans (hH _)
    have hr : (readouts T Φ s).PosSemidef := by
      rw [readouts, ← domain_density]
      exact Matrix.posSemidef_self_mul_conjTranspose _
    have hK : Real.pi * Real.sqrt (2 * Fintype.card (T s → Bool)) * β = K := by
      simp [K]
    obtain ⟨herm, bound, -, -, tail⟩ := bounded_generator ha hr hβ hn ht
    rw [hK] at bound tail
    have hb : (T s).card ≤ min N (k * (2 * ⌊v⌋₊ + 1)^d) := by
      refine le_min ?_ ((neighborhood_card _ _ _).trans (Nat.mul_le_mul_right _ (hk _)))
      simpa using Finset.card_le_univ (T s)
    exact ⟨herm, bound, tail, (hu s).1, (hu s).2, sites_budget (T s) (hu s).1 hb⟩
  · have he := (trajectory (n*m) hs hH hψ ht' hv hc).1
    refine accumulated_error_le (n*m) _ _ (Ψ := qiteSeq U ψ) (Φ := Φ) rfl ?_
      (LatticeEvolution.budget hC hn hε)
    intro s hsl
    rw [qiteSeq]
    refine propagate (hu s).2 _ ?_
    have heq : act (U s) (Φ s) =
        act (gates T (terms T H) (β/n) (readouts T Φ) s) (Φ s) :=
      pulse_action (T s) (terms T H s) β hn (Φ s)
    rw [heq]
    exact (he s hsl).2.2

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
