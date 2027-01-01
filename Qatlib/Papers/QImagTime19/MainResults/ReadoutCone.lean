/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ReadoutStep

@[expose] public section

/-!
# Summing local errors along the backward light cone

The test of the final region is transported through the actual
unitaries, in reverse order. The accumulated error uses each ideal
state only at its own time. In particular, clustering is never
assumed for an approximate state. The cost counts visits to a site
by the original Hamiltonian terms separately from the support of
the approximating circuit.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.ReadoutCone

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.LatticeSupport
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep
open Qatlib.Papers.QImagTime19.MainResults.BackwardTest
open Qatlib.Papers.QImagTime19.MainResults.LatticeKernel
open Qatlib.Papers.QImagTime19.MainResults.ReadoutStep
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution

variable {N d : ℕ}

/-- Propagate a final test region backwards through a finite prefix
of gates. Disjoint gates cannot enlarge the region. -/
def cone (T : ℕ → Finset (Fin N)) : ℕ → Finset (Fin N) → Finset (Fin N)
  | 0, R => R
  | l+1, R => cone T l (prior (T l) R)

theorem subset_cone (T : ℕ → Finset (Fin N)) (l : ℕ) (R : Finset (Fin N)) :
    R ⊆ cone T l R := by
  induction l generalizing R with
  | zero => exact Finset.Subset.refl _
  | succ t ih => exact (subset_prior _ _).trans (ih _)

/-- Sum of pair weights from the original term to a set of test sites. -/
def interaction (p : Fin N ↪ (Fin d → ℤ)) (C : ℝ) (S R : Finset (Fin N)) : ℝ :=
  ∑ j ∈ R, ∑ i ∈ S, kernel C (manhattan (p j) (p i))

/-- Charge a single pair to a sum over all pairs of sites. -/
theorem charge {i j : Fin N} {S R : Finset (Fin N)} (p : Fin N ↪ (Fin d → ℤ))
    (C : ℝ) (hi : i ∈ S) (hj : j ∈ R) :
    kernel C (manhattan (p j) (p i)) ≤ interaction p C S R := by
  apply le_trans (Finset.single_le_sum (f := fun a => kernel C (manhattan (p j) (p a)))
    (fun _ _ => (Real.exp_pos _).le) hi)
  exact Finset.single_le_sum (f := fun x => ∑ a ∈ S, kernel C (manhattan (p x) (p a)))
    (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hj

/-- The multiplicity of one original site through the specified prefix. -/
def visits (S : ℕ → Finset (Fin N)) (L : ℕ) (i : Fin N) : ℕ :=
  ((Finset.range L).filter fun s => i ∈ S s).card

private theorem one_site (p : Fin N ↪ (Fin d → ℤ)) {C : ℝ} (hC : 0 < C)
    (S : ℕ → Finset (Fin N)) {L b : ℕ} (hb : ∀ i, visits S L i ≤ b) (j : Fin N) :
    (∑ s ∈ Finset.range L, ∑ i ∈ S s, kernel C (manhattan (p j) (p i))) ≤
      b * mass C d := by
  let f (i : Fin N) := kernel C (manhattan (p j) (p i))
  have he (s : ℕ) : ∑ i ∈ S s, f i = ∑ i, if i ∈ S s then f i else 0 := by
    rw [← Finset.sum_filter]
    simp
  calc
    _ = ∑ s ∈ Finset.range L, ∑ i, if i ∈ S s then f i else 0 :=
      Finset.sum_congr rfl fun s _ => he s
    _ = ∑ i, (visits S L i : ℝ) * f i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    _ ≤ ∑ i, (b : ℝ) * f i := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb i)) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (lattice p j hC) (Nat.cast_nonneg _)

/-- Lattice summation depends on local multiplicity, not on a count of
all sites or a continuum replacement of the tail. -/
theorem total (p : Fin N ↪ (Fin d → ℤ)) {C : ℝ} (hC : 0 < C)
    (S : ℕ → Finset (Fin N)) {L b : ℕ} (hb : ∀ i, visits S L i ≤ b) (R : Finset (Fin N)) :
    (∑ s ∈ Finset.range L, interaction p C (S s) R) ≤ R.card * (b * mass C d) := by
  unfold interaction
  rw [Finset.sum_comm]
  simpa using Finset.sum_le_sum (s := R) (fun j _ => one_site p hC S hb j)

variable {m : ℕ} [NeZero m] {p : Fin N ↪ (Fin d → ℤ)}
  {S : Fin m → Finset (Fin N)} {H : Fin m → Matrix (Bits N) (Bits N) ℂ}
  {U : ℕ → Matrix (Bits N) (Bits N) ℂ} {ψ : State (Bits N)} {C τ v : ℝ}

/-- Gate neighborhoods in chronological order. -/
def gates (p : Fin N ↪ (Fin d → ℤ)) (S : Fin m → Finset (Fin N)) (v : ℝ) (s : ℕ) :=
  neighborhood p (S (index m s)) v

/-- Telescoping for the true final expectation. Only the pulled-back
test depends on the suffix of the circuit. -/
theorem telescope (hC : 0 < C) (hψ : ‖ψ‖ = 1)
    (hs : ∀ i, Supported (S i) (H i)) (hne : ∀ i, (S i).Nonempty)
    (hH : ∀ i, ‖H i‖ ≤ 1) (ht : |τ| ≤ 1 / 2) (hv : 0 ≤ v)
    {L : ℕ} (hc : ∀ s < L, Clustering p C (trotterSeq H τ ψ s))
    (hu : ∀ s < L, LocalUnitary (splitSites (gates p S v s)) (U s) ∧
      U s ∈ Matrix.unitaryGroup (Bits N) ℂ ∧
      ‖trotterSeq H τ ψ (s+1) - act (U s) (trotterSeq H τ ψ s)‖ ≤
        2 * Real.sqrt 2 * Real.exp (-v / (2 * C)))
    {R : Finset (Fin N)} (hR : R.Nonempty) {A : Matrix (Bits N) (Bits N) ℂ}
    (ha : Supported R A) (hh : A.IsHermitian) (hn : ‖A‖ ≤ 1) :
    ‖inner ℂ (trotterSeq H τ ψ L) (act A (trotterSeq H τ ψ L)) -
      inner ℂ (qiteSeq U ψ L) (act A (qiteSeq U ψ L))‖ ≤
      factor C v * ∑ s ∈ Finset.range L,
        interaction p C (S (index m s)) (cone (gates p S v) L R) := by
  induction L generalizing R A with
  | zero => simp [trotterSeq, qiteSeq]
  | succ l ih =>
    obtain ⟨hl,hU,he⟩ := hu l (Nat.lt_succ_self _)
    have hx := trotterSeq_norm_eq_one H τ hψ l
    obtain ⟨i,hi,j,hj,hij⟩ := pair hC hx (hc l (Nat.lt_succ_self _))
      (hs (index m l)) (hH _) ht hv hl he ha hh hn (hne _) hR
    obtain ⟨h₁,h₂⟩ := contraction hh hn hU
    have hp := ih (fun s h => hc s (by omega)) (fun s h => hu s (by omega))
      (hR.mono (subset_prior _ _)) (supported ha hl) h₁ h₂
    have hj' := subset_cone (gates p S v) (l+1) R hj
    rw [qiteSeq, Finset.sum_range_succ, mul_add, add_comm (factor C v * _) (factor C v * _)]
    let x := act (U l) (trotterSeq H τ ψ l)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (inner ℂ x (act A x)) _).trans
      (add_le_add (hij.trans (mul_le_mul_of_nonneg_left (charge p C hi hj')
        (factor_pos _ _).le)) ?_)
    dsimp only [x]
    rw [pull, pull]
    exact hp

end Qatlib.Papers.QImagTime19.MainResults.ReadoutCone
