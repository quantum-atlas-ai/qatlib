/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.PackingProof
public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.PathNormalization
public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.PauliWires
public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.CycleLayout

@[expose] public section

/-!
# Local moments from input data for every ordered prefix

For arXiv:1901.07653v3, Eqs. (23), (28) and (36), compute each
Pauli expectation from single-site input amplitudes and local filter
entries. The denominator is computed once per requested region. No
trajectory state or local tomography table is an input.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Finset Matrix LocalSupport LocalFilter LatticeSupport
open LatticeEvolution (index)
open scoped Matrix.Norms.L2Operator

variable {N L m n w r : ℕ} [NeZero m] {S : Fin m → Finset (Fin N)}

open Resource.DenseElimination Resource.PauliTable
open LayerColoring (Incidence)

variable (h : ∀ a, (S a).Nonempty) (u : Fin N → Bool → ℂ) (F : Filters S)

/-- The repeated local filter table, in the original order. -/
def factors (F : Filters S) (L : ℕ) : Filters (schedule S L) :=
  fun j => F (index m j.val)

/-- Contract one unnormalized word over the first L physical filters. -/
def numerator (L : ℕ) (O : Fin N → Matrix Bool Bool ℂ) : Run ℂ :=
  evaluate (S := schedule S L) (fun j => h (index m j.val)) u O (factors F L)

/-- Compute the normalization once, then normalize every requested
Pauli expectation. Eleven real operations suffice for complex division. -/
def readout (L : ℕ) (T : Finset (Fin N)) : Run (Label T → ℂ) :=
  (numerator h u F L (fun _ => 1)).bind fun z =>
    tabulate fun b => (numerator h u F L (letters T b)).bind fun v => ⟨v / z,11⟩

/-- Real arithmetic bound for one output table. q is the number of
observed sites, w the cut width, and r the total visits per site. -/
def readoutWork (N w r q : ℕ) : ℕ :=
  evaluationWork N w r + 4 ^ q * (evaluationWork N w r + 11)

/-- Every Pauli table on at most q output sites, even if disconnected,
has the same count bound. No commuting assumption is used. -/
theorem readout_work (hw : Width S w) (hr : Incidence S r) (hL : L ≤ n*m)
    (T : Finset (Fin N)) {q : ℕ} (hq : T.card ≤ q) :
    (readout h u F L T).work ≤ readoutWork N w (n*r) q := by
  have hn (O : Fin N → Matrix Bool Bool ℂ) :
      (numerator h u F L O).work ≤ evaluationWork N w (n*r) :=
    (evaluate_spec _ _ _ _ (schedule_width hw L) (schedule_load hr hL)).2
  simp only [readout, Run.bind, tabulate, readoutWork]
  refine Nat.add_le_add (hn _) ?_
  refine (sum_le_sum fun i _ => Nat.add_le_add_right (hn (letters T i)) 11).trans ?_
  rw [sum_const, card_univ, smul_eq_mul, entries]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hq)

variable {u F} {H : Fin m → Matrix (Bits N) (Bits N) ℂ}
    {ψ : State (Bits N)} {τ : ℝ}

/-- Matching the supplied local filters with the Hamiltonian terms
identifies the computed scalar with the exact doubled path sum. -/
theorem numerator_value
    (hF : ∀ j, FilterScale.filterOp (H j) τ = lift (splitSites (S j)) (F j))
    (hu : amp ψ = productInput u) (L : ℕ) (O : Fin N → Matrix Bool Bool ℂ) :
    (numerator h u F L O).value = pairSum (sequence H τ) (amp ψ) L (observable O) := by
  rw [hu]
  exact evaluate_value _ (fun j => hF (index m j.val)) _ _ _

/-- The routine returns the measured moments of the normalized ideal
state, with no input hypothesis providing any of those moments. -/
theorem readout_value
    (hF : ∀ j, FilterScale.filterOp (H j) τ = lift (splitSites (S j)) (F j))
    (hu : amp ψ = productInput u) (hψ : ‖ψ‖ = 1) (L : ℕ) (T : Finset (Fin N)) :
    (readout h u F L T).value = moments T (marginal T (trotterSeq H τ ψ L)) := by
  funext b
  change (numerator h u F L (letters T b)).value /
    (numerator h u F L (fun _ => 1)).value = _
  rw [numerator_value h hF hu, numerator_value h hF hu, observable_one,
    observable_letters, on_state]
  exact (normalized_readout H τ hψ L _).2

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
