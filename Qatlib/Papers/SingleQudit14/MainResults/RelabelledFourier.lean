/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SingleQudit14.MainResults.PermutationSigns

@[expose] public section

/-!
# Input and output orders in a cyclic permutation test

The second ququart example on page 4 of arXiv:1403.5861v3 requires specifying
which order is used for the oracle's inputs. A change of both bases and a
change of the output list alone give different queries.

For known input order `p` and output order `q`, the Fourier pair is `P F`
and `(Q F)†`. If `p = q` this is a change of basis. For a one-line list
of the images in the original domain order one should instead take `p = 1`.
-/

set_option autoImplicit false

namespace Qatlib.Papers.SingleQudit14.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QuditTeleport.TeleportCore
open scoped Matrix

variable {d : ℕ} [NeZero d]

/-- The known input and output orders are included in the two fixed gates. -/
noncomputable def orderedTest (p q : Equiv.Perm (ZMod d)) : Circuit (ZMod d) :=
  [.gate (permMatrix p * zmodQFTGate), .query, .gate (permMatrix q * zmodQFTGate)ᴴ]

/-- Both fixed gates are unitary and the word still uses one forward query. -/
theorem ordered_test_cost (p q : Equiv.Perm (ZMod d)) :
    IsUnitaryCircuit (orderedTest p q) ∧ QueryCount (orderedTest p q) = 1 ∧
      GateCount (orderedTest p q) = 2 := by
  have h (r : Equiv.Perm (ZMod d)) :
      permMatrix r * zmodQFTGate ∈ Matrix.unitaryGroup (ZMod d) ℂ :=
    Submonoid.mul_mem _ (qudit_equiv_perm_unitary r) (zmodQFTGate_unitary (NeZero.pos d))
  refine ⟨?_, rfl, rfl⟩
  rw [orderedTest, isUnitaryCircuit_gate, isUnitaryCircuit_query, isUnitaryCircuit_gate]
  exact ⟨h p, conjTranspose_mem_unitaryGroup (h q), isUnitaryCircuit_nil⟩

/-- A simultaneous relabelling of the oracle and the fixed gates preserves
the entire output state, for any input and any permutation. -/
theorem ordered_test_run (p q f : Equiv.Perm (ZMod d)) (v : QState (ZMod d)) :
    Run (permMatrix (q * f * p⁻¹)) (orderedTest p q) v =
      Run (permMatrix f) (orientationCircuit d) v := by
  have hquery (u : QState (ZMod d)) :
      ApplyGate (permMatrix (q * f * p⁻¹)) (ApplyGate (permMatrix p) u) =
        ApplyGate (permMatrix q) (ApplyGate (permMatrix f) u) := by
    funext x
    simp only [qudit_perm_apply, ← Equiv.Perm.inv_def, mul_inv_rev, inv_inv,
      Equiv.Perm.mul_apply]
    simp
  have hq : (permMatrix q)ᴴ * permMatrix q = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (qudit_equiv_perm_unitary q)
  change ApplyGate (permMatrix q * zmodQFTGate)ᴴ
    (ApplyGate (permMatrix (q * f * p⁻¹)) (ApplyGate (permMatrix p * zmodQFTGate) v)) = _
  rw [Matrix.conjTranspose_mul, applyGate_mul, applyGate_mul, hquery, ← applyGate_mul
    (permMatrix q)ᴴ, hq, applyGate_one]
  rfl

/-- One-line orientation tests on relabelled outputs use the ordinary initial
Fourier column. Both families then have the original deterministic readout. -/
theorem reordered_outputs (q f : Equiv.Perm (ZMod d)) (i : ZMod d) :
    let ψ := Run (permMatrix (q * f)) (orderedTest 1 q) (Ket 1)
    (IsPositiveCyclic f → BornProb ψ i = if i = 1 then 1 else 0) ∧
    (IsNegativeCyclic f → BornProb ψ i = if i = -1 then 1 else 0) := by
  have h := ordered_test_run 1 q f (Ket 1)
  rw [inv_one, mul_one] at h
  dsimp only
  rw [h]
  exact orientation_readout f 1 i

/-- Three possible output orders for ququarts. The second is the sequence
`(1,3,2,4)` in the one-based notation of the paper. -/
def ququartOrder (b : Fin 3) : Equiv.Perm (ZMod 4) :=
  if b = 0 then 1 else if b = 1 then Equiv.swap 1 2 else Equiv.swap 2 3

/-- An input to one of the three separate promised tests. -/
def ququartList (a : Fin 3 × Bool × ZMod 4) : Equiv.Perm (ZMod 4) :=
  ququartOrder a.1 * cyclicInput a.2

private theorem orders_disjoint (b c : Fin 3) (h : b ≠ c)
    (u v : Bool × ZMod 4) : ququartList (b, u) ≠ ququartList (c, v) := by
  have different : ∀ i j : Fin 3, i ≠ j → ∀ k : Bool × ZMod 4,
      ¬ (∀ x : ZMod 4, ququartOrder i x = ququartList (j, k) x) := by decide
  intro he
  have hmul : ∃ z : Bool × ZMod 4, cyclicInput z = cyclicInput v * (cyclicInput u)⁻¹ := by
    obtain ⟨r, a⟩ := u
    obtain ⟨s, t⟩ := v
    cases r <;> cases s
    · refine ⟨(true, t - a), ?_⟩
      ext x
      change x + (t - a) = t - (a - x)
      abel
    · refine ⟨(false, a + t), ?_⟩
      ext x
      change a + t - x = a - x + t
      abel
    · refine ⟨(false, t + a), ?_⟩
      ext x
      change t + a - x = t - (x - a)
      abel
    · refine ⟨(true, t - a), ?_⟩
      ext x
      change x + (t - a) = x - a + t
      abel
  obtain ⟨z, hz⟩ := hmul
  apply different b c h z
  have heq : ququartOrder b = ququartList (c, z) := by
    change ququartOrder b * cyclicInput u = ququartOrder c * cyclicInput v at he
    change ququartOrder b = ququartOrder c * cyclicInput z
    rw [hz, ← mul_assoc, ← he, mul_inv_cancel_right]
  exact DFunLike.congr_fun heq

/-- Three disjoint families of eight cover all twenty-four permutations. The
family is supplied to the test in advance. This is not a parity test on `S₄`. -/
theorem ququart_three_families : Function.Bijective ququartList := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨b,u⟩ ⟨c,v⟩ h
    by_cases he : b = c
    · subst c
      exact Prod.ext rfl (cyclic_inputs_distinct (by decide : 3 ≤ 4)
        (mul_left_cancel (show ququartOrder b * cyclicInput u =
          ququartOrder b * cyclicInput v from h)))
    · exact (orders_disjoint b c he u v h).elim
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      ZMod.card, Fintype.card_perm, ZMod.card]
    decide

end Qatlib.Papers.SingleQudit14.MainResults
