/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.WireBasisEquiv

@[expose] public section

/-!
# Exact circuit-state restoration under wire renumbering

Gate action on the zero-idle subspaces is related by the supported
basis equivalence. The original and renumbered circuits have equal
amplitudes on matching basis configurations at every source prefix.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize

/-- Both states have zero-idle support and agree on their supported bases. -/
structure StateMatch {n : ℕ} (table : List WirePair) (src : CompBasis n → ℂ)
    (dst : CompBasis (normalize table).1 → ℂ) : Prop where
  sourceZero : ∀ x, ¬ SourceZero table x → src x = 0
  targetZero : ∀ x, ¬ TargetZero n table x → dst x = 0
  coefficient : ∀ x : {basis : CompBasis n // SourceZero table basis},
    src x.val = dst ((basisEquiv n table) x).val

/-- A finite sum over a supported function restricts to its support subtype. -/
private theorem sum_support {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (f : ι → ℂ) (h : ∀ x, ¬ P x → f x = 0) :
    (∑ x : ι, f x) = ∑ x : Subtype P, f x.val := by
  calc
    _ = ∑ x ∈ (Finset.univ : Finset ι) with P x, f x := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x _ hx
      exact h x (fun hp => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
    _ = _ := by
      rw [← Finset.sum_subtype_eq_sum_filter]
      simp

/-- A matrix preserving an idle wire retains zero support there. -/
private theorem mulVec_idle {n : ℕ} (M : Matrix (CompBasis n) (CompBasis n) ℂ)
    (v : CompBasis n → ℂ) (q : Fin n) (hM : PreservesWire q M)
    (hv : ∀ x, x q ≠ 0 → v x = 0) (x : CompBasis n) (hx : x q ≠ 0) :
    (M *ᵥ v) x = 0 := by
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro y _
  by_cases hy : y q = 0
  · rw [hM x y (fun eq => hx (eq.trans hy)), zero_mul]
  · rw [hv y hy, mul_zero]

/-- Both all-zero input states match before applying any gates. -/
theorem zero_state_match (n : ℕ) (table : List WirePair) :
    StateMatch table (zeroBasis n) (zeroBasis (normalize table).1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have h : x ≠ fun _ => 0 := fun eq => hx (eq.symm ▸ (fun _ _ => rfl))
    simp [zeroBasis, h]
  · intro x hx
    have h : x ≠ fun _ => 0 := fun eq => hx (eq.symm ▸ (fun _ _ => rfl))
    simp [zeroBasis, h]
  · intro x
    change zeroBasis n x.val = zeroBasis _ (normalizeBasis table x.val)
    have f0 : normalizeBasis table (fun _ : Fin n => 0) = fun _ => 0 := by
      funext i
      unfold normalizeBasis
      split <;> rfl
    by_cases hx : x.val = fun _ => 0
    · simp [zeroBasis, hx, f0]
    · have hx' : normalizeBasis table x.val ≠ fun _ => 0 := by
        intro eq
        apply hx
        rw [← restore_norm table x.val x.prop, eq]
        funext q
        unfold restoreBasis
        split <;> rfl
      simp [zeroBasis, hx, hx']

/-- One source gate preserves the complete zero-idle state relation. -/
theorem gate_state_match {n L : ℕ} (gates : GateSeq n) (l : Fin L)
    (src : CompBasis n → ℂ) (dst : CompBasis (normalize (gateKeys L gates)).1 → ℂ)
    (h : StateMatch (gateKeys L gates) src dst) :
    StateMatch (gateKeys L gates) (gateMatrix (gates l) *ᵥ src)
      (gateMatrix (normalizedGate gates l) *ᵥ dst) := by
  classical
  let table := gateKeys L gates
  let g := gates l
  let g' := normalizedGate gates l
  let A := gateMatrix g
  let B := gateMatrix g'
  have hi := (gate_fields gates l).1
  have hj := (gate_fields gates l).2
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have existsIdle : ∃ q : Fin n, q.val.bits ∉ fields table ∧ x q ≠ 0 := by
      by_contra absent
      apply hx
      intro q used
      by_contra nonzero
      exact absent ⟨q, used, nonzero⟩
    obtain ⟨q, hq, nonzero⟩ := existsIdle
    have hqi : q ≠ g.i := fun eq => hq (eq.symm ▸ hi)
    have hqj : q ≠ g.j := fun eq => hq (eq.symm ▸ hj)
    exact mulVec_idle A src q (gate_untouched g q hqi hqj)
      (fun y hy => h.sourceZero y (fun good => hy (good q hq))) x nonzero
  · intro x hx
    have existsIdle : ∃ i : Fin (normalize table).1,
        (∀ (q : Fin n) (hq : q.val.bits ∈ fields table), slot table q.val hq ≠ i) ∧ x i ≠ 0 := by
      by_contra absent
      apply hx
      intro i unused
      by_contra nonzero
      exact absent ⟨i, unused, nonzero⟩
    obtain ⟨i, unused, nonzero⟩ := existsIdle
    have hqi : i ≠ g'.i := (unused g.i hi).symm
    have hqj : i ≠ g'.j := (unused g.j hj).symm
    exact mulVec_idle B dst i (gate_untouched g' i hqi hqj)
      (fun y hy => h.targetZero y (fun good => hy (good i unused))) x nonzero
  · intro x
    let e := basisEquiv n table
    change (A *ᵥ src) x.val = (B *ᵥ dst) (e x).val
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    calc
      (∑ y, A x.val y * src y) =
          ∑ y : {basis : CompBasis n // SourceZero table basis}, A x.val y.val * src y.val :=
        sum_support _ _ (fun y hy => by rw [h.sourceZero y hy, mul_zero])
      _ = ∑ y : {basis : CompBasis n // SourceZero table basis},
          B (e x).val (e y).val * dst (e y).val := by
        apply Finset.sum_congr rfl
        intro y _
        have he := gate_entry_match gates l x.val y.val (e x).val (e y).val
          (norm_matches table x.val x.prop) (norm_matches table y.val y.prop)
        exact congrArg₂ (· * ·) he (h.coefficient y)
      _ = ∑ y : {basis : CompBasis (normalize table).1 // TargetZero n table basis},
          B (e x).val y.val * dst y.val :=
        Equiv.sum_comp e (fun y => B (e x).val y.val * dst y.val)
      _ = ∑ y, B (e x).val y * dst y :=
        (sum_support (TargetZero n table) (fun y => B (e x).val y * dst y)
          (fun y hy => by rw [h.targetZero y hy, mul_zero])).symm

/-- Every available prefix agrees with the original circuit after
fixing the untouched source wires and unused normalized slots to zero. -/
theorem prefixes_match {n L : ℕ} (gates : GateSeq n)
    (normalized : GateSeq (normalize (gateKeys L gates)).1)
    (hnorm : ∀ l : Fin L, normalized l = normalizedGate gates l)
    (t : ℕ) (ht : t ≤ L) :
    StateMatch (gateKeys L gates) (alpha gates t) (alpha normalized t) := by
  let table := gateKeys L gates
  unfold alpha prefixU
  have fold (ls : List (Fin t)) (A : Matrix (CompBasis n) (CompBasis n) ℂ)
      (B : Matrix (CompBasis (normalize table).1) (CompBasis (normalize table).1) ℂ)
      (h : StateMatch table (A *ᵥ zeroBasis n) (B *ᵥ zeroBasis (normalize table).1)) :
      StateMatch table
        ((ls.foldl (fun M i => gateMatrix (gates i) * M) A) *ᵥ zeroBasis n)
        ((ls.foldl (fun M i => gateMatrix (normalized i) * M) B) *ᵥ zeroBasis (normalize table).1) := by
    induction ls generalizing A B with
    | nil => exact h
    | cons i ls ih =>
      apply ih
      let j : Fin L := ⟨i.val, i.isLt.trans_le ht⟩
      change StateMatch table ((gateMatrix (gates j) * A) *ᵥ zeroBasis n)
        ((gateMatrix (normalized j) * B) *ᵥ zeroBasis (normalize table).1)
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hnorm j]
      exact gate_state_match gates j _ _ h
  apply fold
  simpa only [Matrix.one_mulVec] using zero_state_match n table

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize
