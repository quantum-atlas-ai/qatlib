/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.QuerySimulation.OracleSignedPaths
public import Mathlib.Data.List.OfFn

/-!
# Conditional Born acceptance as a fixed-denominator count on compact path data

[AaronsonAmbainis2014], Theorem 24. The formula guesses two Hadamard tapes and two
oracle-reply tapes. Its integer summand checks the accepting output bit and the final
register collision, multiplies the path signs, and counts auxiliary strings satisfying the
common-oracle transcript. Its denominator depends on the circuit length and Hadamard count.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace Qatlib.Papers.Influence26.OracleCompletion.SignedPaths

open Finset
open Qatlib.Papers.Influence26.OracleCompletion.PathTranscript
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
variable {m l : ℕ}

/-- Every fixed Hadamard branch reads one answer bit per oracle gate. -/
def qcount : List (PathGate m l) → ℕ
  | [] => 0
  | .oracle _ _::gs => qcount gs+1
  | _::gs => qcount gs

/-- The native compiled word charges exactly the number of sparse reply bits. -/
theorem compiled_queries (gs : List (PathGate m l)) : QueryCount (gs.map instruction)=qcount gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases g <;> simp [instruction,qcount,ih]

/-- Replaying the answers observed in a path reproduces that entire run. -/
private theorem replay_observed {A R : Type} (O : A→Bool) (p : Dialogue A R) :
    replay ((run O p).2.map Prod.snd) p=run O p := by
  induction p with
  | done r => rfl
  | ask i k ih => simp only [run,replay,List.map_cons,List.headD_cons,List.tail_cons,ih]

/-- Sparse path replay consumes all the guessed reply bits when the tape has the exact length. -/
private theorem recorded_replies (gs : List (PathGate m l)) (r : Reg m)
    (π bs : List Bool) (neg : Bool) (hb : bs.length=qcount gs) :
    ((replay bs (gatePath gs r π neg)).2.map Prod.snd)=bs := by
  induction gs generalizing r π bs neg with
  | nil =>
    have hz : bs=[] := List.length_eq_zero_iff.mp hb
    subst bs
    rfl
  | cons g gs ih =>
    cases g with
    | hadamard i => exact ih _ _ _ _ hb
    | controlled cs i => exact ih _ _ _ _ hb
    | oracle ws i =>
      cases bs with
      | nil => simp [qcount] at hb
      | cons b bs =>
        have h : bs.length=qcount gs := by simpa [qcount] using hb
        simp only [gatePath,replay,List.headD_cons,List.tail_cons,List.map_cons]
        exact congrArg (List.cons b) (ih _ _ _ _ h)

/-- The true sparse trace has the exact number of gate queries on every execution. -/
private theorem observed_length (gs : List (PathGate m l)) (r : Reg m)
    (π : List Bool) (neg : Bool) (O : Reg l→Bool) :
    (run O (gatePath gs r π neg)).2.length=qcount gs := by
  induction gs generalizing r π neg with
  | nil => rfl
  | cons g gs ih => cases g <;> simp [gatePath,run,qcount,ih]

/-- On a fixed table there is exactly one consistent guessed reply string of the correct
length, including for paths that revisit earlier addresses. -/
theorem unique_reply_tape (gs : List (PathGate m l)) (r : Reg m)
    (π : List Bool) (O : Reg l→Bool) :
    ∃! u : Fin (qcount gs)→Bool, run O (gatePath gs r π false)=
      replay (List.ofFn u) (gatePath gs r π false) := by
  let p := gatePath gs r π false
  let bs := (run O p).2.map Prod.snd
  have hlen : bs.length=qcount gs := by
    simpa only [bs,List.length_map] using observed_length gs r π false O
  have ofLen {k : ℕ} (v : List Bool) (hv : v.length=k) :
      ∃ t : Fin k→Bool, List.ofFn t=v := by
    subst k
    exact ⟨v.get,List.ofFn_get v⟩
  obtain ⟨u,hu⟩ := ofLen bs hlen
  refine ⟨u,?_,?_⟩
  · change run O p=replay (List.ofFn u) p
    rw [hu]
    exact (replay_observed O p).symm
  · intro v hv
    apply List.ofFn_injective
    rw [hu]
    have mapped := congrArg (fun z : (Reg m×Bool)×List (Reg l×Bool) => z.2.map Prod.snd) hv
    exact (recorded_replies gs r π (List.ofFn v) false (by simp)).symm.trans mapped.symm

/-- The sign product, checked on the actual final registers of the guessed paths. -/
def outcomeScore (readout : Reg m→Bool) (a b : Reg m×Bool) : ℤ :=
  if a.1=b.1 ∧ readout a.1=true then sign a.2*sign b.2 else 0

/-- Uniform completion of the unknown oracle cells after the sparse restriction. -/
def fill (fixed : List (Reg l×Bool)) (X : Reg l→Bool) : Reg l→Bool :=
  fun a => resolved fixed a (X a)

/-- The exact rational mean of a finite counting observable. -/
def rationalAverage {X : Type} [Fintype X] (f : X→ℚ) : ℚ := (∑ x, f x)/(Fintype.card X:ℚ)

/-- Linearity of a finite uniform counting average for a finite family. -/
private theorem avg_sum {X J : Type} [Fintype X] [Fintype J] (f : J→X→ℚ) :
    rationalAverage (fun x => ∑ j, f j x)=∑ j, rationalAverage (f j) := by
  unfold rationalAverage
  rw [sum_comm,sum_div]

/-- The sparse multiplicity for a fixed set of four tapes, including their interference sign. -/
def guessedNumerator (gs : List (PathGate m l)) (r : Reg m) (readout : Reg m→Bool)
    (fixed : List (Reg l×Bool)) (π ρ a b : List Bool) : ℤ :=
  let u := replay a (gatePath gs r π false)
  let v := replay b (gatePath gs r ρ false)
  outcomeScore readout u.1 v.1 * (multiplicity (2*gs.length) fixed (u.2++v.2):ℤ)

/-- Each guessed-tape event has a constant accepting sign, weighted by its exact common-table
probability. -/
private theorem avg_guess (gs : List (PathGate m l)) (r : Reg m) (i : Reg m→Bool)
    (fixed : List (Reg l×Bool)) (π ρ a b : List Bool) :
    let p := gatePath gs r π false
    let q := gatePath gs r ρ false
    let u := replay a p
    let v := replay b q
    rationalAverage (fun X => if run (fill fixed X) p=u ∧ run (fill fixed X) q=v
      then (outcomeScore i u.1 v.1:ℚ) else 0) =
      (guessedNumerator gs r i fixed π ρ a b : ℚ)/2^(2*gs.length) := by
  classical
  dsimp only
  let p := gatePath gs r π false
  let q := gatePath gs r ρ false
  let u := replay a p
  let v := replay b q
  let req := u.2++v.2
  let e (x : Reg l→Bool) := run (fill fixed x) p=u ∧ run (fill fixed x) q=v
  let signValue : ℚ := outcomeScore i u.1 v.1
  have ht : weight fixed req =
      ((univ.filter e).card:ℚ)/(Fintype.card (Reg l→Bool):ℚ) := by
    have eqn : (univ.filter fun x : Reg l→Bool => ∀ j, allowed fixed req j (x j)=true) =
        univ.filter e := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,e,u,v,fill,←respects_iff,
        run_eq_replay_iff,req,Respects,List.mem_append]
      constructor
      · intro h
        exact ⟨fun z hz => h z (Or.inl hz),fun z hz => h z (Or.inr hz)⟩
      · rintro ⟨h₁,h₂⟩ z (hz|hz)
        · exact h₁ z hz
        · exact h₂ z hz
    rw [←eqn]
    have hcard : (Fintype.card (Reg l→Bool):ℚ)=(2:ℚ)^(Fintype.card (Reg l)) := by
      simp
    rw [hcard]
    exact weight_eq_completion_fraction fixed req
  have hm : (multiplicity (2*gs.length) fixed req:ℚ)=
      (2:ℚ)^(2*gs.length)*weight fixed req :=
    (guessed_gate_pair_multiplicity gs r π ρ a b fixed).1
  change ((∑ x, if e x then signValue else 0)/(Fintype.card (Reg l→Bool):ℚ)) =
    ((outcomeScore i u.1 v.1 * (multiplicity (2*gs.length) fixed req:ℤ):ℤ):ℚ)/_
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  push_cast
  change _ = signValue * (multiplicity (2*gs.length) fixed req:ℚ) / _
  rw [hm,ht]
  field_simp

/-- Fixed-table pair execution partitions according to the two guessed reply tapes. -/
private theorem reply_partition (gs : List (PathGate m l)) (r : Reg m) (i : Reg m→Bool)
    (O : Reg l→Bool) (π ρ : List Bool) :
    let p := gatePath gs r π false
    let q := gatePath gs r ρ false
    (pairTerm O gs r i π ρ:ℚ) =
      ∑ a : Fin (qcount gs)→Bool, ∑ b : Fin (qcount gs)→Bool,
        if run O p=replay (List.ofFn a) p ∧ run O q=replay (List.ofFn b) q then
          (outcomeScore i (replay (List.ofFn a) p).1 (replay (List.ofFn b) q).1:ℚ) else 0 := by
  classical
  obtain ⟨a,ha,ua⟩ := unique_reply_tape gs r π O
  obtain ⟨b,hb,ub⟩ := unique_reply_tape gs r ρ O
  dsimp only
  rw [sum_eq_single a]
  · rw [sum_eq_single b]
    · rw [ite_eq_left ⟨ha,hb⟩,←ha,←hb]
      rfl
    · intro t _ ht
      exact ite_eq_right (fun he => ht (ub t he.2))
    · simp
  · intro t _ ht
    exact sum_eq_zero fun s _ => ite_eq_right (fun he => ht (ua t he.1))
  · simp

/-- All four signed-branch tapes have polynomial length in the gate list. No full oracle
table or exponentially long register description is an input to this integer numerator. -/
def conditionalNumerator (gs : List (PathGate m l)) (r : Reg m) (i : Reg m→Bool)
    (fixed : List (Reg l×Bool)) : ℤ :=
  ∑ π : Fin (hcount gs)→Bool, ∑ ρ : Fin (hcount gs)→Bool,
    ∑ a : Fin (qcount gs)→Bool, ∑ b : Fin (qcount gs)→Bool,
      guessedNumerator gs r i fixed (List.ofFn π) (List.ofFn ρ) (List.ofFn a) (List.ofFn b)

/-- The rational expectation of the fixed-table pair gap is computable from the compact
four-tape numerator. -/
theorem avg_pair_gap (gs : List (PathGate m l)) (r : Reg m) (i : Reg m→Bool)
    (fixed : List (Reg l×Bool)) :
    rationalAverage (fun X => (pairGap (fill fixed X) gs r i:ℚ)) =
      (conditionalNumerator gs r i fixed:ℚ)/2^(2*gs.length) := by
  classical
  simp only [pairGap,conditionalNumerator,Int.cast_sum,Finset.sum_div]
  rw [avg_sum]
  apply sum_congr rfl
  intro π _
  rw [avg_sum]
  apply sum_congr rfl
  intro ρ _
  simp_rw [reply_partition gs r i]
  rw [avg_sum]
  apply sum_congr rfl
  intro a _
  rw [avg_sum]
  apply sum_congr rfl
  intro b _
  exact avg_guess gs r i fixed (List.ofFn π) (List.ofFn ρ) (List.ofFn a) (List.ofFn b)

/-- The average of the native per-table Born acceptance probability on one standard output
wire over all uniform completions of the sparse restriction is the signed integer numerator
divided by `2^(2·|C| + #H)`. -/
theorem conditional_born_predicate (port : Port m l) (gs : List (PathGate m l))
    (hg : ∀ g∈gs, Legal port g) (r : Reg m) (i : Reg m→Bool) (fixed : List (Reg l×Bool)) :
    (∑ X : Reg l→Bool, MeasureProb
      (Run (oracleMatrix port (fill fixed X)) (gs.map instruction) (Ket r))
      (univ.filter fun y => i y=true))/(Fintype.card (Reg l→Bool):ℝ) =
      (conditionalNumerator gs r i fixed:ℝ)/2^(2*gs.length+hcount gs) := by
  classical
  simp_rw [born_acceptance port _ gs hg r i]
  rw [←sum_div]
  have h := congrArg (fun z : ℚ => (z:ℝ)) (avg_pair_gap gs r i fixed)
  unfold rationalAverage at h
  push_cast at h
  rw [pow_add]
  calc
    _ = ((∑ X : Reg l→Bool, (pairGap (fill fixed X) gs r i:ℝ)) /
        (Fintype.card (Reg l→Bool):ℝ)) / (2:ℝ)^hcount gs := by ring
    _ = _ := by rw [h]; ring

/-- Taking the accepting predicate to be the value of one output wire gives the standard
uniform-circuit Born probability with a constant-size decision rule. -/
theorem conditional_born_acceptance (port : Port m l) (gs : List (PathGate m l))
    (hg : ∀ g∈gs, Legal port g) (r : Reg m) (i : Fin m) (fixed : List (Reg l×Bool)) :
    (∑ X : Reg l→Bool, MeasureProb
      (Run (oracleMatrix port (fill fixed X)) (gs.map instruction) (Ket r))
      (univ.filter fun y => y i=true))/(Fintype.card (Reg l→Bool):ℝ) =
      (conditionalNumerator gs r (fun y => y i) fixed:ℝ)/2^(2*gs.length+hcount gs) :=
  conditional_born_predicate port gs hg r (fun y => y i) fixed

end Qatlib.Papers.Influence26.OracleCompletion.SignedPaths
