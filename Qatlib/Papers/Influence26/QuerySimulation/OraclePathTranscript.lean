/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Finding.WalkFind.SearchAlgorithm.Algorithm3IsolationQuan
public import Mathlib.Data.Rat.Cast.Order

/-!
# Exact probabilities for adaptive oracle path transcripts

For a fixed pair of Hadamard-branch tapes, a reversible-gate path simulator makes adaptive
classical requests to the shared unknown oracle. This module computes the exact rational mass
of the recorded transcripts after an arbitrary sparse restriction. The executable arithmetic
only visits recorded addresses, including when the ambient address space is exponentially large.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace Qatlib.Papers.Influence26.OracleCompletion.PathTranscript

open Finset
open Qatlib.Concepts.WalkFind.SearchAlgorithm
variable {A R R' : Type} [DecidableEq A]

/-- The first previously recorded answer to an address takes precedence over its fresh bit. -/
def resolved (fixed : List (A × Bool)) (a : A) (b : Bool) : Bool :=
  (fixed.lookup a).getD b

/-- A prescribed sequence is respected if every reported bit equals the actual oracle bit. -/
def Respects (requests : List (A × Bool)) (oracle : A → Bool) : Prop :=
  ∀ e∈requests, oracle e.1=e.2

/-- Test both possible free bits at one address against all requests at that address. -/
def allowed (fixed requests : List (A × Bool)) (a : A) (b : Bool) : Bool :=
  requests.all fun e => decide (e.1=a → resolved fixed a b=e.2)

/-- The rational conditional mass of a transcript. Every distinct queried address contributes
a factor 0, 1/2 or 1. Duplicate requests and contradictory answers are handled by the same test. -/
def weight (fixed requests : List (A × Bool)) : ℚ :=
  ∏ a ∈ (requests.map Prod.fst).toFinset,
    (((univ : Finset Bool).filter (fun b => allowed fixed requests a b=true)).card:ℚ)/2

/-- Clear the completion-probability denominator by a single power of two shared across
all candidate branch pairs. This integer is the number of accepting auxiliary strings
when the first `multiplicity` many `T`-bit strings are accepted. -/
def multiplicity (T : ℕ) (fixed requests : List (A×Bool)) : ℕ :=
  let keys := (requests.map Prod.fst).toFinset
  (∏ a ∈ keys, ((univ : Finset Bool).filter fun b => allowed fixed requests a b=true).card) *
    2^(T-keys.card)

/-- With at most T distinct addresses the fixed-denominator verifier multiplicity is integral
and bounded by 2^T. Thus each compact path score uses at most T auxiliary guessing bits. -/
theorem multiplicity_spec (T : ℕ) (fixed requests : List (A×Bool))
    (hT : (requests.map Prod.fst).toFinset.card ≤ T) :
    (multiplicity T fixed requests:ℚ)=(2:ℚ)^T*weight fixed requests ∧
      multiplicity T fixed requests ≤ 2^T := by
  let keys := (requests.map Prod.fst).toFinset
  let k (a : A) := ((univ : Finset Bool).filter fun b => allowed fixed requests a b=true).card
  have e : keys.card+(T-keys.card)=T := Nat.add_sub_of_le hT
  constructor
  · change (((∏ a ∈ keys, k a)*2^(T-keys.card):ℕ):ℚ) = _

    push_cast
    change _ = (2:ℚ)^T*(∏ a ∈ keys, (k a:ℚ)/2)
    rw [prod_div_distrib,prod_const]
    conv_rhs => rw [←e,pow_add]
    field_simp
  · have bound (a : A) : k a ≤ 2 :=
      (card_le_card (filter_subset _ _)).trans_eq (by simp)
    change (∏ a ∈ keys, k a)*2^(T-keys.card)≤2^T
    have hb : (∏ a ∈ keys, k a) ≤ 2^keys.card :=
      (Finset.prod_le_prod (fun a (_ : a∈keys) => bound a)).trans_eq (by simp)
    exact (Nat.mul_le_mul_right _ hb).trans_eq (by rw [←pow_add,e])

/-- A table agrees with the requested sparse transcript precisely when each addressed bit is allowed. -/
theorem respects_iff (fixed requests : List (A × Bool)) (x : A→Bool) :
    Respects requests (fun a => resolved fixed a (x a)) ↔ ∀ a, allowed fixed requests a (x a)=true := by
  simp only [Respects,allowed,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h a e he eq
    subst a
    exact h e he
  · intro h e he
    exact h e.1 e he rfl

open scoped Classical in
/-- The compact rational product equals the fraction of all complete uniform Boolean
tables compatible with the fixed transcript and the requested responses. The running code
for `weight` does not enumerate the Fintype used on this specification's right-hand side. -/
theorem weight_eq_completion_fraction [Fintype A] (fixed requests : List (A×Bool)) :
    weight fixed requests =
      (((univ : Finset (A→Bool)).filter (fun x => ∀ a,
        allowed fixed requests a (x a)=true)).card:ℚ)/2^(Fintype.card A) := by
  classical
  let factor (a : A) : ℚ := (((univ : Finset Bool).filter
    (fun b => allowed fixed requests a b=true)).card:ℚ)/2
  have hout (a : A) (ha : a∉(requests.map Prod.fst).toFinset) : factor a=1 := by
    have hall (b : Bool) : allowed fixed requests a b=true := by
      simp only [allowed,List.all_eq_true,decide_eq_true_eq]
      intro e he heq
      exact (ha (by apply List.mem_toFinset.mpr; exact List.mem_map.mpr ⟨e,he,heq⟩)).elim
    simp [factor,hall]
  calc
    weight fixed requests = ∏ a, factor a :=
      Finset.prod_subset (Finset.subset_univ _) (fun a _ => hout a)
    _ = _ := by
      let P (a : A) (b : Bool) := allowed fixed requests a b=true
      have hc : ((univ : Finset (A→Bool)).filter fun x => ∀ a, P a (x a)).card =
          ∏ a, ((univ : Finset Bool).filter (P a)).card := by
        let e : {x : A→Bool // ∀ a, P a (x a)} ≃ ((a:A) → {b:Bool // P a b}) :=
          ⟨fun x a => ⟨x.1 a,x.2 a⟩,fun x => ⟨fun a => (x a).1,fun a => (x a).2⟩,
           fun _ => rfl,fun _ => rfl⟩
        rw [←Fintype.card_subtype,Fintype.card_congr e,Fintype.card_pi]
        simp only [Fintype.card_subtype]
      have fraction := congrArg (fun z : ℕ => (z:ℚ)/(2:ℚ)^(Fintype.card A)) hc.symm
      convert! fraction using 1
      simp only [factor,P,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Nat.cast_prod]

/-- A deterministic path reads an address before selecting the next part of its computation.
Fixing Hadamard branch bits leaves deterministic operations and precisely these oracle choices. -/
inductive Dialogue (A R : Type) where
  | done (result : R)
  | ask (address : A) (next : Bool → Dialogue A R)

/-- Run an oracle path, preserving its exact sequence of queries and replies. -/
def run (oracle : A→Bool) : Dialogue A R → R × List (A×Bool)
  | .done value => (value,[])
  | .ask a k =>
      let r := run oracle (k (oracle a))
      (r.1,(a,oracle a)::r.2)

/-- Follow a guessed string of oracle answers, recording the addresses encountered.
The verifier input contains only this answer string, independently of the oracle domain. -/
def replay (bits : List Bool) : Dialogue A R → R × List (A×Bool)
  | .done value => (value,[])
  | .ask a k =>
    let b := bits.headD false
    let r := replay bits.tail (k b)
    (r.1,(a,b)::r.2)

omit [DecidableEq A] in
/-- The guessed-answer run coincides with the real run exactly on the tables compatible
with its recorded transcript, even when the guesses at repeated addresses conflict. -/
theorem run_eq_replay_iff (O : A→Bool) (bits : List Bool) (p : Dialogue A R) :
    run O p=replay bits p ↔ Respects (replay bits p).2 O := by
  induction p generalizing bits with
  | done r => simp [run,replay,Respects]
  | ask a k ih =>
    constructor
    · intro h
      have hb : O a=bits.headD false := by
        have hh := congrArg (fun r : R×List (A×Bool) => r.2.head?) h
        simpa only [run,replay,List.head?_cons,Option.some.injEq,Prod.mk.injEq,true_and] using hh
      have ht : run O (k (bits.headD false))=replay bits.tail (k (bits.headD false)) := by
        have hh := congrArg (fun r : R×List (A×Bool) => (r.1,r.2.tail)) h
        simpa only [run,replay,hb,List.tail_cons] using hh
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact hb
      · exact ((ih (bits.headD false) bits.tail).mp ht) e he
    · intro h
      have hb : O a=bits.headD false := h (a,bits.headD false) List.mem_cons_self
      have ht : Respects (replay bits.tail (k (bits.headD false))).2 O :=
        fun e he => h e (List.mem_cons_of_mem _ he)
      have eqn := (ih (bits.headD false) bits.tail).mpr ht
      simp only [run,replay,hb,eqn]

omit [DecidableEq A] in
/-- Another oracle gives the same path result and trace as the reference run if and only
if it agrees on every bit in that run's actual finite transcript. -/
theorem run_eq_iff_respects (O V : A→Bool) (p : Dialogue A R) :
    run O p=run V p ↔ Respects (run V p).2 O := by
  induction p with
  | done r => simp [run,Respects]
  | ask a k ih =>
    constructor
    · intro h
      have hb : O a=V a := by
        have hs := congrArg (fun r : R×List (A×Bool) => r.2.head?) h
        simpa only [run,List.head?_cons,Option.some.injEq,Prod.mk.injEq,true_and] using hs
      have ht : run O (k (V a))=run V (k (V a)) := by
        have hs := congrArg (fun r : R×List (A×Bool) => (r.1,r.2.tail)) h
        simpa only [run,hb,List.tail_cons] using hs
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact hb
      · exact ((ih (V a)).mp ht) e he
    · intro h
      have hb : O a=V a := h (a,V a) List.mem_cons_self
      have ht : Respects (run V (k (V a))).2 O :=
        fun e he => h e (List.mem_cons_of_mem _ he)
      have eqn := (ih (V a)).mpr ht
      simp only [run,hb,eqn]

open scoped Classical in
/-- The two path copies in a squared amplitude use one shared random completion. Their joint
trace probability is computed from the concatenation, even when the two paths revisit the
same cell. No independence between the copies is assumed. -/
theorem pair_trace_fraction [Fintype A] (fixed : List (A×Bool)) (V : A→Bool)
    (p : Dialogue A R) (q : Dialogue A R') :
    weight fixed ((run V p).2++(run V q).2) =
      (((univ : Finset (A→Bool)).filter (fun x =>
        run (fun a => resolved fixed a (x a)) p=run V p ∧
        run (fun a => resolved fixed a (x a)) q=run V q)).card:ℚ)/2^(Fintype.card A) := by
  classical
  have eqn : (univ.filter fun x : A→Bool => ∀ a,
      allowed fixed ((run V p).2++(run V q).2) a (x a)=true) =
      (univ.filter fun x : A→Bool => run (fun a => resolved fixed a (x a)) p=run V p ∧
        run (fun a => resolved fixed a (x a)) q=run V q) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,←respects_iff,run_eq_iff_respects,
      Respects,List.mem_append]
    constructor
    · intro h
      exact ⟨fun e he => h e (Or.inl he),fun e he => h e (Or.inr he)⟩
    · rintro ⟨h₁,h₂⟩ e (he|he)
      · exact h₁ e he
      · exact h₂ e he
  rw [weight_eq_completion_fraction,eqn]

/-- Compact instructions for a fixed Hadamard branch, a classically controlled bit flip
(including NOT, CNOT, and Toffoli) and a Boolean XOR oracle. The query's address is the
current contents of the specified wires, in order. -/
inductive PathGate (width addressWidth : ℕ) where
  | hadamard (target : Fin width)
  | controlled (controls : List (Fin width)) (target : Fin width)
  | oracle (wires : Fin addressWidth → Fin width) (target : Fin width)

/-- A deterministic interpreter for fixed Hadamard outcomes. It appends no random-oracle
table to the input: coherent bit queries on individual basis paths become sparse requests. -/
def gatePath {m l : ℕ} : List (PathGate m l) → (Fin m→Bool) → List Bool → Bool →
    Dialogue (Fin l→Bool) ((Fin m→Bool)×Bool)
  | [],r,_,neg => .done (r,neg)
  | .hadamard i::gs,r,bs,neg =>
    let b := bs.headD false
    gatePath gs (Function.update r i b) bs.tail (neg ^^ (r i && b))
  | .controlled cs i::gs,r,bs,neg =>
    gatePath gs (Function.update r i (r i ^^ cs.all r)) bs neg
  | .oracle wires i::gs,r,bs,neg =>
    .ask (fun j => r (wires j)) (fun b =>
      gatePath gs (Function.update r i (r i ^^ b)) bs neg)

/-- One fixed branch issues at most one sparse read per issued instruction, irrespective of the
number of possible oracle cells. -/
theorem gatePath_queries_le {m l : ℕ} (gs : List (PathGate m l)) (r : Fin m→Bool)
    (bs : List Bool) (neg : Bool) (O : (Fin l→Bool)→Bool) :
    (run O (gatePath gs r bs neg)).2.length≤gs.length := by
  induction gs generalizing r bs neg with
  | nil => simp [gatePath,run]
  | cons g gs ih =>
    cases g with
    | hadamard i => exact (ih _ _ _).trans (Nat.le_succ _)
    | controlled cs i => exact (ih _ _ _).trans (Nat.le_succ _)
    | oracle ws i => exact Nat.succ_le_succ (ih _ _ _)

/-- The sparse response certificate assembled from guessed oracle answers also contains at most
one entry per gate, even when the guesses are inconsistent. -/
theorem replay_gatePath_queries_le {m l : ℕ} (gs : List (PathGate m l)) (r : Fin m→Bool)
    (bs replies : List Bool) (neg : Bool) :
    (replay replies (gatePath gs r bs neg)).2.length≤gs.length := by
  induction gs generalizing r bs replies neg with
  | nil => simp [gatePath,replay]
  | cons g gs ih =>
    cases g with
    | hadamard i => exact (ih _ _ _ _).trans (Nat.le_succ _)
    | controlled cs i => exact (ih _ _ _ _).trans (Nat.le_succ _)
    | oracle ws i => exact Nat.succ_le_succ (ih _ _ _ _)

/-- The sparse evaluator for a pair of guessed paths supplies a fixed `2*gateCount`-bit
dyadic multiplicity. Its bit length is independent of the exponentially long truth table. -/
theorem guessed_gate_pair_multiplicity {m l : ℕ} (gs : List (PathGate m l)) (r : Fin m→Bool)
    (π π' replies replies' : List Bool) (fixed : List ((Fin l→Bool)×Bool)) :
    let req := (replay replies (gatePath gs r π false)).2++
      (replay replies' (gatePath gs r π' false)).2
    (multiplicity (2*gs.length) fixed req:ℚ)=(2:ℚ)^(2*gs.length)*weight fixed req ∧
      multiplicity (2*gs.length) fixed req ≤2^(2*gs.length) := by
  apply multiplicity_spec
  refine le_trans (List.toFinset_card_le _) ?_
  rw [List.length_map,List.length_append]
  have ha := replay_gatePath_queries_le gs r π replies false
  have hb := replay_gatePath_queries_le gs r π' replies' false
  omega

open scoped Classical in
/-- The exact joint probability of two fixed H/Toffoli/XOR branch traces under the shared
completed oracle is computable from their observed wires and outcomes. -/
theorem gate_pair_trace {m l : ℕ} (gs : List (PathGate m l)) (r : Fin m → Bool)
    (π π' : List Bool) (fixed : List ((Fin l→Bool)×Bool)) (V : (Fin l→Bool)→Bool) :
    let p := gatePath gs r π false
    let q := gatePath gs r π' false
    weight fixed ((run V p).2++(run V q).2) =
      (((univ : Finset ((Fin l→Bool)→Bool)).filter fun x =>
        run (fun a => resolved fixed a (x a)) p=run V p ∧
        run (fun a => resolved fixed a (x a)) q=run V q).card:ℚ)/2^(2^l) := by
  dsimp only
  let p := gatePath gs r π false
  let q := gatePath gs r π' false
  let req := (run V p).2++(run V q).2
  have eqn : (univ.filter fun x : (Fin l→Bool)→Bool => ∀ a, allowed fixed req a (x a)=true) =
      (univ.filter fun x : (Fin l→Bool)→Bool =>
        run (fun a => resolved fixed a (x a)) p=run V p ∧
        run (fun a => resolved fixed a (x a)) q=run V q) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,←respects_iff,run_eq_iff_respects,req,Respects,List.mem_append]
    constructor
    · intro h
      exact ⟨fun e he => h e (Or.inl he),fun e he => h e (Or.inr he)⟩
    · rintro ⟨h₁,h₂⟩ e (he|he)
      · exact h₁ e he
      · exact h₂ e he
  simpa only [eqn,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using
    weight_eq_completion_fraction fixed req

open scoped Classical in
/-- Given *guessed answer strings* for two fixed Hadamard paths, the rational mass of their
joint trace is computable solely from the gate list, the four branch tapes, and the sparse
restriction. The full table appears only on the semantic right-hand side. -/
theorem guessed_gate_pair_trace {m l : ℕ} (gs : List (PathGate m l)) (r : Fin m→Bool)
    (π π' replies replies' : List Bool) (fixed : List ((Fin l→Bool)×Bool)) :
    let p := gatePath gs r π false
    let q := gatePath gs r π' false
    weight fixed ((replay replies p).2++(replay replies' q).2) =
      (((univ : Finset ((Fin l→Bool)→Bool)).filter fun x =>
        run (fun a => resolved fixed a (x a)) p=replay replies p ∧
        run (fun a => resolved fixed a (x a)) q=replay replies' q).card:ℚ)/2^(2^l) := by
  dsimp only
  let p := gatePath gs r π false
  let q := gatePath gs r π' false
  let reqs := (replay replies p).2++(replay replies' q).2
  have eqn : (univ.filter fun x : (Fin l→Bool)→Bool => ∀ a, allowed fixed reqs a (x a)=true) =
      (univ.filter fun x : (Fin l→Bool)→Bool =>
        run (fun a => resolved fixed a (x a)) p=replay replies p ∧
        run (fun a => resolved fixed a (x a)) q=replay replies' q) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,←respects_iff,run_eq_replay_iff,reqs,Respects,List.mem_append]
    constructor
    · intro h
      exact ⟨fun e he => h e (Or.inl he),fun e he => h e (Or.inr he)⟩
    · rintro ⟨h₁,h₂⟩ e (he|he)
      · exact h₁ e he
      · exact h₂ e he
  simpa only [eqn,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using
    weight_eq_completion_fraction fixed reqs

end Qatlib.Papers.Influence26.OracleCompletion.PathTranscript
