/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.QuerySimulation.ConditionalBornCounts

/-!
# Positive and negative counting witnesses for a restricted oracle acceptance numerator

[AaronsonAmbainis2014], Theorem 24. The two predicates are computed from a polynomial
number of guessed bits. The auxiliary string selects one of the integer multiplicities of
the compact jointly consistent transcript, and the terminal Hadamard signs determine which
count receives the witness. Uniform machine compilation is a further complexity statement.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace Qatlib.Papers.Influence26.OracleCompletion.SignedPaths
open Finset
open Qatlib.Papers.Influence26.OracleCompletion.PathTranscript
open Qatlib.Foundations.PureStateMath
variable {m l : ℕ}

/-- Two Hadamard tapes, two oracle answer tapes, and the value of a `2|C|`-bit auxiliary
string form one witness. -/
abbrev Witness (gs : List (PathGate m l)) :=
  (Fin (hcount gs)→Bool) × (Fin (hcount gs)→Bool) ×
  (Fin (qcount gs)→Bool) × (Fin (qcount gs)→Bool) × Fin (2^(2*gs.length))

/-- The two Hadamard tapes, two reply tapes and auxiliary multiplicity word use at most
four bits per gate in total, independently of the ambient oracle-table cardinality. -/
theorem witness_bits_le (gs : List (PathGate m l)) :
    2*hcount gs+2*qcount gs+2*gs.length ≤ 4*gs.length := by
  have h : hcount gs+qcount gs ≤ gs.length := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      cases g <;> simp only [hcount,qcount,List.length_cons] <;> omega
  omega

/-- The actual finite predicates for the positive and negative counting problems. `wantNegative`
selects which predicate. Only the guessed path histories and the sparse restriction are read. -/
def witnessAccepts (wantNegative : Bool) (gs : List (PathGate m l)) (r : Reg m)
    (i : Reg m→Bool) (fixed : List (Reg l×Bool)) (w : Witness gs) : Bool :=
  let (π,ρ,a,b,u) := w
  let p := replay (List.ofFn a) (gatePath gs r (List.ofFn π) false)
  let q := replay (List.ofFn b) (gatePath gs r (List.ofFn ρ) false)
  decide (u.val < multiplicity (2*gs.length) fixed (p.2++q.2) ∧
    outcomeScore i p.1 q.1=(if wantNegative then -1 else 1))

/-- Exactly k values of a bounded binary integer fall in its first k positions. -/
private theorem card_prefix (N k : ℕ) (hk : k≤N) :
    ((univ : Finset (Fin N)).filter fun u => u.val<k).card=k := by
  calc
    _ = (univ : Finset (Fin k)).card := by
      apply card_bij (fun u hu => (⟨u.val,(mem_filter.mp hu).2⟩ : Fin k))
      · intro u hu
        exact mem_univ _
      · intro u hu v hv h
        exact Fin.ext (congrArg (fun z : Fin k => z.val) h)
      · intro v hv
        exact ⟨⟨v.val,v.isLt.trans_le hk⟩,mem_filter.mpr ⟨mem_univ _,v.isLt⟩,Fin.ext rfl⟩
    _ = _ := by simp

/-- Each accepting pair of paths contributes sign minus one, zero, or plus one. -/
private theorem score_range (i : Reg m→Bool) (p q : Reg m×Bool) :
    outcomeScore i p q = -1 ∨ outcomeScore i p q = 0 ∨ outcomeScore i p q = 1 := by
  unfold outcomeScore
  split_ifs <;> cases hp : p.2 <;> cases hq : q.2 <;> norm_num [sign]

/-- Summing the signed binary predicate over the auxiliary tape gives exactly its dyadic multiplicity. -/
private theorem slack_sum (N k : ℕ) (hk : k≤N) (s : ℤ) (hs : s= -1 ∨ s=0 ∨ s=1) :
    (∑ u : Fin N, ((if u.val<k ∧ s=1 then 1 else 0)-(if u.val<k ∧ s= -1 then 1 else 0):ℤ)) =
      s*k := by
  have he : (∑ u : Fin N, if u.val<k then (1:ℤ) else 0)=k := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,card_prefix N k hk]
    simp
  rcases hs with rfl|rfl|rfl <;> norm_num [he,Finset.sum_neg_distrib]

/-- The compact signed numerator is a difference of the counts of its two explicit finite
witness predicates. None of the quantified witnesses is a complete oracle. -/
theorem numerator_as_count_difference (gs : List (PathGate m l)) (r : Reg m) (i : Reg m→Bool)
    (fixed : List (Reg l×Bool)) :
    conditionalNumerator gs r i fixed =
    (((univ : Finset (Witness gs)).filter fun w => witnessAccepts false gs r i fixed w=true).card:ℤ)-
    (((univ : Finset (Witness gs)).filter fun w => witnessAccepts true gs r i fixed w=true).card:ℤ) := by
  classical
  have count_as_sum (b : Bool) :
      (((univ : Finset (Witness gs)).filter fun w => witnessAccepts b gs r i fixed w=true).card:ℤ) =
      ∑ w : Witness gs, if witnessAccepts b gs r i fixed w=true then (1:ℤ) else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [count_as_sum,count_as_sum,←sum_sub_distrib]
  symm
  simp only [Witness,Fintype.sum_prod_type,conditionalNumerator]
  apply sum_congr rfl
  intro π _
  apply sum_congr rfl
  intro ρ _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  let p := replay (List.ofFn a) (gatePath gs r (List.ofFn π) false)
  let q := replay (List.ofFn b) (gatePath gs r (List.ofFn ρ) false)
  have hbound := (guessed_gate_pair_multiplicity gs r (List.ofFn π) (List.ofFn ρ)
    (List.ofFn a) (List.ofFn b) fixed).2
  simpa only [witnessAccepts,guessedNumerator,decide_eq_true_eq,Bool.false_eq_true,ite_false,
    ite_true,p,q] using slack_sum (2^(2*gs.length)) (multiplicity (2*gs.length) fixed (p.2++q.2))
      hbound (outcomeScore i p.1 q.1) (score_range i p.1 q.1)

end Qatlib.Papers.Influence26.OracleCompletion.SignedPaths
