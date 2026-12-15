/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.QuerySimulation.OraclePathTranscript
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.LocalReflectionGates
public import Qatlib.Concepts.Circuit.Words.CircuitLang.QueryWords
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Signed path counts for a Hadamard, controlled-NOT and XOR-oracle circuit

[AaronsonAmbainis2014], Theorem 24, uses the signed-count simulation of a uniform
quantum circuit. Here the same sparse instruction list supplies actual placed unitary
matrix gates and a basis-path interpreter. Oracle calls are charged as query instructions,
with a fixed address register and a disjoint answer wire. Both paths in each Born probability
share the same oracle table.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace Qatlib.Papers.Influence26.OracleCompletion.SignedPaths

open Finset
open Qatlib.Papers.Influence26.OracleCompletion.PathTranscript
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitLang.QueryWords
variable {m l : ℕ}

/-- The first q address wires and an answer wire can be placed anywhere in the register.
Their labels are finite data; the disjoint, injective placement makes this a physical bit oracle. -/
structure Port (m l : ℕ) where
  address : Fin l ↪ Fin m
  answer : Fin m
  disjoint : ∀ j, address j ≠ answer

/-- Updating one target register bit by the supplied control predicate. -/
def toggle (t : Fin m) (f : Reg m→Bool) (x : Reg m) : Reg m :=
  Function.update x t (x t ^^ f x)

/-- XOR on a target that does not affect the control predicate is reversible. -/
theorem toggle_involutive (t : Fin m) (f : Reg m→Bool)
    (hf : ∀ x b, f (Function.update x t b)=f x) : Function.Involutive (toggle t f) := by
  intro x
  funext j
  by_cases e : j=t
  · subst j
    simp only [toggle,Function.update_self,hf]
    cases x t <;> cases f x <;> rfl
  · simp [toggle,Function.update_of_ne e]

/-- The controlled Boolean predicate ignores changes at a target not listed among the controls. -/
private theorem control_stable (cs : List (Fin m)) (t : Fin m) (ht : t∉cs) (x : Reg m) (b : Bool) :
    cs.all (Function.update x t b)=cs.all x := by
  induction cs with
  | nil => rfl
  | cons j js ih =>
    have hj : j≠t := fun e => ht (by simp [e])
    have hjs : t∉js := fun h => ht (List.mem_cons_of_mem _ h)
    simp only [List.all_cons,Function.update_of_ne hj,ih hjs]

/-- The actual register permutation querying the fixed address wires into the answer wire. -/
def oracleToggle (port : Port m l) (O : Reg l→Bool) : Reg m→Reg m :=
  toggle port.answer (fun x => O (fun j => x (port.address j)))

/-- The bit query is a bijective involution for every Boolean table. -/
theorem oracle_involutive (port : Port m l) (O : Reg l→Bool) :
    Function.Involutive (oracleToggle port O) := by
  apply toggle_involutive
  intro x b
  congr 1
  funext j
  exact Function.update_of_ne (port.disjoint j) _ _

/-- Every oracle in a word uses the declared port, and every controlled flip has a separate target. -/
def Legal (port : Port m l) : PathGate m l → Prop
  | .hadamard _ => True
  | .controlled cs i => i∉cs
  | .oracle ws i => ws=port.address ∧ i=port.answer

/-- Translate the finite instruction into the native matrix circuit vocabulary.
The oracle matrix is supplied later, independently of the compiled word. -/
noncomputable def instruction : PathGate m l → Step (Reg m)
  | .hadamard i => .gate (wireGate m i Hadamard)
  | .controlled cs i => .gate (permMatrix (toggle i (fun r => cs.all r)))
  | .oracle _ _ => .query

/-- The queried matrix supplied to the native `Run`. -/
noncomputable def oracleMatrix (port : Port m l) (O : Reg l→Bool) : Matrix (Reg m) (Reg m) ℂ :=
  permMatrix (oracleToggle port O)

/-- Legal instruction words use actual unitary gates and a unitary queried operation. -/
theorem compiled_unitary (port : Port m l) (O : Reg l→Bool) (gs : List (PathGate m l))
    (hg : ∀ g∈gs, Legal port g) :
    IsUnitaryCircuit (gs.map instruction) ∧ oracleMatrix port O ∈ Matrix.unitaryGroup (Reg m) ℂ := by
  refine ⟨?_,permMatrix_unitary (oracle_involutive port O)⟩
  intro U hU
  obtain ⟨g,hmem,he⟩ := List.mem_map.mp hU
  have legal := hg g hmem
  cases g with
  | hadamard i =>
    cases he
    exact wireGate_unitary m i Hadamard hadamard_unitary
  | controlled cs i =>
    cases he
    exact permMatrix_unitary (toggle_involutive i _ (control_stable cs i legal))
  | oracle ws i => cases he

/-- Count the Hadamard branch bits, with oracle and controlled permutations using none. -/
def hcount : List (PathGate m l) → ℕ
  | [] => 0
  | .hadamard _::gs => hcount gs+1
  | .controlled _ _::gs => hcount gs
  | .oracle _ _::gs => hcount gs

/-- A branch of odd parity has integer sign minus one. -/
def sign (b : Bool) : ℤ := if b then -1 else 1

/-- The signed terminal amplitude contribution of a single path in an explicit oracle. -/
def amplitudeTerm (O : Reg l→Bool) (gs : List (PathGate m l)) (x y : Reg m) (neg : Bool)
    (π : List Bool) : ℤ :=
  let r := (run O (gatePath gs x π neg)).1
  if r.1=y then sign r.2 else 0

/-- The difference between the positive and negative path counts for one terminal basis ket. -/
def gap (O : Reg l→Bool) (gs : List (PathGate m l)) (x y : Reg m) (neg : Bool) : ℤ :=
  ∑ π : Fin (hcount gs)→Bool, amplitudeTerm O gs x y neg (List.ofFn π)

/-- Splitting by the next Hadamard branch makes the integer path sum a sum of its two subcounts. -/
private theorem gap_hadamard (O : Reg l→Bool) (gs : List (PathGate m l)) (i : Fin m)
    (x y : Reg m) (neg : Bool) :
    gap O (.hadamard i::gs) x y neg =
      gap O gs (Function.update x i false) y (neg ^^ (x i && false))+
      gap O gs (Function.update x i true) y (neg ^^ (x i && true)) := by
  classical
  let f (π : Fin (hcount gs+1)→Bool) :=
    amplitudeTerm O (.hadamard i::gs) x y neg (List.ofFn π)
  have e := (Fin.consEquiv (fun _ : Fin (hcount gs+1) => Bool)).sum_comp f
  calc
    _ = ∑ z : Bool × (Fin (hcount gs)→Bool), f (Fin.cons z.1 z.2) := e.symm
    _ = _ := by
      rw [Fintype.sum_prod_type,Fintype.sum_bool]
      simp only [f,gap,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,amplitudeTerm,gatePath,
        List.headD_cons,List.tail_cons]; ac_rfl

/-- The tail of a native word acts linearly on the two basis branches of a Hadamard gate. -/
private theorem run_two (U : Matrix (Reg m) (Reg m) ℂ) (C : Circuit (Reg m))
    (a b : ℂ) (u v : QState (Reg m)) :
    Run U C (a • u+b • v)=a • Run U C u + b • Run U C v := by
  rw [run_denote,run_denote U C u,run_denote U C v]
  simp only [ApplyGate,Matrix.mulVec_add,Matrix.mulVec_smul]

/-- The true column entry of the native single-qubit Hadamard has the signed branching factor. -/
private theorem sign_hadamard (neg old new : Bool) :
    (sign neg:ℂ)*Hadamard new old =
      (Real.sqrt 2:ℂ)⁻¹*(sign (neg ^^ (old && new)):ℂ) := by
  cases neg <;> cases old <;> cases new <;> simp [sign,Hadamard]

/-- Multiplying the native circuit amplitude by the incoming path sign gives the full signed
path count normalized by one `1/√2` factor per Hadamard. -/
theorem signed_amplitude (port : Port m l) (O : Reg l→Bool) (gs : List (PathGate m l))
    (hg : ∀ g∈gs, Legal port g) (x y : Reg m) (neg : Bool) :
    (sign neg:ℂ)*Run (oracleMatrix port O) (gs.map instruction) (Ket x) y =
      (gap O gs x y neg:ℂ)*((Real.sqrt 2:ℂ)⁻¹)^hcount gs := by
  classical
  induction gs generalizing x neg with
  | nil =>
    by_cases h : x=y
    · subst y
      cases neg <;> simp [sign,gap,hcount,amplitudeTerm,gatePath,run]
    · cases neg <;> simp [sign,gap,hcount,amplitudeTerm,gatePath,run,ket_apply,h,Ne.symm h]
  | cons g gs ih =>
    have htail : ∀ g∈gs, Legal port g := fun g hi => hg g (List.mem_cons_of_mem _ hi)
    have hhead := hg g List.mem_cons_self
    cases g with
    | controlled cs i =>
      have hu := toggle_involutive i (fun r => cs.all r) (control_stable cs i hhead)
      simp only [List.map_cons,instruction,Run,applyGate_permMatrix_ket hu,hcount]
      exact ih htail (toggle i (fun r => cs.all r) x) neg
    | oracle ws i =>
      obtain ⟨hw,ht⟩ := hhead
      subst ws
      subst i
      simp only [List.map_cons,instruction,Run,oracleMatrix,
        applyGate_permMatrix_ket (oracle_involutive port O),hcount]
      exact ih htail (oracleToggle port O x) neg
    | hadamard i =>
      let rr (b : Bool) := Function.update x i b
      let sg (b : Bool) := neg ^^ (x i && b)
      let amp (b : Bool) := Run (oracleMatrix port O) (gs.map instruction) (Ket (rr b)) y
      have hb (b : Bool) : (sign (sg b):ℂ)*amp b =
          (gap O gs (rr b) y (sg b):ℂ)*((Real.sqrt 2:ℂ)⁻¹)^hcount gs :=
        ih htail (rr b) (sg b)
      simp only [List.map_cons,instruction,Run,applyGate_wireGate_ket,run_two,
        Pi.add_apply,Pi.smul_apply,smul_eq_mul,gap_hadamard,Int.cast_add,hcount,pow_succ]
      change (sign neg:ℂ)*(Hadamard false (x i)*amp false+Hadamard true (x i)*amp true)=_
      calc
        _ = (Real.sqrt 2:ℂ)⁻¹*((sign (sg false):ℂ)*amp false+(sign (sg true):ℂ)*amp true) := by
          linear_combination amp false * sign_hadamard neg (x i) false +
            amp true * sign_hadamard neg (x i) true
        _ = _ := by rw [hb false,hb true]; ring

/-- A pair of terminal paths contributes its integer sign product exactly if both endpoints
are equal and that common endpoint lies in the accepting event. -/
def pairTerm (O : Reg l→Bool) (gs : List (PathGate m l)) (x : Reg m)
    (Accept : Reg m→Bool) (π ρ : List Bool) : ℤ :=
  let u := (run O (gatePath gs x π false)).1
  let v := (run O (gatePath gs x ρ false)).1
  if u.1=v.1 ∧ Accept u.1=true then sign u.2*sign v.2 else 0

/-- Sum all ordered pairs of Hadamard paths when both see one fixed table. -/
def pairGap (O : Reg l→Bool) (gs : List (PathGate m l)) (x : Reg m)
    (Accept : Reg m→Bool) : ℤ :=
  ∑ π : Fin (hcount gs)→Bool, ∑ ρ : Fin (hcount gs)→Bool,
    pairTerm O gs x Accept (List.ofFn π) (List.ofFn ρ)

/-- Summing the product of two amplitude contributions over accepting output states checks
their common ending register and the Boolean acceptance predicate. -/
private theorem pair_contract (O : Reg l→Bool) (gs : List (PathGate m l)) (x : Reg m)
    (Accept : Reg m→Bool) (π ρ : List Bool) :
    ∑ y ∈ univ.filter (fun y => Accept y=true),
      amplitudeTerm O gs x y false π*amplitudeTerm O gs x y false ρ =
        pairTerm O gs x Accept π ρ := by
  classical
  let u := (run O (gatePath gs x π false)).1
  let v := (run O (gatePath gs x ρ false)).1
  change (∑ y ∈ univ.filter (fun y => Accept y=true),
    (if u.1=y then sign u.2 else 0)*(if v.1=y then sign v.2 else 0))=_
  have eqn (y : Reg m) : (if u.1=y then sign u.2 else 0)*(if v.1=y then sign v.2 else 0) =
    if u.1=y then (if v.1=y then sign u.2*sign v.2 else 0) else 0 := by
    by_cases e : u.1=y <;> by_cases e' : v.1=y <;> simp [e,e']
  simp only [eqn,Finset.sum_ite_eq,Finset.mem_filter,Finset.mem_univ,true_and]
  change (if Accept u.1=true then (if v.1=u.1 then sign u.2*sign v.2 else 0) else 0) =
    (if u.1=v.1 ∧ Accept u.1=true then sign u.2*sign v.2 else 0)
  by_cases e : u.1=v.1
  · simp only [e.symm,ite_true,true_and]
  · have es := Ne.symm e
    simp [e,es]

/-- The sum of squared integer amplitude gaps equals the integer signed accepting-pair count. -/
theorem squared_gaps (O : Reg l→Bool) (gs : List (PathGate m l)) (x : Reg m)
    (Accept : Reg m→Bool) :
    ∑ y ∈ univ.filter (fun y => Accept y=true), gap O gs x y false ^ 2 = pairGap O gs x Accept := by
  classical
  let T (π : Fin (hcount gs)→Bool) (y) := amplitudeTerm O gs x y false (List.ofFn π)
  calc
    _ = ∑ y ∈ univ.filter (fun y => Accept y=true), ∑ π, ∑ ρ, T π y*T ρ y := by
      apply sum_congr rfl
      intro y _
      simp only [gap,pow_two,Finset.sum_mul_sum,T]
    _ = ∑ π, ∑ y ∈ univ.filter (fun y => Accept y=true), ∑ ρ, T π y*T ρ y := sum_comm
    _ = _ := by
      unfold pairGap
      apply sum_congr rfl
      intro π _
      rw [sum_comm]
      exact sum_congr rfl fun ρ _ => pair_contract O gs x Accept _ _

/-- Native Born acceptance equals the signed count of all accepting pairs of paths over
`2^h`. Choosing `Accept y = y j` supplies the usual constant-size output test. -/
theorem born_acceptance (port : Port m l) (O : Reg l→Bool) (gs : List (PathGate m l))
    (hg : ∀ g∈gs, Legal port g) (x : Reg m) (Accept : Reg m→Bool) :
    MeasureProb (Run (oracleMatrix port O) (gs.map instruction) (Ket x))
      (univ.filter fun y => Accept y=true) = (pairGap O gs x Accept:ℝ)/2^(hcount gs) := by
  classical
  have hterm (y : Reg m) : BornProb (Run (oracleMatrix port O) (gs.map instruction) (Ket x)) y =
      (gap O gs x y false:ℝ)^2/(2:ℝ)^(hcount gs) := by
    have h := signed_amplitude port O gs hg x y false
    simp only [sign,Bool.false_eq_true,ite_false,Int.cast_one,one_mul] at h
    rw [BornProb,h,norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),mul_pow]
    have hz : ‖(gap O gs x y false:ℂ)‖^2=(gap O gs x y false:ℝ)^2 := by
      rw [Complex.norm_intCast,sq_abs]
    rw [hz]
    have hpow : (((Real.sqrt 2)⁻¹)^(hcount gs))^2 = ((2:ℝ)^(hcount gs))⁻¹ := by
      rw [←pow_mul,Nat.mul_comm,pow_mul,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),inv_pow]
    rw [hpow,div_eq_mul_inv]
  rw [MeasureProb]
  simp_rw [hterm]
  rw [←Finset.sum_div,←squared_gaps]
  congr 1
  push_cast; rfl

end Qatlib.Papers.Influence26.OracleCompletion.SignedPaths
