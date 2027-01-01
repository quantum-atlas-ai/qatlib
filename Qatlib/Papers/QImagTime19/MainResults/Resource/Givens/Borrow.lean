/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Toggle

@[expose] public section

/-!
# An explicit control flag with one borrowed wire

Split the controls into two halves. Each chain uses the other half to
supply borrowed wires. Four applications give the conjunction while
restoring the extra borrowed bit by `noWork_dirty_and_combine`. The
small cases up to two controls use a direct fixed gate template.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Givens

open Matrix
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath (Reg bitVecEquiv)
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.GateVocab

open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CircuitImpl.MultiControl

variable {N : ℕ} {m : ℕ} {c w : ℕ → Fin N} {s t : Fin N}

/-- Compute the flag by alternating two fixed gate tables. -/
def toggle (c : ℕ → Fin N) (s t : Fin N) (m : ℕ) : List (ReflectionGate N) :=
  if m ≤ 2 then chain c (fun _ => s) t m else
  let a := (m+1)/2
  let b := m/2
  let xs := chain c (fun i => c (a+i)) s a
  let ys := chain (fun i => if i < b then c (a+i) else s) c t (b+1)
  xs ++ ys ++ xs ++ ys

private theorem extend_injective {a b : ℕ} (hm : a+b = m)
    (hc : Set.InjOn c (Set.Iio m)) (hcs : ∀ i < m, c i ≠ s) :
    Set.InjOn (fun i => if i < b then c (a+i) else s) (Set.Iio (b+1)) := by
  intro i hi j hj he
  change i < b+1 at hi
  change j < b+1 at hj
  dsimp only at he
  split_ifs at he with hi' hj' hj'
  · have heq : a+i = a+j := hc (show a+i < m by omega) (show a+j < m by omega) he
    omega
  · exact (hcs (a+i) (by omega) he).elim
  · exact (hcs (a+j) (by omega) he.symm).elim
  · omega

/-- The extra wire `s` is restored for both initial values, and all
gates belong to the fixed vocabulary. -/
theorem toggle_spec (hc : Set.InjOn c (Set.Iio m)) (hcs : ∀ i < m, c i ≠ s)
    (hct : ∀ i < m, c i ≠ t) (hst : s ≠ t) :
    let gs := toggle c s t m
    reflectionLegal gs ∧ gs.length ≤ 120*(m+1)+4 ∧
      ∀ x : Reg N, Run 1 (reflectionCompile gs) (Ket x) =
        Ket (Function.update x t (x t ^^ noWorkPrefixAnd (fun i => x (c i)) m)) := by
  rw [toggle]
  split
  · obtain ⟨hl,hb,ha⟩ := chain_spec (w := fun _ => s) hc
      (by intro i hi; change i < m-2 at hi; omega) (by intro i hi j hj; omega)
      hct (by intro j hj; omega)
    exact ⟨hl,hb.trans (by omega),ha⟩
  let a := (m+1)/2
  let b := m/2
  let d := fun i => c (a+i)
  let f := fun i => if i < b then d i else s
  let xs := chain c d s a
  let ys := chain f c t (b+1)
  have hm : a+b = m := by dsimp [a,b]; omega
  have hbal : b ≤ a ∧ a ≤ b+1 := by dsimp [a,b]; omega
  have hd : Set.InjOn d (Set.Iio (a-2)) := by
    intro i hi j hj he
    change i < a-2 at hi
    change j < a-2 at hj
    exact Nat.add_left_cancel (hc (show a+i < m by omega) (show a+j < m by omega) he)
  have hcd : ∀ i < a, ∀ j < a-2, c i ≠ d j := by
    intro i hi j hj he
    have : i = a+j := hc (show i < m by omega) (show a+j < m by omega) he
    omega
  have hfc : ∀ i < b+1, ∀ j < b+1-2, f i ≠ c j := by
    intro i hi j hj
    dsimp only [f]
    split
    · intro he
      have : a+i = j := hc (show a+i < m by omega) (show j < m by omega) he
      omega
    · exact (hcs j (by omega)).symm
  have hft : ∀ i < b+1, f i ≠ t := by
    intro i hi
    dsimp only [f]
    split
    · exact hct _ (by omega)
    · exact hst
  obtain ⟨hx,hxl,hxa⟩ := chain_spec (hc.mono (Set.Iio_subset_Iio (by omega))) hd hcd
    (fun i hi => hcs i (by omega)) (fun i hi => hcs (a+i) (by omega))
  obtain ⟨hy,hyl,hya⟩ := chain_spec (extend_injective hm hc hcs)
    (hc.mono (Set.Iio_subset_Iio (by omega))) hfc hft (fun i hi => hct i (by omega))
  change reflectionLegal (xs ++ ys ++ xs ++ ys) ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · simp only [reflectionLegal_append]
    exact ⟨⟨⟨hx,hy⟩,hx⟩,hy⟩
  · change (xs ++ ys ++ xs ++ ys).length ≤ _
    change xs.length ≤ _ at hxl
    change ys.length ≤ _ at hyl
    simp only [List.length_append]
    omega
  let A := fun x : Reg N => noWorkPrefixAnd (fun i => x (c i)) a
  let B := fun x : Reg N => noWorkPrefixAnd (fun i => x (d i)) b
  have hA (x : Reg N) (v : Bool) :
      A (Function.update x s v) = A x ∧ A (Function.update x t v) = A x :=
    ⟨prefix_update (fun i hi => hcs i (by omega)) x v,
      prefix_update (fun i hi => hct i (by omega)) x v⟩
  have hB (x : Reg N) (v : Bool) :
      B (Function.update x s v) = B x ∧ B (Function.update x t v) = B x :=
    ⟨prefix_update (c := d) (fun i hi => hcs (a+i) (by omega)) x v,
      prefix_update (c := d) (fun i hi => hct (a+i) (by omega)) x v⟩
  have hY (x : Reg N) : Run 1 (reflectionCompile ys) (Ket x) =
      Ket (Function.update x t (x t ^^ (B x && x s))) := by
    have hh : noWorkPrefixAnd (fun i => x (f i)) b = B x :=
      prefix_eq (fun i hi => by simp only [f, ite_eq_left hi])
    change Run 1 (reflectionCompile (chain f c t (b+1))) (Ket x) = _
    change ∀ y, Run 1 (reflectionCompile (chain f c t (b+1))) (Ket y) =
      Ket (Function.update y t (y t ^^ noWorkPrefixAnd (fun i => y (f i)) (b+1))) at hya
    rw [hya, noWorkPrefixAnd_succ, hh, show f b = s by simp [f]]
  intro x
  change Run 1 (reflectionCompile (xs ++ ys ++ xs ++ ys)) (Ket x) = _
  rw [noWork_dirty_and_combine s t hst A B hA hB xs ys hxa hY x]
  congr 2
  rw [← hm]
  simp [A,B,d,noWorkPrefixAnd,List.range_add,List.all_map,Function.comp_def]

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
