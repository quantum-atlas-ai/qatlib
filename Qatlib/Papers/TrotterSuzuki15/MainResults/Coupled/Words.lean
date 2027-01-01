/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Combine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting physical summand exponentials including inverse transformations
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

open UniformSpace (Completion)

/-- An allowed pulse on the common domain. Its generator must be
one of the specified physical summands. -/
def Pulse (S : Set (Operator D)) (G : Gate D) :=
  ∃ g : Flow D, g.gen ∈ S ∧ ∃ t : ℝ, G = g.act t

/-- A unitary on D is a product of at most n summand pulses. -/
def Written (S : Set (Operator D)) (n : ℕ) (G : Gate D) :=
  ∃ w : List (Gate D), w.length ≤ n ∧ (∀ F ∈ w, Pulse S F) ∧ w.prod = G

/-- A physical summand pulse on the Hilbert completion. The word
can choose any real time and the generator fixes its action uniquely. -/
def Physical (S : Set (Operator D)) (G : Gate (Completion D)) :=
  ∃ X ∈ S, ∃ t : ℝ, ∃! U, Generated X U ∧ (∀ v, Continuous (fun s => U s v)) ∧ G = U t

variable {S : Set (Operator D)} {n m : ℕ} {G F : Gate D}

/-- Extension to the completion keeps both the generator and
the signed time of the original pulse. -/
theorem Pulse.physical (h : Pulse S G) : Physical S (extend G) := by
  obtain ⟨g,hg,t,rfl⟩ := h
  exact ⟨g.gen,hg,t,fun s => extend (g.act s),
    ⟨g.generated,g.generated.continuous,rfl⟩,fun _ h => h.1.unique⟩

/-- Reversing a pulse only changes the sign of its duration. -/
theorem Pulse.inverse (h : Pulse S G) : Pulse S G⁻¹ := by
  obtain ⟨g,hg,t,rfl⟩ := h
  refine ⟨g,hg,-t,?_⟩
  apply LinearIsometryEquiv.ext
  intro v
  apply (g.act t).injective
  rw [LinearIsometryEquiv.inv_def,LinearIsometryEquiv.apply_symm_apply,← g.add,
    add_neg_cancel,g.zero]

/-- No pulses are needed for the identity. -/
theorem empty_word (S : Set (Operator D)) (n : ℕ) : Written S n 1 :=
  ⟨[],Nat.zero_le _,by simp,rfl⟩

/-- The upper bound on length can be enlarged. -/
theorem Written.mono (h : Written S n G) (hle : n ≤ m) : Written S m G := by
  obtain ⟨w,hw,ha,he⟩ := h
  exact ⟨w,hw.trans hle,ha,he⟩

/-- Application of F followed by G costs the sum of the two counts. -/
theorem Written.mul (hg : Written S n G) (hf : Written S m F) : Written S (n+m) (G*F) := by
  obtain ⟨w,hw,ha,rfl⟩ := hg
  obtain ⟨u,hu,hb,rfl⟩ := hf
  refine ⟨w++u,by rw [List.length_append];omega,?_,List.prod_append⟩
  intro A hA
  exact (List.mem_append.mp hA).elim (ha A) (hb A)

/-- The inverse word has identical cost and admissible factors. -/
theorem Written.inverse (hg : Written S n G) : Written S n G⁻¹ := by
  obtain ⟨w,hw,ha,rfl⟩ := hg
  refine ⟨(w.map fun x => x⁻¹).reverse,by simpa using hw,?_,(List.prod_inv_reverse w).symm⟩
  intro A hA
  obtain ⟨F,hF,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hA)
  exact (ha F hF).inverse

/-- Repeating the exact same word k times. -/
theorem Written.pow (hg : Written S n G) (k : ℕ) : Written S (k*n) (G^k) := by
  induction k with
  | zero => rw [pow_zero];exact empty_word _ _
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul hg

/-- The domain composition agrees with the product of the extended
unitaries on every domain input. -/
theorem coe_word (w : List (Gate D)) (v : D) :
    product (w.map extend) (v : Completion D) = (w.prod v : Completion D) := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,product,LinearIsometryEquiv.trans_apply,ih,extend_coe,List.prod_cons]
    rfl

/-- The charged word has an identical action on the entire
Hilbert completion, with no intermediate projections. -/
theorem Written.physical (h : Written S n G) :
    ∃ w : List (Gate (Completion D)), w.length ≤ n ∧
      (∀ F ∈ w, Physical S F) ∧ product w = extend G := by
  obtain ⟨w,hw,ha,rfl⟩ := h
  refine ⟨w.map extend,by simpa using hw,?_,?_⟩
  · intro F hF
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hF
    exact (ha A hA).physical
  have he : (fun z => product (w.map extend) z) = fun z => extend w.prod z :=
    Completion.ext (product (w.map extend)).continuous (extend w.prod).continuous
      fun v => by rw [coe_word,extend_coe]
  exact LinearIsometryEquiv.ext (congrFun he)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
