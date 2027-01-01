/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Schedule

@[expose] public section

/-!
# A single integer evaluation per output slot
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open Optimization
open scoped Classical

variable {K ι : Type} {t : ι → Record (Counts K)} {n : ℕ}

/-- Fill a dense array in order. Each expression evaluator returns
its coefficient pair and its charged work in a single call. -/
def fill : (n : ℕ) → (Fin n → (ℤ × ℕ) × ℕ) → (Fin n → ℤ × ℕ) × ℕ
  | 0,_ => (Fin.elim0,0)
  | n+1,f =>
    let z := f 0
    let a := fill n (fun j => f j.succ)
    (Fin.cons z.1 a.1,z.2+a.2)

/-- The values and total cost of that single traversal. -/
theorem fill_spec (f : Fin n → (ℤ × ℕ) × ℕ) :
    fill n f = (fun i => (f i).1,∑ i, (f i).2) := by
  induction n with
  | zero =>
    exact Prod.ext (funext fun i => Fin.elim0 i) (by simp [fill])
  | succ n ih =>
    rw [fill,ih,Fin.sum_univ_succ]
    refine Prod.ext ?_ rfl
    funext i
    cases i using Fin.cases <;> simp

/-- Any fixed numbering of the coefficient slots gives a finite
output program. Each slot uses just one integer expression and a
constant positive denominator for a correctly compiled machine. -/
def materialize (m : Machine t) (e : Fin n ≃ Slot t) (w : K → ℕ) :=
  let r := fill n (fun j =>
    let a := Arithmetic.run w (m (e j)).1
    ((a.1,(m (e j)).2),a.2))
  (r.1 ∘ e.symm,r.2)

/-- The single evaluation per slot implements the same coefficient
array and operation count, independently of numbering. -/
theorem materialize_eq [Fintype ι] (m : Machine t) (e : Fin n ≃ Slot t) (w : K → ℕ) :
    materialize m e w = produce m w := by
  rw [materialize,fill_spec]
  refine Prod.ext ?_ ?_
  · funext i
    simp only [Function.comp_apply,Equiv.apply_symm_apply,produce]
  exact e.sum_comp (fun s => (Arithmetic.run w (m s).1).2)

/-- A record of d signs can be stored with exactly 3^d Boolean
entries. The table and numbering are chosen at compile time. -/
theorem finite_table {R : Type} [CommRing R] (r : Record R) :
    ∃ (e : (Fin r.1 → Ordering) ≃ Fin (3^r.1)) (b : Fin (3^r.1) → Bool),
      ∀ f, b (e f) = r.2.2 f := by
  have h : Fintype.card (Fin r.1 → Ordering) = 3^r.1 := by
    rw [Fintype.card_fun,Fintype.card_fin,show Fintype.card Ordering = 3 by decide]
  let e := Fintype.equivFinOfCardEq h
  exact ⟨e,r.2.2 ∘ e.symm,fun f => by simp⟩

variable {p D : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [Fintype G.edgeSet] (hd : ∀ i, G.degree i ≤ D+1)
  [Fintype (Kind (2 * widthSum D p))]

/-- The emitted array of integer pairs has a unique simultaneous
interpretation. Reading this array gives an exact maximizer of the
original measured mean for every ordering of the output slots. -/
theorem emitted_optimum
    (e : Fin n ≃ Slot (templates (catalogue p (2 * widthSum D p)))) :
    let P := catalogue p (2 * widthSum D p)
    let r := materialize (machine P) e (Accounting.count hd p).1.2
    let data := interpret (templates P) r.1
    r.2 = instructions (machine P) ∧
    (∃! x, Reads data x) ∧
      ∀ x, Reads data x → decode x ∈ box p ∧
        (instanceOf G).mean (decode x).1 (decode x).2 = maximum (instanceOf G) p := by
  simp only [materialize_eq]
  exact ⟨produced_work _ _,graph_unique hd,fun _ hx => (graph_exact hd hx).2⟩

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
