/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.PathCycle26.MainResults.PathContainment
import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# Redirecting a rooted cycle to a path

The graph construction of Cornelissen, Gilani, and Patro's Proposition 3.29
redirects every edge entering the root to a fresh sink. The two directions
below preserve vertex simplicity and length. They concern finite-length
witnesses and leave quantum oracle simulation separate.

<https://arxiv.org/html/2605.09017v2#S3.Thmtheorem29>
-/

namespace Qatlib.Papers.PathCycle26.MainResults

open Qatlib.Papers.PathCycle26.MainResults (DirWalk DirPathExact)

set_option autoImplicit false
set_option warningAsError true

variable {V : Type*}

/-- Redirect edges entering `s` to a new sink, represented by `none`. -/
def redirectIntoSink (A : V → V → Prop) (s : V) : Option V → Option V → Prop
  | some x, some y => A x y ∧ y ≠ s
  | some x, none => A x s
  | none, _ => False

/-- A cycle through `s` of length `k+1` consists of a simple directed prefix
of length `k` and a last edge returning to `s`. -/
def RootedCycle (A : V → V → Prop) (s : V) (k : ℕ) : Prop :=
  ∃ u, ∃ p : DirWalk A s u k, p.IsSimple ∧ A u s

/-- A walk that never enters the root can be lifted without changing any original vertex. -/
private theorem liftPrefix {A : V → V → Prop} (s : V) {x y : V} {n : ℕ}
    (p : DirWalk A x y n) (h : s ∉ p.verts.tail) :
    ∃ q : DirWalk (redirectIntoSink A s) (some x) (some y) n,
      q.verts = p.verts.map some := by
  induction p with
  | nil x => exact ⟨.nil (some x), rfl⟩
  | @cons x y z n e p ih =>
    have hs : s ∉ p.verts := by simpa only [DirWalk.verts_cons, List.tail_cons] using h
    have hy : y ≠ s := fun he => hs (he ▸ p.mem_verts_head)
    obtain ⟨q, hq⟩ := ih (fun hm => hs (List.tail_subset _ hm))
    have he : redirectIntoSink A s (some x) (some y) := And.intro e hy
    exact ⟨.cons he q, by simp only [DirWalk.verts_cons, List.map_cons, hq]⟩

/-- A walk ending at the fresh sink splits into an original prefix and a redirected last edge. -/
private theorem splitSink {A : V → V → Prop} (s : V) {x y : Option V} {n : ℕ}
    (p : DirWalk (redirectIntoSink A s) x y n) (hy : y = none) :
    match x with
    | none => n = 0
    | some x => ∃ k u, n = k + 1 ∧ ∃ q : DirWalk A x u k,
        A u s ∧ p.verts = q.verts.map some ++ [none] := by
  induction p with
  | nil x =>
    subst x
    rfl
  | @cons x y z n e p ih =>
    cases x with
    | none => exact False.elim e
    | some x =>
      cases y with
      | none =>
        have hz : n = 0 := ih hy
        subst n
        cases p
        exact ⟨0, x, rfl, .nil x, e, rfl⟩
      | some y =>
        obtain ⟨k, u, hk, q, he, hq⟩ := ih hy
        exact ⟨k + 1, u, by omega, .cons e.1 q, he,
          by simp only [DirWalk.verts_cons, List.map_cons, List.cons_append, hq]⟩

/-- The redirected graph contains the requested simple path exactly when the
original graph contains the rooted cycle, as in Proposition 3.29. -/
theorem rootedCycle_iff_sinkPath (A : V → V → Prop) (s : V) (k : ℕ) :
    RootedCycle A s k ↔ DirPathExact (redirectIntoSink A s) (some s) none (k + 1) := by
  have hsome : Function.Injective (@Option.some V) := fun _ _ h => Option.some.inj h
  constructor
  · rintro ⟨u, p, hp, he⟩
    have ht : s ∉ p.verts.tail := by
      cases p with
      | nil _ => simp
      | cons e q =>
        simp only [DirWalk.IsSimple, DirWalk.verts_cons, List.nodup_cons] at hp
        simpa only [DirWalk.verts_cons, List.tail_cons] using hp.1
    obtain ⟨q, hq⟩ := liftPrefix s p ht
    have hlast : redirectIntoSink A s (some u) none := he
    refine ⟨q.snoc hlast, ?_⟩
    rw [DirWalk.IsSimple, DirWalk.verts_snoc q hlast, hq, List.nodup_append']
    refine ⟨(List.nodup_map_iff hsome).2 hp, List.nodup_singleton _, ?_⟩
    intro x hx hlast
    simp only [List.mem_singleton] at hlast
    subst x
    simp at hx
  · rintro ⟨p, hp⟩
    obtain ⟨n, u, hn, q, he, hq⟩ := splitSink s p rfl
    have hkn : n = k := by omega
    subst n
    refine ⟨u, q, ?_, he⟩
    rw [DirWalk.IsSimple, hq] at hp
    exact (List.nodup_map_iff hsome).1 hp.of_append_left

end Qatlib.Papers.PathCycle26.MainResults
