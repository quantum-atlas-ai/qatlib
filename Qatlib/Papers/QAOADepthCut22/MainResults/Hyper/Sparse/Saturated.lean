/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Preserve

@[expose] public section

/-!
# Saturating exactly the part of the graph used by a fixed depth

Each attachment fills every old site up to the common degree bound.
After p rounds all old light cones have full internal degrees.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Regular

variable {V E W F : Type} {H : E → Finset V} {A : F → Finset W}
  {ι : V ↪ W} {σ : E ↪ F}
  [DecidableEq W] [Fintype F] [DecidableEq F]
  [DecidableEq V] [Fintype E] [DecidableEq E] {p t D : ℕ}

/-- All sites incident on an edge have degree at most D+1. -/
def capped (H : E → Finset V) (D : ℕ) :=
  ∀ v, (starAt H v).card ≤ D+1

/-- The degree is saturated on all fronts strictly before depth p. -/
def full (H : E → Finset V) (r : E) (D p : ℕ) :=
  ∀ t < p, ∀ v ∈ vertices H r t, (starAt H v).card = D+1

/-- Simultaneous degree completion at every vertex of the old graph. -/
structure Fill (H : E → Finset V) (A : F → Finset W) (ι : V ↪ W) (σ : E ↪ F)
    (D : ℕ) : Prop extends Pendant H A ι σ where
  /-- The new degree at any old site equals the target degree. -/
  exact_degree : ∀ v, (starAt A (ι v)).card = D+1
  /-- An extra edge at an old site consumes a free slot. -/
  space : ∀ {f}, f ∉ Set.range σ → ∀ {v}, ι v ∈ A f → (starAt H v).card < D+1

namespace Fill

variable (P : Fill H A ι σ D) (r : E)
include P

/-- No private site appears before an old site that had free slots. -/
theorem before (h : full H r D p) (ht : t ≤ p)
    {w : W} (hw : w ∈ vertices A (σ r) t) : w ∈ Set.range ι := by
  obtain ⟨e,he,hwe⟩ := (mem_vertices _ _).mp hw
  have hold : e ∈ Set.range σ := by
    clear hw hwe
    induction t generalizing e with
    | zero =>
      have he' : e = σ r := by simpa [edges] using he
      exact ⟨r,he'.symm⟩
    | succ t ih =>
      by_contra hn
      obtain ⟨u,hu,hue⟩ := (mem_next _ _).mp he
      obtain ⟨f,hf,huf⟩ := (mem_vertices _ _).mp hu
      obtain ⟨g,rfl⟩ := ih (by omega) f hf
      obtain ⟨v,rfl⟩ := P.toPendant.origin huf
      exact (P.space hn hue).ne (h t ht v ((P.toPendant.vertex r t v).mp hu))
  obtain ⟨f,rfl⟩ := hold
  exact P.toPendant.origin hwe

/-- A single layer of fresh edges adds one more full round. -/
theorem advance (h : full H r D p) : full A (σ r) D (p+1) := by
  intro t ht w hw
  obtain ⟨v,rfl⟩ := P.before r h (by omega : t ≤ p) hw
  exact P.exact_degree v

end Fill

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
