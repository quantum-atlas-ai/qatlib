/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryLocalTerms
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryPropagationIndex

@[expose] public section

/-!
# Exact local stencils for the geometrical propagation Hamiltonian

[AharonovEtAl2007Adiabatic], Section 4.4.2, gives two diagonal
tests and the Hermitian pair of transfer terms at each clock
step. Each test and transfer uses its own one-site or nearest-
neighbor support on the actual six-state lattice.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- Lift a one-particle diagonal predicate as a stencil. -/
def siteTestTerm {n R : ℕ} (a : Site n R) (P : Particle → Prop) : LatticeTerm n R := by
  classical
  exact .site a (@basisProj Particle (fun p q => Classical.propDecidable (p = q)) P
    (fun p => Classical.propDecidable (P p)))

/-- Lift a neighboring diagonal predicate as a stencil. -/
def edgeTestTerm {n R : ℕ} (a b : Site n R) (e : GeometryEdge a b)
    (P : Particle × Particle → Prop) : LatticeTerm n R := by
  classical
  exact .edge a b e (@basisProj (Particle × Particle) (fun p q => Classical.propDecidable (p = q)) P
    (fun p => Classical.propDecidable (P p)))

/-- A site stencil has the same full physical diagonal test. -/
theorem site_test_full {n R : ℕ} (a : Site n R) (P : Particle → Prop) :
    letI := Classical.propDecidable
    (siteTestTerm a P).full = basisProj (fun w => P (w a)) := by
  unfold siteTestTerm
  exact lattice_projector_site a P

/-- An edge stencil has the same full physical diagonal test. -/
theorem edge_test_full {n R : ℕ} (a b : Site n R) (e : GeometryEdge a b)
    (P : Particle × Particle → Prop) :
    letI := Classical.propDecidable
    (edgeTestTerm a b e P).full = basisProj (fun w => P (w a, w b)) := by
  unfold edgeTestTerm
  exact lattice_projector_edge a b e P

/-- Use pointwise equivalence to identify two diagonal tests on the same basis. -/
private theorem test_projection_congr {I : Type} {P Q : I → Prop}
    {leftEq rightEq : DecidableEq I}
    {leftTest : DecidablePred P} {rightTest : DecidablePred Q}
    (h : ∀ x, P x ↔ Q x) :
    @basisProj I leftEq P leftTest = @basisProj I rightEq Q rightTest := by
  ext x y
  unfold basisProj
  have he : (x = y ∧ P x) ↔ (x = y ∧ Q x) :=
    and_congr_right (fun _ => h x)
  by_cases hm : x = y ∧ P x
  · rw [ite_eq_left hm, ite_eq_left (he.mp hm)]
  · rw [ite_eq_right hm, ite_eq_right (fun hq => hm (he.mpr hq))]

/-- A transfer and its adjoint on the same support form one local Hermitian stencil. -/
def LatticeTerm.symmetric {n R : ℕ} : LatticeTerm n R → LatticeTerm n R
  | .site a A => .site a (A + Aᴴ)
  | .edge a b e A => .edge a b e (A + Aᴴ)

/-- The symmetric local stencil is the physical forward matrix plus its adjoint. -/
theorem lattice_symmetric_full {n R : ℕ} (t : LatticeTerm n R) :
    t.symmetric.full = t.full + t.fullᴴ := by
  classical
  rw [← lattice_adjoint_full]
  cases t with
  | site a A =>
    ext x y
    simp only [LatticeTerm.symmetric, LatticeTerm.adjoint, Matrix.add_apply, lattice_site_entry]
    split_ifs <;> simp
  | edge a b e A =>
    ext x y
    simp only [LatticeTerm.symmetric, LatticeTerm.adjoint, Matrix.add_apply, lattice_edge_entry]
    split_ifs <;> simp

namespace DownwardStep

/-- For a nonfirst downward slot its predecessor is immediately above its changing site. -/
theorem previous_edge {n R : ℕ} (s : DownwardStep n R) (hp : 0 < s.row.val) :
    GeometryEdge s.prevSite s.site := by
  apply Or.inr
  refine ⟨rfl, ?_⟩
  change s.row.val = s.row.val - 1 + 1
  omega

/-- The next row of the downward sweep is the lower vertical neighbor. -/
theorem following_edge {n R : ℕ} (s : DownwardStep n R) (hn : s.row.val + 1 < n) :
    GeometryEdge s.site (s.nextSite hn) :=
  Or.inr ⟨rfl, rfl⟩

/-- The original downward before test on its smallest actual support. -/
def beforeStencil {n R : ℕ} (s : DownwardStep n R) : LatticeTerm n R :=
  if h : 0 < s.row.val then
    edgeTestTerm s.prevSite s.site (s.previous_edge h) (fun p => p.2.phase = .first ∧ p.1.phase = .second)
  else siteTestTerm s.site (fun p => p.phase = .first)

/-- The original downward after test on its smallest actual support. -/
def afterStencil {n R : ℕ} (s : DownwardStep n R) : LatticeTerm n R :=
  if h : s.row.val + 1 < n then
    edgeTestTerm s.site (s.nextSite h) (s.following_edge h) (fun p => p.1.phase = .second ∧ p.2.phase = .first)
  else siteTestTerm s.site (fun p => p.phase = .second)

/-- The before stencil equals the full before matrix on every physical basis word. -/
theorem before_stencil_full {n R : ℕ} (s : DownwardStep n R) :
    s.beforeStencil.full = s.beforeProjector := by
  classical
  by_cases h : 0 < s.row.val
  · rw [beforeStencil, dite_eq_left h, edge_test_full, beforeProjector]
    apply test_projection_congr
    intro w
    simp [BeforeTest, shapeOf, h]
  · rw [beforeStencil, dite_eq_right h, site_test_full, beforeProjector]
    apply test_projection_congr
    intro w
    simp [BeforeTest, shapeOf, h]

/-- The after stencil equals the full after matrix on every physical basis word. -/
theorem after_stencil_full {n R : ℕ} (s : DownwardStep n R) :
    s.afterStencil.full = s.afterProjector := by
  classical
  by_cases h : s.row.val + 1 < n
  · rw [afterStencil, dite_eq_left h, edge_test_full, afterProjector]
    apply test_projection_congr
    intro w
    simp [AfterTest, shapeOf, h]
  · rw [afterStencil, dite_eq_right h, site_test_full, afterProjector]
    apply test_projection_congr
    intro w
    simp [AfterTest, shapeOf, h]

/-- The signed matrix entries of the downward transfer before tensoring with spectators. -/
def transferStencil {n R : ℕ} (s : DownwardStep n R) (C : ArrangedCircuit n R) :
    LatticeTerm n R :=
  if h : 0 < s.row.val then
    .edge s.prevSite s.site (s.previous_edge h) (fun x y =>
      if x.1.phase = .second ∧ y.1.phase = .second ∧ x.2.phase = .second ∧ y.2.phase = .first
      then -(C.adjacent s.round s.row h).val (x.1.bit, x.2.bit) (y.1.bit, y.2.bit) else 0)
  else
    .site s.site (fun x y =>
      if x.phase = .second ∧ y.phase = .first then -(C.top s.round).val x.bit y.bit else 0)

/-- The downward matrix stencil equals the actual full transfer on the whole lattice. -/
theorem transfer_stencil_full {n R : ℕ} (s : DownwardStep n R) (C : ArrangedCircuit n R) :
    (s.transferStencil C).full = s.forwardTransfer C := by
  classical
  ext x y
  by_cases h : 0 < s.row.val
  · simp only [transferStencil, forwardTransfer, dite_eq_left h]
    let A : Matrix (Particle × Particle) (Particle × Particle) ℂ := fun p q =>
      if p.1.phase = .second ∧ q.1.phase = .second ∧ p.2.phase = .second ∧ q.2.phase = .first then
        -(C.adjacent s.round s.row h).val (p.1.bit, p.2.bit) (q.1.bit, q.2.bit) else 0
    change (LatticeTerm.edge s.prevSite s.site (s.previous_edge h) A).full x y = _
    rw [lattice_edge_entry s.prevSite s.site (s.previous_edge h) A x y]
    simp only [A, InteriorDownward.pairTransfer, shapeOf, ← ite_and]
    apply ite_congr
    · exact propext (by tauto)
    · intro _; rfl
    · intro _; rfl
  · simp only [transferStencil, forwardTransfer, dite_eq_right h]
    let A : Matrix Particle Particle ℂ := fun p q =>
      if p.phase = .second ∧ q.phase = .first then
        -(C.top s.round).val p.bit q.bit else 0
    change (LatticeTerm.site s.site A).full x y = _
    rw [lattice_site_entry s.site A x y]
    simp only [A, topTransfer, shapeOf, ← ite_and]
    apply ite_congr
    · exact propext (by tauto)
    · intro _; rfl
    · intro _; rfl

/-- The downward propagation contribution is a sum of three Hermitian physical stencils. -/
theorem propagation_stencils {n R : ℕ} (s : DownwardStep n R) (C : ArrangedCircuit n R) :
    (s.propagation C).mat =
      s.beforeStencil.full + s.afterStencil.full + (s.transferStencil C).symmetric.full := by
  rw [before_stencil_full, after_stencil_full, lattice_symmetric_full, transfer_stencil_full]
  change _ + _ + _ + _ = _
  rw [add_assoc (s.beforeProjector + s.afterProjector)]

end DownwardStep

namespace ReturnStep

/-- The old-column test uses a vertical neighboring pair. -/
theorem old_column_edge {n R : ℕ} (s : ReturnStep n R) (h : 1 < s.count) :
    GeometryEdge s.fromSite (s.lowerSite h) := Or.inr (s.lower_edge h)

/-- The new-column test uses a vertical neighboring pair. -/
theorem new_column_edge {n R : ℕ} (s : ReturnStep n R) (h : s.count < n) :
    GeometryEdge s.upperSite s.toSite := Or.inr (s.upper_edge h)

/-- The two sites of the movement form the horizontal neighbor pair. -/
theorem movement_edge {n R : ℕ} (s : ReturnStep n R) :
    GeometryEdge s.fromSite s.toSite := Or.inl s.horizontal_edge

/-- The old-column test of the original return step. -/
def beforeStencil {n R : ℕ} (s : ReturnStep n R) : LatticeTerm n R :=
  if h : 1 < s.count then
    edgeTestTerm s.fromSite (s.lowerSite h) (old_column_edge s h)
      (fun p => p.1.phase = .second ∧ p.2.phase = .dead)
  else siteTestTerm s.fromSite (fun p => p.phase = .second)

/-- The new-column test of the original return step. -/
def afterStencil {n R : ℕ} (s : ReturnStep n R) : LatticeTerm n R :=
  if h : s.count < n then
    edgeTestTerm s.upperSite s.toSite (new_column_edge s h)
      (fun p => p.2.phase = .first ∧ p.1.phase = .unborn)
  else siteTestTerm s.toSite (fun p => p.phase = .first)

/-- The return before stencil equals its full physical projector. -/
theorem before_stencil_full {n R : ℕ} (s : ReturnStep n R) :
    s.beforeStencil.full = s.beforeProjector := by
  classical
  by_cases h : 1 < s.count
  · rw [beforeStencil, dite_eq_left h, edge_test_full, beforeProjector]
    apply test_projection_congr
    intro w
    simp [BeforeTest, shapeOf, h]
  · rw [beforeStencil, dite_eq_right h, site_test_full, beforeProjector]
    apply test_projection_congr
    intro w
    simp [BeforeTest, shapeOf, h]

/-- The return after stencil equals its full physical projector. -/
theorem after_stencil_full {n R : ℕ} (s : ReturnStep n R) :
    s.afterStencil.full = s.afterProjector := by
  classical
  by_cases h : s.count < n
  · rw [afterStencil, dite_eq_left h, edge_test_full, afterProjector]
    apply test_projection_congr
    intro w
    simp [AfterTest, shapeOf, h]
  · rw [afterStencil, dite_eq_right h, site_test_full, afterProjector]
    apply test_projection_congr
    intro w
    simp [AfterTest, shapeOf, h]

/-- The signed forward movement on the actual horizontal edge. -/
def transferStencil {n R : ℕ} (s : ReturnStep n R) : LatticeTerm n R :=
  .edge s.fromSite s.toSite (movement_edge s) (fun x y =>
    if y.1.phase = .second ∧ y.2.phase = .unborn ∧ x.1.phase = .dead ∧ x.2.phase = .first ∧
      x.2.bit = y.1.bit then -1 else 0)

/-- The horizontal movement stencil equals the signed physical transfer on every word. -/
theorem transfer_stencil_full {n R : ℕ} (s : ReturnStep n R) :
    s.transferStencil.full = -s.forwardTransfer := by
  classical
  ext x y
  let A : Matrix (Particle × Particle) (Particle × Particle) ℂ := fun p q =>
    if q.1.phase = .second ∧ q.2.phase = .unborn ∧ p.1.phase = .dead ∧ p.2.phase = .first ∧
      p.2.bit = q.1.bit then -1 else 0
  change (LatticeTerm.edge s.fromSite s.toSite (movement_edge s) A).full x y = _
  rw [lattice_edge_entry s.fromSite s.toSite (movement_edge s) A x y]
  simp only [A, Matrix.neg_apply, forwardTransfer, ← ite_and, neg_ite, neg_zero]
  apply ite_congr
  · apply propext
    constructor
    · rintro ⟨hs, h1, h2, h3, h4, hb⟩
      exact ⟨hs, h1, h2, h3, h4, hb⟩
    · intro h
      exact ⟨h.spectator, h.fromSource, h.toSource, h.fromTarget, h.toTarget, h.bit⟩
  · intro _; rfl
  · intro _; rfl

/-- The return propagation contribution is a sum of three Hermitian physical stencils. -/
theorem propagation_stencils {n R : ℕ} (s : ReturnStep n R) :
    s.propagation.mat = s.beforeStencil.full + s.afterStencil.full + s.transferStencil.symmetric.full := by
  rw [before_stencil_full, after_stencil_full, lattice_symmetric_full, transfer_stencil_full,
    Matrix.conjTranspose_neg]
  change _ - _ - _ = _
  simp only [sub_eq_add_neg]
  rw [add_assoc (s.beforeProjector + s.afterProjector)]

end ReturnStep

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
