/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.PhysicalContact
public import Qatlib.Papers.RiemannQITE25.MainResults.FlagAddress

@[expose] public section

/-!
# Restricting the final detection test to a physical triple

Two pair operations confined to three wires have a matrix on those
wires independent of all spectators. For each address one can choose
a nonvanishing spectator entry from the actual output. No untouched
register is assumed to carry the same bits at different addresses.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.ContactSplit

open Matrix WireSeparation FlagLayers FlagObstruction FlagLimit PhysicalContact FlagAddress
open Qatlib.Foundations.PureStateMath

variable {W : Type} [Fintype W] [DecidableEq W] {a b t : W}

/-- Addresses on all wires outside the selected triple. -/
abbrev Rest (a b t : W) := Bits ↥(({a,b,t} : Finset W)ᶜ)

/-- Projection to the untouched wires. -/
def outside (a b t : W) (x : Bits W) : Rest a b t := fun i => x i

/-- The original wire coordinates are a product of the three relevant
bits and all other bits. -/
def split (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    Bits W ≃ (Pair × Bool) × Rest a b t where
  toFun x := (PhysicalContact.read a b t x,outside a b t x)
  invFun z i := if h : i ∈ ({a,b,t} : Finset W)ᶜ then z.2 ⟨i,h⟩
    else if i = a then z.1.1.1 else if i = b then z.1.1.2 else z.1.2
  left_inv x := by
    funext i
    by_cases hi : i ∈ ({a,b,t} : Finset W)ᶜ
    · simp only [hi, ↓reduceDIte, outside]
    · simp only [hi, ↓reduceDIte]
      simp only [Finset.mem_compl,not_not,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> simp [PhysicalContact.read,hab.symm,hat.symm,hbt.symm]
  right_inv z := by
    refine Prod.ext ?_ ?_
    · simp [PhysicalContact.read,hab.symm,hat.symm,hbt.symm]
    · funext i
      simp only [outside, i.property, ↓reduceDIte]

private def other (a b t : W) (g : Gate W) :
    Matrix (Rest a b t) (Rest a b t) ℂ :=
  Matrix.of fun y x => ∏ i : ↥(({a,b,t} : Finset W)ᶜ), (g.rest i).val (y i) (x i)

private theorem one (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    {g : Gate W} (hg : Legal g) (h : endpoints g ⊆ {a,b,t}) :
    ∃ L : Layer, action g =
      (TensorGate (layer L) (other a b t g)).submatrix (split hab hat hbt) (split hab hat hbt) := by
  obtain ⟨L,hL⟩ := restrict hab hat hbt hg h
  refine ⟨L,?_⟩
  ext y x
  rw [hL, submatrix_apply, tensorGate_apply]
  change _ = layer L (PhysicalContact.read a b t y) (PhysicalContact.read a b t x) * other a b t g _ _
  congr 1
  exact (Finset.prod_attach ({a,b,t} : Finset W)ᶜ (fun i => (g.rest i).val (y i) (x i))).symm

/-- The full two-layer matrix admits a three-wire factor and a spectator
factor for every ordering of the two physical pairs. -/
theorem product (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    {g h : Gate W} (hg : Legal g) (hh : Legal h)
    (hg' : endpoints g ⊆ {a,b,t}) (hh' : endpoints h ⊆ {a,b,t}) :
    ∃ (P Q : Layer) (D : Matrix (Rest a b t) (Rest a b t) ℂ), ∀ y x,
      (action h * action g) y x =
        (layer Q * layer P) (PhysicalContact.read a b t y) (PhysicalContact.read a b t x) *
        D (outside a b t y) (outside a b t x) := by
  obtain ⟨P,hp⟩ := one hab hat hbt hg hg'
  obtain ⟨Q,hq⟩ := one hab hat hbt hh hh'
  refine ⟨P,Q,other a b t h * other a b t g,?_⟩
  intro y x
  rw [hp,hq,Matrix.submatrix_mul_equiv,tensorGate_mul,submatrix_apply,tensorGate_apply]
  rfl

variable {I : Type} [Fintype I] [DecidableEq I]
variable {x : Finset I → Bits W} {M : Map W}

omit [DecidableEq I] in
private theorem observer (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (hr : Recognizes x t M) (hz : ∀ z, x z t = false)
    {L : Operator} {D : Matrix (Rest a b t) (Rest a b t) ℂ}
    (he : ∀ y z, M y z = L (PhysicalContact.read a b t y) (PhysicalContact.read a b t z) *
      D (outside a b t y) (outside a b t z))
    (z : Finset I) (p : Pair)
    (h : slices L true p (x z a,x z b) ≠ 0) : z = Finset.univ := by
  obtain ⟨y,hy⟩ := hr.1 z
  rw [he] at hy
  let u := (split hab hat hbt).symm ((p,true), outside a b t y)
  have hu : (PhysicalContact.read a b t u, outside a b t u) = ((p,true), outside a b t y) :=
    (split hab hat hbt).apply_symm_apply _
  obtain ⟨hu₁,hu₂⟩ := Prod.mk.inj hu
  refine hr.2.1 z u ?_ (congrArg Prod.snd hu₁)
  rw [he,hu₁,hu₂]
  refine mul_ne_zero ?_ (right_ne_zero_of_mul hy)
  rw [PhysicalContact.read,hz]
  exact h

/-- A three-wire factor would have to pass the two-label detection test,
even with extra copies of control data elsewhere in the register. -/
theorem restrict_detection (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (hl : Labels x) (hz : ∀ z, x z t = false) (hr : Recognizes x t M)
    {L : Operator} {D : Matrix (Rest a b t) (Rest a b t) ℂ}
    (he : ∀ y z, M y z = L (PhysicalContact.read a b t y) (PhysicalContact.read a b t z) *
      D (outside a b t y) (outside a b t z)) :
    Detects (slices L) := by
  obtain ⟨y,hy,ht⟩ := hr.2.2
  rw [he,PhysicalContact.read,PhysicalContact.read,ht,hz] at hy
  have hit : slices L true (y a,y b) (x Finset.univ a,x Finset.univ b) ≠ 0 :=
    left_ne_zero_of_mul hy
  have obs := observer hab hat hbt hr hz he
  obtain ⟨hp,reach⟩ := all_pairs hl a b (fun z h₁ h₂ => obs z (y a,y b) (by rw [h₁,h₂]; exact hit))
  rw [hp] at hit
  have clean (z : Finset I) (hz' : z ≠ Finset.univ) (p : Pair) :
      slices L true p (x z a,x z b) = 0 :=
    by_contra fun h => hz' (obs z p h)
  refine ⟨?_,⟨_,hit⟩,?_⟩
  · intro u hu p
    obtain ⟨z,rfl⟩ := reach u
    exact clean z (fun h => hu (h ▸ hp)) p
  · obtain ⟨z,hz'⟩ := reach (false,false)
    have hn : z ≠ Finset.univ := by
      intro eq
      rw [eq,hp] at hz'
      contradiction
    obtain ⟨u,hu⟩ := hr.1 z
    have hu' : u t = false := Bool.eq_false_iff.mpr fun ht' => hn (hr.2.1 z u hu ht')
    rw [he,PhysicalContact.read,PhysicalContact.read,hu',hz,hz'] at hu
    exact ⟨(u a,u b),left_ne_zero_of_mul hu⟩

end Qatlib.Papers.RiemannQITE25.MainResults.ContactSplit
