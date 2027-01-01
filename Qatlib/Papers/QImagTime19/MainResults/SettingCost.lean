/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.PauliGrouping

/-!
# Sparse QITE readout from full outcome distributions

A bound on the number of generator words incident at each site gives
a linear-in-domain-size number of product measurement settings. In
contrast, the number of requested Pauli expectations is generally
larger. These are sufficient bounds for the model on p. 2 of
arXiv:1901.07653v3, without quantifying repetitions, preparation, or
the error introduced by truncating the generator family.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.SettingCost

open PauliWords PauliProducts SparseFit PauliGrouping PauliSetting RealFit FitDirection

variable {d p r : ℕ} {W : Finset (Word d)}

/-- If the domain has at most a times C^s qubits, the number of distinct
requested expectations is bounded by a fixed coefficient times C^(2sp).
Here C is an integer length bound, and B is the term expansion. -/
theorem request_power {a C s : ℕ} (hd : 0 < d) (hs : d ≤ a * C^s)
    (hp : Sparse p W) (B : Finset (Word d)) :
    (requests W B).card ≤ 2 * (1+B.card) * (5*a)^(2*p) * C^(2*s*p) := by
  let z := (d*4 + 1)^p
  have hz : 1 ≤ z := by unfold z; exact Nat.one_le_pow _ _ (by omega)
  have hz' : z ≤ (5*a*C^s)^p := by
    apply Nat.pow_le_pow_left
    rw [Nat.mul_assoc]
    omega
  refine (polynomial hp B).trans ?_
  calc
    _ ≤ (2*z)*((1+B.card)*z) := by
      apply Nat.mul_le_mul
      · omega
      · rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hz) _
    _ = 2 * (1+B.card) * z^2 := by ring
    _ ≤ 2 * (1+B.card) * ((5*a*C^s)^p)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz' _)
    _ = _ := by
      rw [← pow_mul, mul_comm p 2, mul_pow, ← pow_mul, show s * (2 * p) = 2*s*p by ring]
      simp only [Nat.mul_assoc]

/-- Number of basis settings for the Gram block and the term products. -/
def budget (d p r b : ℕ) := 2*p*(2*r*(d*r+2)) + 1 + (d*r+2)*b

/-- The explicit bound is linear in p times the domain size when site incidence
and the number of Hamiltonian words are bounded. -/
theorem linear (hd : 0 < d) (hp : 0 < p) (r b : ℕ) :
    budget d p r b ≤ ((4*r+b+1)*(r+2))*(p*d) := by
  have h₁ : d*r + 2 ≤ (r+2)*d := by rw [Nat.add_mul,Nat.mul_comm r d]; omega
  have h₂ : b ≤ p*b := Nat.le_mul_of_pos_left b hp
  have h₃ : 1 ≤ p*(d*r+2) := Nat.succ_le_of_lt (Nat.mul_pos hp (by omega))
  calc
    _ ≤ 2*p*(2*r*(d*r+2)) + p*(d*r+2) + (d*r+2)*(p*b) :=
      Nat.add_le_add (Nat.add_le_add_left h₃ _) (Nat.mul_le_mul_left _ h₂)
    _ = ((4*r+b+1)*p)*(d*r+2) := by ring
    _ ≤ ((4*r+b+1)*p)*((r+2)*d) := Nat.mul_le_mul_left _ h₁
    _ = _ := by ring

/-- One setting per color for the Gram products, and at most one per
remaining Hamiltonian product. This construction is independent of the input. -/
theorem cover (hp : Sparse p W) (hr : Incidence W r) (B : Finset (Word d)) :
    ∃ A : Finset (Word d), A.card ≤ budget d p r B.card ∧
      ∀ w ∈ requests W B, ∃ a ∈ A, Reads a w := by
  obtain ⟨G,hG,hg⟩ := palette (sparse_pairs hp) (incident_pairs hr)
  let K := ((insert 0 W) ×ˢ B).image fun e => combine e.1 e.2
  have hw : W.card + 1 ≤ d*r + 2 := Nat.add_le_add_right (PauliGrouping.count hr) 1
  have hk : K.card ≤ (d*r+2)*B.card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul_right _ ((Finset.card_insert_le _ _).trans hw)
  refine ⟨G ∪ K,(Finset.card_union_le _ _).trans (Nat.add_le_add ?_ hk),?_⟩
  · exact hG.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw)) _)
  intro w hw
  obtain ⟨⟨u,v⟩,h,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp h
  rcases Finset.mem_union.mp hv with hv|hv
  · obtain ⟨a,ha,hd⟩ := hg _ (Finset.mem_image.mpr
      ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩,rfl⟩)
    exact ⟨a,Finset.mem_union_left _ ha,hd⟩
  · have hk : combine u v ∈ K :=
      Finset.mem_image.mpr ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩,rfl⟩
    exact ⟨_,Finset.mem_union_right _ hk, fun _ => Or.inr rfl⟩

/-- At bounded site incidence the full distributions in these single-site
bases suffice to determine the selected complex Gram entries, first-order
normalizer data, and every term right side with a supplied normalizer. -/
theorem grouped (hd : 0 < d) (hp : 0 < p) (hw : Sparse p W) (hr : Incidence W r)
    (B : Finset (Word d)) :
    ∃ A : Finset (Word d), A.card ≤ ((4*r+B.card+1)*(r+2))*(p*d) ∧
      ∀ ψ φ : State (Basis d), (∀ a ∈ A, probability a ψ = probability a φ) →
      ∀ b : Word d → ℂ,
        inner ℂ ψ (act (term B b) ψ) = inner ℂ φ (act (term B b) φ) ∧
        (∀ u ∈ W, ∀ v ∈ W, gram op ψ u v = gram op φ u v) ∧
        ∀ c, ∀ u ∈ W, mainRhs op ψ (term B b) c u = mainRhs op φ (term B b) c u := by
  obtain ⟨A,ha,hcover⟩ := cover hw hr B
  refine ⟨A,ha.trans (linear hd hp _ _),?_⟩
  intro ψ φ he b
  apply recover
  intro w hv
  obtain ⟨a,ha,hreads⟩ := hcover w hv
  rw [readout hreads, readout hreads, he a ha]

end Qatlib.Papers.QImagTime19.MainResults.SettingCost
