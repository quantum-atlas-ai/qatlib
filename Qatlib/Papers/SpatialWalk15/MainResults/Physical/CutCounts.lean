/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.PartnerCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A recurrence between the labelled counts at adjacent cut sizes

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Boundary
open Regular Forest

variable {V : Type} [Fintype V] [DecidableEq V] {G A : SimpleGraph V} {S T U : Finset V}
variable {i u v w x y : V} {k r n m j s l t L : ℕ} {a b c d h p q ε δ : ℝ}


/-- All k-regular labelled graphs with a cut of size j at S. -/
def stratum (k : ℕ) (S : Finset V) (j : ℕ) :=
  (family V k).filter fun G => cut G S = j

/-- Conditions on the underlying graph of a switching record. -/
theorem in_stratum : G ∈ stratum k S j ↔ UniformDegree G k ∧ cut G S = j := by
  rw [stratum,Finset.mem_filter,in_family]

/-- A graph with a marked pair of oriented edges. -/
abbrev Entry (V : Type) := Σ _ : SimpleGraph V, EdgePair V

/-- All marked input graphs at a fixed cut size. -/
def inputs (k : ℕ) (S : Finset V) (j : ℕ) : Finset (Entry V) :=
  (stratum k S j).sigma (fun G => moves G S)

/-- All marked graphs with two crossing edges at a fixed cut size.
Repeated choices are allowed for an upper bound. -/
def outputs (k : ℕ) (S : Finset V) (j : ℕ) : Finset (Entry V) :=
  (stratum k S j).sigma (fun G => (arrows G S Sᶜ).sigma (fun _ => arrows G S Sᶜ))

/-- Switch the graph and record the inserted edges with the S
endpoint first. -/
def send : Entry V → Entry V
  | ⟨G,⟨(u,v),(x,y)⟩⟩ => ⟨swapped G u v x y,⟨(u,x),(v,y)⟩⟩

/-- The switch gives an injection into the records at size j+2. -/
theorem record_bound (k : ℕ) (S : Finset V) (j : ℕ) :
    (inputs k S j).card ≤ (outputs k S (j+2)).card := by
  apply Finset.card_le_card_of_injOn send
  · rintro ⟨G,⟨⟨u,v⟩,⟨x,y⟩⟩⟩ h
    simp only [Finset.mem_coe,inputs,Finset.mem_sigma,in_stratum,mem_moves] at h
    obtain ⟨⟨hg,hj⟩,hm⟩ := h
    obtain ⟨hu,hv,_⟩ := mem_arrows.mp hm.left
    obtain ⟨hx,hy,_⟩ := partner_iff.mp hm.right
    have ha := hm.valid.new_edges
    simp only [Finset.mem_coe,send,outputs,Finset.mem_sigma,in_stratum,mem_arrows,
      Finset.mem_compl]
    exact ⟨⟨hm.valid.regular hg,by rw [hm.increase,hj]⟩,⟨hu,hx,ha.1⟩,hv,hy,ha.2⟩
  rintro ⟨G,⟨⟨u,v⟩,⟨x,y⟩⟩⟩ hg ⟨A,⟨⟨u',v'⟩,⟨x',y'⟩⟩⟩ ha he
  have h₁ : Pair G S u v x y := mem_moves.mp (Finset.mem_sigma.mp hg).2
  have h₂ : Pair A S u' v' x' y' := mem_moves.mp (Finset.mem_sigma.mp ha).2
  have hu : u = u' := congrArg (fun p : Entry V => p.2.1.1) he
  have hv : v = v' := congrArg (fun p : Entry V => p.2.2.1) he
  have hx : x = x' := congrArg (fun p : Entry V => p.2.1.2) he
  have hy : y = y' := congrArg (fun p : Entry V => p.2.2.2) he
  subst u' v' x' y'
  have h : G = A := h₁.valid.injective h₂.valid (congrArg Sigma.fst he)
  subst A
  rfl

/-- Exact number of possible output records at a fixed cut size. -/
theorem outputs_count (k : ℕ) (S : Finset V) (j : ℕ) :
    (outputs k S j).card = (stratum k S j).card*j^2 := by
  have he (G : SimpleGraph V) (h : G ∈ stratum k S j) :
      ((arrows G S Sᶜ).sigma (fun _ => arrows G S Sᶜ)).card = j^2 := by
    have ht : (arrows G S Sᶜ).card = j := (in_stratum.mp h).2
    rw [Finset.card_sigma,Finset.sum_const,smul_eq_mul,ht,sq]
  rw [outputs,Finset.card_sigma,Finset.sum_congr rfl he,Finset.sum_const,smul_eq_mul]

/-- The finite lower-to-upper recurrence, obtained solely by
counting simple labelled graphs. -/
theorem recurrence (k : ℕ) (S : Finset V) (j : ℕ) :
    (stratum k S j).card*((S.card*k-j)*((Fintype.card V-S.card)*k-j-2*k^2)) ≤
      (stratum k S (j+2)).card*(j+2)^2 := by
  rw [← outputs_count]
  refine le_trans ?_ (record_bound k S j)
  have hh (G : SimpleGraph V) (h : G ∈ stratum k S j) :=
    moves_count (in_stratum.mp h).1 (in_stratum.mp h).2
  have hs := Finset.sum_le_sum hh
  rw [Finset.sum_const,smul_eq_mul] at hs
  rw [inputs,Finset.card_sigma]
  exact hs

end Boundary

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
