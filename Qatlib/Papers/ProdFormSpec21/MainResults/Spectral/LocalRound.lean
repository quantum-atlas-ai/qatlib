/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SlotList
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.DataLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Valid parallel rounds on data wires and distinct control wires
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
variable {τ : Type*} {N : ℕ} {J₀ : ℝ}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs : List (List τ)} {a₀ b₀ : τ}
variable {c₀ W₀ r₀ : ℕ}
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.BlockEncoding.LCU
variable {σ : Fin D ≃ (Fin N → Bool)}
open Qatlib.Concepts.CopyEvolution.Discriminate

/-- Commuting generators give commuting pulses even on
independent controls outside the coherent flag subspace. -/
theorem slot_commutes (h : Commute F G) (m : ℕ) (δ : ℝ) (i j : Fin W₀) :
    Commute (slotGate m i (HamiltonianEvolution F δ))
      (slotGate m j (HamiltonianEvolution G δ)) := by
  have hh : Commute (HamiltonianEvolution F δ) (HamiltonianEvolution G δ) :=
    ((h.smul_left _).smul_right _).exp
  unfold Commute SemiconjBy slotGate
  rw [parallel_select_mul,parallel_select_mul]
  congr 1
  funext a
  rw [tensorGate_mul,tensorGate_mul,tensorGate_mul,tensorGate_mul]
  cases hi : a i <;> cases hj : a j <;> simp [hh.eq]

/-- One allowed circuit round is either serial, or made of
individual controlled local gates with pairwise disjoint data
sets and no shared controls. The locality condition is checked
for each gate on both branches of its work bit. -/
def LocalRound (σ : Fin D ≃ (Fin N → Bool)) (op : τ → Matrix (Fin D) (Fin D) ℂ)
    (sites : τ → Finset (Fin N)) (δ : ℝ) (word : Circuit (ParallelData W₀ m D)) :=
  word.length ≤ 1 ∨ ∃ qs : List (Fin W₀ × τ),
    word = slotWord op m δ qs ∧ (qs.map Prod.fst).Nodup ∧
    (qs.map Prod.snd).Pairwise (fun a b => Disjoint (sites a) (sites b)) ∧
    (∀ a ∈ qs.map Prod.snd, ∀ b : Bool,
      LocalOn σ (sites a) (if b then HamiltonianEvolution (op a) δ else 1)) ∧
    qs.Pairwise (fun a b => Commute (slotGate m a.1 (HamiltonianEvolution (op a.2) δ))
      (slotGate m b.1 (HamiltonianEvolution (op b.2) δ)))

/-- Every assigned disjoint group is a valid physical round.
Each label has a different work control and acts on its own sites. -/
theorem assigned_round (m : ℕ) (δ : ℝ) (h : Supported op sites us)
    (hx : ∀ a ∈ us, LocalOn σ (sites a) (op a))
    (hu : us.length ≤ W₀)
    (hd : us.Pairwise (fun a b => Disjoint (sites a) (sites b))) :
    LocalRound σ op sites δ (slotWord op m δ (assignSlots W₀ us)) := by
  obtain ⟨hj,hq⟩ := assigned_slots hu
  refine Or.inr ⟨assignSlots W₀ us,rfl,hj,by rwa [hq],?_,?_⟩
  · rw [hq]
    exact fun a ha b => (hx a ha).controlled δ b
  rw [← hq,List.pairwise_map] at hd
  apply hd.imp_of_mem
  intro a b ha hb hab
  have hm (c : Fin W₀ × τ) (hc : c ∈ assignSlots W₀ us) : c.2 ∈ us := by
    rw [← hq]
    exact List.mem_map_of_mem hc
  exact slot_commutes (h.2 _ (hm a ha) _ (hm b hb) hab) _ _ _ _

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
