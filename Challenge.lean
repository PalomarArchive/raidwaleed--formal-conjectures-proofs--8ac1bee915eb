/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

/-!
# Challenge Statements for 13 Solved Formal Conjectures Problems
-/

@[expose] public section

open scoped Pointwise Cardinal

@[to_additive IsSumFree]
def IsProductFree {M : Type*} [Mul M] (S : Set M) : Prop := Disjoint (S * S) S

def PairwiseDistinctDistances {X : Type*} [Dist X] (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
    x ≠ y → z ≠ w → dist x y = dist z w → (x = z ∧ y = w) ∨ (x = w ∧ y = z)

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open Cardinal Ordinal in
def OrdinalCardinalRamsey.{u} (α β : Ordinal.{u}) (c : Cardinal.{u}) : Prop :=
  ∀ red blue : SimpleGraph α.ToType, IsCompl red blue →
    (∃ s, red.IsClique s ∧ typeLT s = β) ∨
    ∃ s, blue.IsClique s ∧ #s = c

namespace SimpleGraph

def Cocolorable {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ coloring : V → Fin n,
    ∀ i, G.induce {v | coloring v = i} = ⊥ ∨ G.induce {v | coloring v = i} = ⊤

noncomputable def cochromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred G.Cocolorable, (n : ℕ∞)

def IsTotalDominating {α : Type*} (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

@[mk_iff]
structure IsTotalNDominatingSet {α : Type*} (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : G.IsTotalDominating D
  card_eq : D.card = n

noncomputable def totalDominationNumber {α : Type*} (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsTotalNDominatingSet n D}

def IsKDominating {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

noncomputable def kDominationNumber {α : Type*} [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsKDominating k D ∧ D.card = n}

end SimpleGraph

namespace Green22
open Finset Filter
def HasMonochromaticSumProduct (N : ℕ) (r : ℕ) (coloring : Icc 1 N → Fin r) : Prop :=
  ∃ x y : ℕ, 3 ≤ x ∧ 3 ≤ y ∧
    ∃ h_sum : x + y ∈ Icc 1 N, ∃ h_prod : x * y ∈ Icc 1 N,
      coloring ⟨x + y, h_sum⟩ = coloring ⟨x * y, h_prod⟩

noncomputable def N₀ (r : ℕ) : ℕ :=
  sInf {N | ∀ c : Icc 1 N → Fin r, HasMonochromaticSumProduct N r c}

open scoped Asymptotics
noncomputable def GreenSawhneyBound (r : ℕ) : ℝ := Real.exp (Real.exp (r ^ 50))

theorem green_22.variants.lower_nine : ∀ r : ℕ, r ≠ 0 →
    ∀ N : ℕ, (∀ c : Icc 1 N → Fin r, HasMonochromaticSumProduct N r c) → 9 ≤ N := by
  sorry

end Green22

namespace Erdos1127
open Cardinal
open scoped Cardinal
def Decomposable (n : ℕ) : Prop :=
  ∃ A : ℕ → Set (EuclideanSpace ℝ (Fin n)),
    (⋃ i, A i) = Set.univ ∧ ∀ i, PairwiseDistinctDistances (A i)

theorem erdos_1127.variants.erdos_hajnal (hCH : ℵ_ 1 < 𝔠) :
    ¬ ∃ A : ℕ → Set ℝ,
      (⋃ i, A i) = Set.univ ∧ ∀ i, PairwiseDistinctDistances (A i) := by
  sorry

theorem erdos_1127.variants.erdos_kakutani :
    (𝔠 = ℵ_ 1) ↔ ∃ A : ℕ → Set ℝ,
      (⋃ i, A i) = ({0} : Set ℝ)ᶜ ∧ ∀ i, LinearIndepOn ℚ id (A i) := by
  sorry

end Erdos1127

namespace Erdos590
open Cardinal Ordinal
theorem erdos_590.variants.ge_three_false {n : ℕ} (h : 3 ≤ n) :
    ¬ OrdinalCardinalRamsey (ω ^ n) (ω ^ n) 3 := by
  sorry

end Erdos590

namespace Erdos877
open Filter Asymptotics Real
def IsMaximalSumFree (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ IsSumFree (A : Set ℕ) ∧
    ∀ B ⊆ Finset.Icc 1 n, IsSumFree (B : Set ℕ) → A ⊆ B → A = B

open scoped Classical in
noncomputable def fm (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter fun A : Finset ℕ ↦ IsMaximalSumFree n A).card

theorem erdos_877.variants.cameron_erdos :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) / 4) < fm n := by
  sorry

end Erdos877

namespace WrittenOnTheWallII.GraphConjecture255
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
def maxEdgeNeighborhood (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2).sup
    fun p => (G.neighborFinset p.1 ∪ G.neighborFinset p.2).card

theorem conjecture255.variants.fixed_total_domination_sharp
    (t : ℕ) (ht : 2 ≤ t) (c : ℝ) (hc : (t : ℝ) / ((t : ℝ) - 1) < c) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj),
      G.Connected ∧ G.totalDominationNumber = t ∧
        (t * maxEdgeNeighborhood G : ℝ) < c * G.center.ncard := by
  sorry

end WrittenOnTheWallII.GraphConjecture255

namespace Erdos762
theorem erdos_762.variants.steiner :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.cliqueNum = 4 ∧ G.cochromaticNumber = 4 ∧ G.chromaticNumber = 7 := by
  sorry

end Erdos762

namespace WrittenOnTheWallII.GraphConjecture401a
open SimpleGraph
theorem conjecture401a :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let Tmax := Finset.univ.sup fun v => ∑ w, G.dist v w
      let disp : α → ℕ := fun v => ((G.neighborFinset v).image fun w => G.degree w).card
      (G.kDominationNumber 2 : ℤ) ≤
        1 + ⌊(Tmax : ℝ) / ((∑ v, disp v : ℕ) / (Fintype.card α : ℝ))⌋ := by
  sorry

end WrittenOnTheWallII.GraphConjecture401a

namespace Erdos214
open scoped Congruent EuclideanGeometry
def unitSquare : Fin 4 → ℝ² := ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]]

def UnitDistanceAvoiding (S : Set ℝ²) : Prop := ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1

def HasRedCopies (n : ℕ) : Prop :=
  ∀ S : Set ℝ², UnitDistanceAvoiding S → ∀ K : Fin n → ℝ², Function.Injective K →
    ∃ p : Fin n → ℝ², (∀ i, p i ∈ Sᶜ) ∧ (p ≅ K)

noncomputable def k : ℕ := sSup {n | HasRedCopies n}

theorem erdos_214.variants.egmrss : 3 ≤ k ∧ k ≤ 10 ^ 12 := by
  sorry

theorem erdos_214.variants.juhasz_twelve_points : ¬ HasRedCopies 12 := by
  sorry

end Erdos214

namespace Erdos1100
open Filter Asymptotics
open scoped ArithmeticFunction.omega
noncomputable def tauPerp (n : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (n.divisors.card - 1) ↦
    Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1))).card

noncomputable def g (k : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ n : ℕ, Squarefree n ∧ ω n = k ∧ tauPerp n = t}

theorem erdos_1100.variants.erdos_tenenbaum_g (k : ℕ) :
    (g k : ℝ) ≤ 3 * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ k := by
  sorry

end Erdos1100

namespace Erdos860
open Filter Asymptotics
def HasPrimeMultiples (n m L : ℕ) : Prop :=
  ∃ a : Fin (Nat.primeCounting n) → ℕ,
    Function.Injective a ∧ ∀ i, m < a i ∧ a i < m + L ∧ Nat.nth Nat.Prime i.val ∣ a i

noncomputable def h (n : ℕ) : ℕ :=
  sInf {L : ℕ | ∀ m, 1 ≤ m → HasPrimeMultiples n m L}

theorem erdos_860.variants.erdos_selfridge_lower :
    ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop, (3 - ε) * n ≤ (h n : ℝ) := by
  sorry

end Erdos860

namespace Erdos1041
open Polynomial MeasureTheory ENNReal Topology
open scoped ComplexOrder
variable (n : ℕ) (f : ℂ[X]) (hn : n ≥ 2) (hnum : f.natDegree = n)
variable (h_monic : f.Monic)
variable (h : f.rootSet ℂ ⊆ Metric.ball 0 1)
noncomputable def length (s : Set ℂ) : ℝ≥0∞ := μH[1] s

include hn hnum h_monic h in
open scoped Classical in
theorem exists_connected_component_contains_two_roots :
    ∃ C, C ⊆ {z | ‖f.eval z‖ < 1} ∧ IsConnected C ∧
      2 ≤ (f.roots.filter (· ∈ C)).card := by
  sorry

end Erdos1041
