module

public import Mathlib

/-!
# Erdős Problems Suite (8 Theorems in Combinatorics, Ramsey Theory & Number Theory)

Target statements adapted verbatim from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/{265,542,552,596,827,832,1014,1192}.lean`).
-/

@[expose] public section

namespace SimpleGraph

def IsEdgeColouring {V ι : Type*} (H : SimpleGraph V) (c : ι → SimpleGraph V) : Prop :=
  H = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

def HasFiniteRamseyProperty {U₁ U₂ : Type*}
    (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
  ∃ (V : Type) (H : SimpleGraph V),
    G₁.Free H ∧
    ∀ (c : Fin n → SimpleGraph V), H.IsEdgeColouring c →
      ∃ i, G₂ ⊑ c i

noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

end SimpleGraph

namespace Erdos265
open Filter
open scoped Topology

def IsRationalPairSequence (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ 1 ≤ a 0 ∧
    (∃ q : ℚ, HasSum (fun n ↦ (1 : ℝ) / a n) (q : ℝ)) ∧
    (∃ q : ℚ, HasSum (fun n : {n : ℕ // a n ≠ 1} ↦
      (1 : ℝ) / ((a n : ℝ) - 1)) (q : ℝ))

theorem erdos_265.variants.super_exponential :
    ∃ a : ℕ → ℕ, IsRationalPairSequence a ∧
      Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop atTop := by
  sorry

end Erdos265

namespace Erdos542
open Filter Real

def IsLcmFree (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ (A : Set ℕ).Pairwise fun a b ↦ n < Nat.lcm a b

def uncovered (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun m ↦ ∀ a ∈ A, ¬ a ∣ m

theorem erdos_542.variants.log_power : ∃ c > (0 : ℝ), ∃ᶠ n : ℕ in atTop, ∃ A : Finset ℕ,
    IsLcmFree n A ∧ 1 ∉ A ∧ ((uncovered n A).card : ℝ) ≤ n / (log n) ^ c := by
  sorry

end Erdos542

namespace Erdos552

theorem erdos_552.variants.parsons_prime_power_sq_succ (q : ℕ) (hq : q = 1 ∨ IsPrimePow q) :
    SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (completeBipartiteGraph (Fin 1) (Fin (q ^ 2 + 1))) = q ^ 2 + q + 2 := by
  sorry

end Erdos552

namespace Erdos596
open SimpleGraph

theorem erdos_596.variants.K4_K3_finite_ramsey :
    HasFiniteRamseyProperty (completeGraph (Fin 4)) (completeGraph (Fin 3)) := by
  sorry

end Erdos596

namespace Set

protected def Triplewise {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

end Set

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry
namespace EuclideanGeometry

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

def NonTrilinear (A : Set P) : Prop :=
  A.Triplewise (fun x y z ↦ ¬ Collinear ℝ {x, y, z})

def NoFourConcyclic (X : Set ℝ²) : Prop :=
  ∀ T ⊆ X, T.ncard = 4 → ¬ Cospherical T

def InGeneralPosition (X : Set ℝ²) : Prop :=
  NonTrilinear X ∧ NoFourConcyclic X

end EuclideanGeometry

namespace Erdos827
open Filter Asymptotics EuclideanGeometry

def OnCircleOfRadius (S : Finset ℝ²) (r : ℝ) : Prop :=
  ∃ c : ℝ², ∀ p ∈ S, dist p c = r

def HasDistinctCircumradii (S : Finset ℝ²) : Prop :=
  ∀ T ⊆ S, ∀ T' ⊆ S, T.card = 3 → T'.card = 3 → T ≠ T' →
    ∀ r : ℝ, OnCircleOfRadius T r → ¬ OnCircleOfRadius T' r

noncomputable def n (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ X : Finset ℝ², X.card = m → InGeneralPosition (X : Set ℝ²) →
    ∃ Y ⊆ X, Y.card = k ∧ HasDistinctCircumradii Y}

theorem erdos_827.variants.n_four_le : n 4 ≤ 9 := by
  sorry

end Erdos827

namespace Finset

def IsUniform {V : Type*} (H : Finset (Finset V)) (r : ℕ) : Prop :=
  ∀ e ∈ H, e.card = r

def IsProperHypergraphColoring {V : Type*} (H : Finset (Finset V)) {C : Type*} (c : V → C) : Prop :=
  ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

def HypergraphColorable {V : Type*} (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsProperHypergraphColoring c

def HasHypergraphChromaticNumber {V : Type*} (H : Finset (Finset V)) (k : ℕ) : Prop :=
  H.HypergraphColorable k ∧ ∀ j < k, ¬ H.HypergraphColorable j

end Finset

namespace Erdos832
open Filter Asymptotics

theorem erdos_832 :
    ¬ ∀ r : ℕ, 3 ≤ r → ∀ᶠ k : ℕ in atTop,
    ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      H.IsUniform r → H.HasHypergraphChromaticNumber k →
      ((r - 1) * (k - 1) + 1).choose r ≤ H.card ∧
      (H.card = ((r - 1) * (k - 1) + 1).choose r →
        ∃ S : Finset (Fin n), S.card = (r - 1) * (k - 1) + 1 ∧ H = S.powersetCard r) := by
  sorry

end Erdos832

namespace Erdos1014
open Filter
open scoped Topology

local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l

theorem erdos_1014.variants.upper_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, ∀ᶠ l : ℕ in atTop,
      (R(k, l + 1) : ℝ) ≤ (1 + C * (l : ℝ) ^ (-c / (k : ℝ) ^ 2)) * (R(k, l) : ℝ) := by
  sorry

end Erdos1014

namespace Erdos1192
open Nat Filter Finset Set
open scoped Asymptotics BigOperators

noncomputable def f_r (A : Set ℕ) (r n : ℕ) : ℕ :=
  { v : Fin r → ℕ | (∀ i, v i ∈ A) ∧ ∑ i, v i = n }.ncard

open scoped Classical in
theorem erdos_1192.variants.renyi :
    ∀ r ≥ 2, ∃ A : Set ℕ,
      ((fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A r n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ))) ∧
      ((fun (x : ℕ) ↦ (x : ℝ) ^ (1 / (r : ℝ))) =O[atTop]
        (fun (x : ℕ) ↦ (count (· ∈ A) x : ℝ))) := by
  sorry

end Erdos1192
