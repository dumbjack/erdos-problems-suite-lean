/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

namespace Set

/--
The ternary relation `r` holds triplewise on the set `s`
if `r x y z` for all *distinct* `x y z ∈ s`.
-/
protected def Triplewise {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

end Set

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry

namespace EuclideanGeometry

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- We say a subset `A` of points in the plane is non-trilinear
if it contains no three points that lie on the same line. -/
def NonTrilinear (A : Set P) : Prop :=
  A.Triplewise (fun x y z ↦ ¬ Collinear ℝ {x, y, z})

/-- `NoFourConcyclic X` means that no four distinct points of `X` lie on a common circle.

In the plane, `Cospherical` means lying on a common circle. Four distinct collinear points are
never cospherical, so collinear points are allowed. Stated for `Set ℝ²`; a `Finset` argument
coerces. -/
def NoFourConcyclic (X : Set ℝ²) : Prop :=
  ∀ T ⊆ X, T.ncard = 4 → ¬ Cospherical T

/-- A collection $x_1, \dots, x_n \in \mathbb{R}^2$ is in _general position_
if no three are collinear and no four lie on a circle.

Stated for `Set ℝ²` so that infinite collections are covered; a `Finset` argument coerces. -/
def InGeneralPosition (X : Set ℝ²) : Prop :=
  NonTrilinear X ∧ NoFourConcyclic X

end EuclideanGeometry

open Filter Asymptotics EuclideanGeometry

namespace Erdos827

/-- The points of `S` lie on a circle of radius `r`. -/
def OnCircleOfRadius (S : Finset ℝ²) (r : ℝ) : Prop :=
  ∃ c : ℝ², ∀ p ∈ S, dist p c = r

/-- Distinct triples of points of `S` never lie on circles of the same radius. For a set with no
three collinear points, every triple lies on exactly one circle, so this says that the
$\binom{|S|}{3}$ circumradii are pairwise different. -/
def HasDistinctCircumradii (S : Finset ℝ²) : Prop :=
  ∀ T ⊆ S, ∀ T' ⊆ S, T.card = 3 → T'.card = 3 → T ≠ T' →
    ∀ r : ℝ, OnCircleOfRadius T r → ¬ OnCircleOfRadius T' r

/-- $n_k$: the least $m$ such that every set of $m$ points of $\mathbb{R}^2$ in general position
(no three collinear, no four concyclic) contains $k$ points whose $\binom{k}{3}$ triples
determine circles of pairwise different radii. -/
noncomputable def n (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ X : Finset ℝ², X.card = m → InGeneralPosition (X : Set ℝ²) →
    ∃ Y ⊆ X, Y.card = k ∧ HasDistinctCircumradii Y}

private lemma dist_sq_eq (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq]

private lemma ext_R2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- If `a, b, c ∈ ℝ²` have vanishing 2D determinant `(b - a) × (c - a) = 0`, then `{a, b, c}` is
collinear. -/
private lemma collinear_of_det_zero {a b c : ℝ²}
    (hdet : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0) :
    Collinear ℝ ({a, b, c} : Set ℝ²) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases hba : b = a
  · refine ⟨a, c - a, ?_⟩
    intro p hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp [hba]⟩
    · exact ⟨1, by simp⟩
  · refine ⟨a, b - a, ?_⟩
    intro p hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · have hne : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 ≠ 0 := by
        intro h0
        apply hba
        apply ext_R2 <;> nlinarith
      refine ⟨((p 0 - a 0) * (b 0 - a 0) + (p 1 - a 1) * (b 1 - a 1)) /
        ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2), ?_⟩
      apply ext_R2
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [hne]
        linear_combination -(b 1 - a 1) * hdet
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [hne]
        linear_combination (b 0 - a 0) * hdet

/-- Three non-collinear points in `ℝ²` determine at most one circumcircle (both center and radius
are unique). -/
private lemma unique_circle_of_noncollinear {a b c o₁ o₂ : ℝ²} {r₁ r₂ : ℝ}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set ℝ²))
    (ha₁ : dist a o₁ = r₁) (hb₁ : dist b o₁ = r₁) (hc₁ : dist c o₁ = r₁)
    (ha₂ : dist a o₂ = r₂) (hb₂ : dist b o₂ = r₂) (hc₂ : dist c o₂ = r₂) :
    o₁ = o₂ ∧ r₁ = r₂ := by
  have h1a : (a 0 - o₁ 0) ^ 2 + (a 1 - o₁ 1) ^ 2 = r₁ ^ 2 := by rw [← dist_sq_eq, ha₁]
  have h1b : (b 0 - o₁ 0) ^ 2 + (b 1 - o₁ 1) ^ 2 = r₁ ^ 2 := by rw [← dist_sq_eq, hb₁]
  have h1c : (c 0 - o₁ 0) ^ 2 + (c 1 - o₁ 1) ^ 2 = r₁ ^ 2 := by rw [← dist_sq_eq, hc₁]
  have h2a : (a 0 - o₂ 0) ^ 2 + (a 1 - o₂ 1) ^ 2 = r₂ ^ 2 := by rw [← dist_sq_eq, ha₂]
  have h2b : (b 0 - o₂ 0) ^ 2 + (b 1 - o₂ 1) ^ 2 = r₂ ^ 2 := by rw [← dist_sq_eq, hb₂]
  have h2c : (c 0 - o₂ 0) ^ 2 + (c 1 - o₂ 1) ^ 2 = r₂ ^ 2 := by rw [← dist_sq_eq, hc₂]
  have heq1 : (b 0 - a 0) * (o₁ 0 - o₂ 0) + (b 1 - a 1) * (o₁ 1 - o₂ 1) = 0 := by linarith
  have heq2 : (c 0 - a 0) * (o₁ 0 - o₂ 0) + (c 1 - a 1) * (o₁ 1 - o₂ 1) = 0 := by linarith
  have hdet : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0 :=
    fun h => hnc (collinear_of_det_zero h)
  have hd0 : ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) * (o₁ 0 - o₂ 0) = 0 := by
    linear_combination (c 1 - a 1) * heq1 - (b 1 - a 1) * heq2
  have hd1 : ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) * (o₁ 1 - o₂ 1) = 0 := by
    linear_combination -(c 0 - a 0) * heq1 + (b 0 - a 0) * heq2
  have ho : o₁ = o₂ := by
    apply ext_R2
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hd0).resolve_left hdet)
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_left hdet)
  exact ⟨ho, by rw [← ha₁, ← ha₂, ho]⟩

/-- Through two distinct points `a ≠ b` in `ℝ²`, there are at most two circles of a given radius
`r`. -/
private lemma at_most_two_centers {a b o₁ o₂ o₃ : ℝ²} {r : ℝ} (hab : a ≠ b)
    (h1a : dist a o₁ = r) (h1b : dist b o₁ = r)
    (h2a : dist a o₂ = r) (h2b : dist b o₂ = r)
    (h3a : dist a o₃ = r) (h3b : dist b o₃ = r) :
    o₁ = o₂ ∨ o₁ = o₃ ∨ o₂ = o₃ := by
  set u0 : ℝ := b 0 - a 0
  set u1 : ℝ := b 1 - a 1
  set m0 : ℝ := (a 0 + b 0) / 2
  set m1 : ℝ := (a 1 + b 1) / 2
  have hu : u0 ^ 2 + u1 ^ 2 ≠ 0 := by
    intro h0
    apply hab
    apply ext_R2 <;> nlinarith
  have hcoords : ∀ o : ℝ², dist a o = r → dist b o = r →
      u0 * (o 0 - m0) + u1 * (o 1 - m1) = 0 ∧
      (-u1 * (o 0 - m0) + u0 * (o 1 - m1)) ^ 2 =
        (u0 ^ 2 + u1 ^ 2) * (r ^ 2 - (u0 ^ 2 + u1 ^ 2) / 4) := by
    intro o ha hb
    have hda : (a 0 - o 0) ^ 2 + (a 1 - o 1) ^ 2 = r ^ 2 := by rw [← dist_sq_eq, ha]
    have hdb : (b 0 - o 0) ^ 2 + (b 1 - o 1) ^ 2 = r ^ 2 := by rw [← dist_sq_eq, hb]
    have hperp : u0 * (o 0 - m0) + u1 * (o 1 - m1) = 0 := by
      dsimp only [u0, u1, m0, m1]
      linarith
    have hnorm : (o 0 - m0) ^ 2 + (o 1 - m1) ^ 2 = r ^ 2 - (u0 ^ 2 + u1 ^ 2) / 4 := by
      dsimp only [u0, u1, m0, m1]
      linarith
    refine ⟨hperp, ?_⟩
    have hlag : (u0 * (o 0 - m0) + u1 * (o 1 - m1)) ^ 2 +
        (-u1 * (o 0 - m0) + u0 * (o 1 - m1)) ^ 2 =
        (u0 ^ 2 + u1 ^ 2) * ((o 0 - m0) ^ 2 + (o 1 - m1) ^ 2) := by ring
    linear_combination hlag - (u0 * (o 0 - m0) + u1 * (o 1 - m1)) * hperp +
      (u0 ^ 2 + u1 ^ 2) * hnorm
  have ⟨hp1, hs1⟩ := hcoords o₁ h1a h1b
  have ⟨hp2, hs2⟩ := hcoords o₂ h2a h2b
  have ⟨hp3, hs3⟩ := hcoords o₃ h3a h3b
  set s1 := -u1 * (o₁ 0 - m0) + u0 * (o₁ 1 - m1)
  set s2 := -u1 * (o₂ 0 - m0) + u0 * (o₂ 1 - m1)
  set s3 := -u1 * (o₃ 0 - m0) + u0 * (o₃ 1 - m1)
  have h12 : s1 ^ 2 = s2 ^ 2 := hs1.trans hs2.symm
  have h13 : s1 ^ 2 = s3 ^ 2 := hs1.trans hs3.symm
  have hpair : s1 = s2 ∨ s1 = s3 ∨ s2 = s3 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h12 with h | h
    · exact Or.inl h
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h13 with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (by linarith))
  have hrec : ∀ {p q : ℝ²},
      u0 * (p 0 - m0) + u1 * (p 1 - m1) = 0 →
      u0 * (q 0 - m0) + u1 * (q 1 - m1) = 0 →
      -u1 * (p 0 - m0) + u0 * (p 1 - m1) = -u1 * (q 0 - m0) + u0 * (q 1 - m1) →
      p = q := by
    intro p q hpp hpq hss
    have hd1 : u0 * (p 0 - q 0) + u1 * (p 1 - q 1) = 0 := by linarith
    have hd2 : -u1 * (p 0 - q 0) + u0 * (p 1 - q 1) = 0 := by linarith
    have hlag : (u0 ^ 2 + u1 ^ 2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) =
        (u0 * (p 0 - q 0) + u1 * (p 1 - q 1)) ^ 2 +
        (-u1 * (p 0 - q 0) + u0 * (p 1 - q 1)) ^ 2 := by ring
    have hzero : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 0 := by
      have : (u0 ^ 2 + u1 ^ 2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) = 0 := by rw [hlag, hd1, hd2]; ring
      exact (mul_eq_zero.mp this).resolve_left hu
    have ⟨h0, h1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hzero
    exact ext_R2 (sub_eq_zero.mp (sq_eq_zero_iff.mp h0)) (sub_eq_zero.mp (sq_eq_zero_iff.mp h1))
  rcases hpair with h | h | h
  · exact Or.inl (hrec hp1 hp2 h)
  · exact Or.inr (Or.inl (hrec hp1 hp3 h))
  · exact Or.inr (Or.inr (hrec hp2 hp3 h))

/-- Key geometric obstruction: in a set `X` in general position, three triangles sharing a common
edge `{a, b}` cannot have the same circumradius. -/
private lemma no_three_equal_radii_on_edge {X : Finset ℝ²}
    (hgp : InGeneralPosition (X : Set ℝ²))
    {a b c d e : ℝ²} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X) (he : e ∈ X)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    {r₁ r₂ : ℝ}
    (h1c : OnCircleOfRadius {a, b, c} r₁) (h1d : OnCircleOfRadius {a, b, d} r₁)
    (h2c : OnCircleOfRadius {a, b, c} r₂) (h2e : OnCircleOfRadius {a, b, e} r₂) :
    False := by
  obtain ⟨oc1, hoc1⟩ := h1c
  obtain ⟨od, hod⟩ := h1d
  obtain ⟨oc2, hoc2⟩ := h2c
  obtain ⟨oe, hoe⟩ := h2e
  have hnc : ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
    hgp.1 ha hb hc hab hbc hac
  have ⟨_, hr⟩ := unique_circle_of_noncollinear hnc
    (hoc1 a (by simp)) (hoc1 b (by simp)) (hoc1 c (by simp))
    (hoc2 a (by simp)) (hoc2 b (by simp)) (hoc2 c (by simp))
  subst hr
  have htwo := at_most_two_centers hab
    (hoc1 a (by simp)) (hoc1 b (by simp))
    (hod a (by simp)) (hod b (by simp))
    (hoe a (by simp)) (hoe b (by simp))
  have hcosph : ∀ {x y : ℝ²}, x ∈ X → y ∈ X →
      a ≠ x → a ≠ y → b ≠ x → b ≠ y → x ≠ y →
      ∀ o : ℝ², dist a o = r₁ → dist b o = r₁ → dist x o = r₁ → dist y o = r₁ → False := by
    intro x y hx hy hax hay hbx hby hxy o hoa hob hox hoy
    have hsub : ({a, b, x, y} : Set ℝ²) ⊆ (X : Set ℝ²) := by
      intro p hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption
    have hcard : ({a, b, x, y} : Set ℝ²).ncard = 4 := by
      have hfin : ({a, b, x, y} : Finset ℝ²).card = 4 := by
        simp [hab, hax, hay, hbx, hby, hxy]
      simpa [Finset.coe_insert, Finset.coe_singleton] using
        (Set.ncard_coe_finset ({a, b, x, y} : Finset ℝ²)).trans hfin
    refine hgp.2 {a, b, x, y} hsub hcard ⟨o, r₁, ?_⟩
    intro p hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  rcases htwo with h | h | h
  · exact hcosph hc hd hac had hbc hbd hcd oc1
      (hoc1 a (by simp)) (hoc1 b (by simp)) (hoc1 c (by simp)) (h ▸ hod d (by simp))
  · exact hcosph hc he hac hae hbc hbe hce oc1
      (hoc1 a (by simp)) (hoc1 b (by simp)) (hoc1 c (by simp)) (h ▸ hoe e (by simp))
  · exact hcosph hd he had hae hbd hbe hde od
      (hod a (by simp)) (hod b (by simp)) (hod d (by simp)) (h ▸ hoe e (by simp))

/-- Every 9 points in the plane in general position contain 4 points whose 4 triangles have
pairwise distinct circumradii (Martínez–Roldán-Pensado 2015, Theorem 1.2). -/
private lemma exists_four_distinct_circumradii {X : Finset ℝ²}
    (hcard : X.card = 9) (hgp : InGeneralPosition (X : Set ℝ²)) :
    ∃ Y ⊆ X, Y.card = 4 ∧ HasDistinctCircumradii Y := by
  classical
  by_contra hnone
  push Not at hnone
  -- For each 4-subset G of X, choose a shared edge f(G) of card 2 and complementary pair g(G) = G \ f(G).
  have hbad : ∀ G ∈ X.powersetCard 4,
      ∃ e ⊆ G, e.card = 2 ∧ ∃ r : ℝ,
        ∀ p ∈ G \ e, OnCircleOfRadius (insert p e) r := by
    intro G hG
    rw [Finset.mem_powersetCard] at hG
    have hnot := hnone G hG.1 hG.2
    unfold HasDistinctCircumradii at hnot
    push Not at hnot
    obtain ⟨T₁, hT₁G, T₂, hT₂G, hT₁c, hT₂c, hne, r, hT₁r, hT₂r⟩ := hnot
    have hunion : (T₁ ∪ T₂).card ≤ 4 := by
      calc (T₁ ∪ T₂).card ≤ G.card := Finset.card_le_card (Finset.union_subset hT₁G hT₂G)
        _ = 4 := hG.2
    have hinter_le : (T₁ ∩ T₂).card ≤ 2 := by
      by_contra hge
      have hge3 : 3 ≤ (T₁ ∩ T₂).card := by omega
      have heq1 : T₁ ∩ T₂ = T₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have heq2 : T₁ ∩ T₂ = T₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hne (heq1.symm.trans heq2)
    have hinter_ge : 2 ≤ (T₁ ∩ T₂).card := by
      have := Finset.card_union_add_card_inter T₁ T₂
      omega
    have hinter_card : (T₁ ∩ T₂).card = 2 := by omega
    have hsub : T₁ ∩ T₂ ⊆ G := Finset.inter_subset_left.trans hT₁G
    refine ⟨T₁ ∩ T₂, hsub, hinter_card, r, ?_⟩
    have hT₁_diff : (T₁ \ (T₁ ∩ T₂)).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_left]
      omega
    have hT₂_diff : (T₂ \ (T₁ ∩ T₂)).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right]
      omega
    obtain ⟨p₁, hp₁⟩ := Finset.card_eq_one.mp hT₁_diff
    obtain ⟨p₂, hp₂⟩ := Finset.card_eq_one.mp hT₂_diff
    have hp₁_mem : p₁ ∈ T₁ \ (T₁ ∩ T₂) := by rw [hp₁]; simp
    have hp₂_mem : p₂ ∈ T₂ \ (T₁ ∩ T₂) := by rw [hp₂]; simp
    have hp₁T₁ : p₁ ∈ T₁ := (Finset.mem_sdiff.mp hp₁_mem).1
    have hp₁_not : p₁ ∉ T₁ ∩ T₂ := (Finset.mem_sdiff.mp hp₁_mem).2
    have hp₂T₂ : p₂ ∈ T₂ := (Finset.mem_sdiff.mp hp₂_mem).1
    have hp₂_not : p₂ ∉ T₁ ∩ T₂ := (Finset.mem_sdiff.mp hp₂_mem).2
    have hp₁₂ : p₁ ≠ p₂ := by
      rintro rfl
      exact hp₁_not (Finset.mem_inter.mpr ⟨hp₁T₁, hp₂T₂⟩)
    have hT₁_eq : insert p₁ (T₁ ∩ T₂) = T₁ := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset hp₁T₁ Finset.inter_subset_left
      · rw [Finset.card_insert_of_notMem hp₁_not, hinter_card, hT₁c]
    have hT₂_eq : insert p₂ (T₁ ∩ T₂) = T₂ := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset hp₂T₂ Finset.inter_subset_right
      · rw [Finset.card_insert_of_notMem hp₂_not, hinter_card, hT₂c]
    have hG_diff_card : (G \ (T₁ ∩ T₂)).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hG.2, hinter_card]
    have hG_diff_eq : G \ (T₁ ∩ T₂) = {p₁, p₂} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_sdiff.mpr ⟨hT₁G hp₁T₁, hp₁_not⟩
        · rw [Finset.mem_singleton.mp hx]
          exact Finset.mem_sdiff.mpr ⟨hT₂G hp₂T₂, hp₂_not⟩
      · rw [hG_diff_card, Finset.card_pair hp₁₂]
    intro p hp
    rw [hG_diff_eq] at hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · rwa [hT₁_eq]
    · rw [Finset.mem_singleton.mp hp, hT₂_eq]
      exact hT₂r
  -- Define f : powersetCard 4 X → Finset ℝ² choosing the shared edge e.
  let f : Finset ℝ² → Finset ℝ² := fun G =>
    if hG : G ∈ X.powersetCard 4 then (hbad G hG).choose else ∅
  have hf_spec : ∀ G (hG : G ∈ X.powersetCard 4),
      f G ⊆ G ∧ (f G).card = 2 ∧ ∃ r : ℝ, ∀ p ∈ G \ f G, OnCircleOfRadius (insert p (f G)) r := by
    intro G hG
    simpa only [f, hG, ↓reduceDIte] using (hbad G hG).choose_spec
  have hf_mem : ∀ G ∈ X.powersetCard 4, f G ∈ X.powersetCard 2 := by
    intro G hG
    have ⟨hsub, hfc, _⟩ := hf_spec G hG
    exact Finset.mem_powersetCard.mpr ⟨hsub.trans (Finset.mem_powersetCard.mp hG).1, hfc⟩
  -- For each edge e ∈ powersetCard 2 X, the fiber F_e has cardinality ≤ 3.
  have hfiber_le : ∀ e ∈ X.powersetCard 2,
      ((X.powersetCard 4).filter (fun G => f G = e)).card ≤ 3 := by
    intro e he
    set F := (X.powersetCard 4).filter (fun G => f G = e)
    have hdisj : Set.PairwiseDisjoint (F : Set (Finset ℝ²)) (fun G => G \ e) := by
      intro G₁ hG₁ G₂ hG₂ hne
      rw [Finset.mem_coe, Finset.mem_filter] at hG₁ hG₂
      show Disjoint (G₁ \ e) (G₂ \ e)
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      have ⟨hsub₁, hec₁, r₁, hr₁⟩ := hf_spec G₁ hG₁.1
      have ⟨hsub₂, _, r₂, hr₂⟩ := hf_spec G₂ hG₂.1
      rw [hG₁.2] at hsub₁ hec₁ hr₁
      rw [hG₂.2] at hsub₂ hr₂
      have hG₁c : G₁.card = 4 := (Finset.mem_powersetCard.mp hG₁.1).2
      have hG₂c : G₂.card = 4 := (Finset.mem_powersetCard.mp hG₂.1).2
      have hdiff₁_card : (G₁ \ e).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub₁, hG₁c, hec₁]
      have hdiff₂_card : (G₂ \ e).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub₂, hG₂c, hec₁]
      have hd₁ : ((G₁ \ e).erase c).card = 1 := by
        rw [Finset.card_erase_of_mem hc₁, hdiff₁_card]
      have hd₂ : ((G₂ \ e).erase c).card = 1 := by
        rw [Finset.card_erase_of_mem hc₂, hdiff₂_card]
      obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hd₁
      obtain ⟨e', he'_eq⟩ := Finset.card_eq_one.mp hd₂
      have hd_mem : d ∈ (G₁ \ e).erase c := by rw [hd_eq]; simp
      have he'_mem : e' ∈ (G₂ \ e).erase c := by rw [he'_eq]; simp
      have hdc : d ≠ c := (Finset.mem_erase.mp hd_mem).1
      have he'c : e' ≠ c := (Finset.mem_erase.mp he'_mem).1
      have hd_diff : d ∈ G₁ \ e := (Finset.mem_erase.mp hd_mem).2
      have he'_diff : e' ∈ G₂ \ e := (Finset.mem_erase.mp he'_mem).2
      have hde' : d ≠ e' := by
        rintro rfl
        apply hne
        have hG₁_eq : G₁ = insert c (insert d e) := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            by_cases hxe : x ∈ e
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxe)
            · have hx_diff : x ∈ G₁ \ e := Finset.mem_sdiff.mpr ⟨hx, hxe⟩
              by_cases hxc : x = c
              · subst hxc; exact Finset.mem_insert_self _ _
              · have hx_er : x ∈ (G₁ \ e).erase c := Finset.mem_erase.mpr ⟨hxc, hx_diff⟩
                rw [hd_eq, Finset.mem_singleton] at hx_er
                subst hx_er
                exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, hec₁, hG₁c]
            · exact (Finset.mem_sdiff.mp hd_diff).2
            · simp [hdc.symm, (Finset.mem_sdiff.mp hc₁).2]
        have hG₂_eq : G₂ = insert c (insert d e) := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            by_cases hxe : x ∈ e
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxe)
            · have hx_diff : x ∈ G₂ \ e := Finset.mem_sdiff.mpr ⟨hx, hxe⟩
              by_cases hxc : x = c
              · subst hxc; exact Finset.mem_insert_self _ _
              · have hx_er : x ∈ (G₂ \ e).erase c := Finset.mem_erase.mpr ⟨hxc, hx_diff⟩
                rw [he'_eq, Finset.mem_singleton] at hx_er
                subst hx_er
                exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, hec₁, hG₂c]
            · exact (Finset.mem_sdiff.mp he'_diff).2
            · simp [he'c.symm, (Finset.mem_sdiff.mp hc₂).2]
        exact hG₁_eq.trans hG₂_eq.symm
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hec₁
      have heX := (Finset.mem_powersetCard.mp he).1
      have ha : a ∈ X := heX (by simp)
      have hb : b ∈ X := heX (by simp)
      have hcX : c ∈ X := (Finset.mem_powersetCard.mp hG₁.1).1 (Finset.mem_sdiff.mp hc₁).1
      have hdX : d ∈ X := (Finset.mem_powersetCard.mp hG₁.1).1 (Finset.mem_sdiff.mp hd_diff).1
      have he'X : e' ∈ X := (Finset.mem_powersetCard.mp hG₂.1).1 (Finset.mem_sdiff.mp he'_diff).1
      have hc_not : c ∉ ({a, b} : Finset ℝ²) := (Finset.mem_sdiff.mp hc₁).2
      have hd_not : d ∉ ({a, b} : Finset ℝ²) := (Finset.mem_sdiff.mp hd_diff).2
      have he'_not : e' ∉ ({a, b} : Finset ℝ²) := (Finset.mem_sdiff.mp he'_diff).2
      have hac : a ≠ c := fun h => hc_not (by simp [h])
      have hbc : b ≠ c := fun h => hc_not (by simp [h])
      have had : a ≠ d := fun h => hd_not (by simp [h])
      have hbd : b ≠ d := fun h => hd_not (by simp [h])
      have hae' : a ≠ e' := fun h => he'_not (by simp [h])
      have hbe' : b ≠ e' := fun h => he'_not (by simp [h])
      have hrew : ∀ p : ℝ², insert p ({a, b} : Finset ℝ²) = {a, b, p} := by
        intro p; ext x; simp; tauto
      have h1c : OnCircleOfRadius {a, b, c} r₁ := by rw [← hrew]; exact hr₁ c hc₁
      have h1d : OnCircleOfRadius {a, b, d} r₁ := by rw [← hrew]; exact hr₁ d hd_diff
      have h2c : OnCircleOfRadius {a, b, c} r₂ := by rw [← hrew]; exact hr₂ c hc₂
      have h2e' : OnCircleOfRadius {a, b, e'} r₂ := by rw [← hrew]; exact hr₂ e' he'_diff
      exact no_three_equal_radii_on_edge hgp ha hb hcX hdX he'X
        hab hac had hae' hbc hbd hbe' hdc.symm he'c.symm hde' h1c h1d h2c h2e'
    have hbi_sub : F.biUnion (fun G => G \ e) ⊆ X \ e := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨G, hGF, hxG⟩ := hx
      have hGX : G ⊆ X := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hGF).1).1
      exact Finset.mem_sdiff.mpr ⟨hGX (Finset.mem_sdiff.mp hxG).1, (Finset.mem_sdiff.mp hxG).2⟩
    have hbi_card : (F.biUnion (fun G => G \ e)).card = ∑ G ∈ F, (G \ e).card :=
      Finset.card_biUnion hdisj
    have hsum_eq : ∑ G ∈ F, (G \ e).card = 2 * F.card := by
      have h2 : ∀ G ∈ F, (G \ e).card = 2 := by
        intro G hGF
        have ⟨hG4, hfG⟩ := Finset.mem_filter.mp hGF
        have ⟨hsub, hec, _⟩ := hf_spec G hG4
        rw [hfG] at hsub hec
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
          (Finset.mem_powersetCard.mp hG4).2, hec]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hXe : (X \ e).card = 7 := by
      have ⟨heX, hec⟩ := Finset.mem_powersetCard.mp he
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr heX, hcard, hec]
    have hle7 : 2 * F.card ≤ 7 := by
      calc 2 * F.card = (F.biUnion (fun G => G \ e)).card := by rw [hbi_card, hsum_eq]
        _ ≤ (X \ e).card := Finset.card_le_card hbi_sub
        _ = 7 := hXe
    omega
  -- Double count: 126 = C(9, 4) = ∑ e ∈ powersetCard 2 X, |F_e| ≤ 36 * 3 = 108.
  have h126 : (X.powersetCard 4).card = 126 := by
    rw [Finset.card_powersetCard, hcard]; decide
  have h36 : (X.powersetCard 2).card = 36 := by
    rw [Finset.card_powersetCard, hcard]; decide
  have hpart : (X.powersetCard 4).card =
      ∑ e ∈ X.powersetCard 2, ((X.powersetCard 4).filter (fun G => f G = e)).card := by
    simpa only [Finset.card_eq_sum_ones] using
      (Finset.sum_fiberwise_of_maps_to hf_mem (fun _ => 1)).symm
  have hle108 :
      ∑ e ∈ X.powersetCard 2, ((X.powersetCard 4).filter (fun G => f G = e)).card ≤ 108 := by
    calc ∑ e ∈ X.powersetCard 2, ((X.powersetCard 4).filter (fun G => f G = e)).card
        ≤ ∑ _e ∈ X.powersetCard 2, 3 := Finset.sum_le_sum hfiber_le
      _ = (X.powersetCard 2).card * 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 108 := by rw [h36]
  omega

/--
Martínez and Roldán-Pensado [MaRo15, Theorem 1.2] show that $n_4 \leq 9$.
-/
theorem erdos_827.variants.n_four_le : n 4 ≤ 9 := by
  exact Nat.sInf_le fun X hX hgp => exists_four_distinct_circumradii hX hgp

end Erdos827
