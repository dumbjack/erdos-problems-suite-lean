module

public import Mathlib

@[expose] public section

open Nat Filter Finset Set
open scoped Asymptotics BigOperators

namespace Erdos1192

/--
For $A\subset \mathbb{N}$ let $f_r(n)$ count the number of solutions to $n=a_1+\cdots+a_r$
with $a_i\in A$.
-/
noncomputable def f_r (A : Set ℕ) (r n : ℕ) : ℕ :=
  { v : Fin r → ℕ | (∀ i, v i ∈ A) ∧ ∑ i, v i = n }.ncard

namespace RenyiProof

/-- The additive $t$-energy of a finite set $S \subset \mathbb{N}$: the number of pairs
$(v, w) \in S^t \times S^t$ with $\sum_i v_i = \sum_i w_i$. -/
noncomputable def energy (S : Finset ℕ) (t : ℕ) : ℕ := by
  classical
  exact ((Fintype.piFinset (fun _ : Fin t => S) ×ˢ
    Fintype.piFinset (fun _ : Fin t => S)).filter
      (fun p => ∑ i, p.1 i = ∑ i, p.2 i)).card

lemma energy_zero (S : Finset ℕ) : energy S 0 = 1 := by
  classical
  unfold energy
  have hpi : Fintype.piFinset (fun _ : Fin 0 => S) = {Fin.elim0} := by
    ext v
    simp only [Fintype.mem_piFinset, Finset.mem_singleton]
    constructor
    · intro _; ext i; exact Fin.elim0 i
    · intro _ i; exact Fin.elim0 i
  rw [hpi]
  simp

lemma energy_singleton_one (t : ℕ) : energy {1} t = 1 := by
  classical
  unfold energy
  have hpi : Fintype.piFinset (fun _ : Fin t => ({1} : Finset ℕ)) = {fun _ => 1} := by
    ext v
    simp only [Fintype.mem_piFinset, Finset.mem_singleton]
    constructor
    · intro h; ext i; exact h i
    · intro h i; rw [h]
  rw [hpi]
  simp [Finset.product_singleton, Finset.filter_singleton]

/-- For a finite set $S$, $\sum_{n \le x} f_t(S, n)^2 \le E_t(S)$. -/
lemma sum_f_r_sq_le_energy (S : Finset ℕ) (t x : ℕ) :
    ∑ n ∈ range (x + 1), (f_r (S : Set ℕ) t n) ^ 2 ≤ energy S t := by
  classical
  set P := Fintype.piFinset (fun _ : Fin t => S)
  have hf : ∀ n, f_r (S : Set ℕ) t n = (P.filter (fun v => ∑ i, v i = n)).card := by
    intro n
    unfold f_r
    have hset : { v : Fin t → ℕ | (∀ i, v i ∈ (S : Set ℕ)) ∧ ∑ i, v i = n } =
        ((P.filter (fun v => ∑ i, v i = n) : Finset (Fin t → ℕ)) : Set (Fin t → ℕ)) := by
      ext v
      simp [P]
    rw [hset, Set.ncard_coe_finset]
  simp_rw [hf, sq, ← Finset.card_product]
  rw [← Finset.card_biUnion]
  · unfold energy
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter] at hp ⊢
    rcases hp with ⟨n, _, ⟨hp1, h1⟩, ⟨hp2, h2⟩⟩
    exact ⟨⟨hp1, hp2⟩, h1.trans h2.symm⟩
  · intro n₁ _ n₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_product, Finset.mem_filter] at hp1 hp2
    exact hne (hp1.1.2.symm.trans hp2.1.2)

/-- Value of a tagged element in `S ⊕ Fin m` under `g : Fin m → ℕ`. -/
def tagVal {S : Finset ℕ} {m : ℕ} (g : Fin m → ℕ) :
    {a : ℕ // a ∈ S} ⊕ Fin m → ℕ
  | Sum.inl a => a.val
  | Sum.inr j => g j

/-- A pair `(v, w)` of `t`-tuples in `{a // a ∈ S} ⊕ Fin m` is balanced if every index `j : Fin m`
occurs the same number of times in `v` and in `w`. -/
def IsBalanced {S : Finset ℕ} {m t : ℕ}
    (v w : Fin t → {a : ℕ // a ∈ S} ⊕ Fin m) : Prop :=
  ∀ j : Fin m,
    (Finset.univ.filter (fun i : Fin t => v i = Sum.inr j)).card =
      (Finset.univ.filter (fun i : Fin t => w i = Sum.inr j)).card

/-- The left (`S`) sum of a tagged tuple `v`. -/
def leftSum {S : Finset ℕ} {m t : ℕ}
    (v : Fin t → {a : ℕ // a ∈ S} ⊕ Fin m) : ℕ :=
  ∑ i : Fin t, match v i with | Sum.inl a => a.val | Sum.inr _ => 0

/-- The right (`Fin m`) sum of a tagged tuple `v` under `g`. -/
def rightSum {S : Finset ℕ} {m t : ℕ} (g : Fin m → ℕ)
    (v : Fin t → {a : ℕ // a ∈ S} ⊕ Fin m) : ℕ :=
  ∑ i : Fin t, match v i with | Sum.inl _ => 0 | Sum.inr j => g j

lemma sum_tagVal_eq {S : Finset ℕ} {m t : ℕ} (g : Fin m → ℕ)
    (v : Fin t → {a : ℕ // a ∈ S} ⊕ Fin m) :
    ∑ i : Fin t, tagVal g (v i) = leftSum v + rightSum g v := by
  unfold leftSum rightSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases v i <;> simp [tagVal]

lemma rightSum_eq_sum_card_mul {S : Finset ℕ} {m t : ℕ} (g : Fin m → ℕ)
    (v : Fin t → {a : ℕ // a ∈ S} ⊕ Fin m) :
    rightSum g v =
      ∑ j : Fin m, (Finset.univ.filter (fun i : Fin t => v i = Sum.inr j)).card * g j := by
  unfold rightSum
  have h1 : ∀ i : Fin t,
      (match v i with | Sum.inl _ => 0 | Sum.inr j => g j) =
        ∑ j : Fin m, if v i = Sum.inr j then g j else 0 := by
    intro i
    cases h : v i with
    | inl a => simp
    | inr j => simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]

lemma leftSum_eq_of_isBalanced {S : Finset ℕ} {m t : ℕ} (g : Fin m → ℕ)
    {v w : Fin t → {a : ℕ // a ∈ S} ⊕ Fin m}
    (hbal : IsBalanced v w)
    (hsum : ∑ i, tagVal g (v i) = ∑ i, tagVal g (w i)) :
    leftSum v = leftSum w := by
  rw [sum_tagVal_eq, sum_tagVal_eq] at hsum
  have hright : rightSum g v = rightSum g w := by
    rw [rightSum_eq_sum_card_mul, rightSum_eq_sum_card_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hbal j]
  omega

/-- Number of balanced pairs `(v, w)` with at least one `Sum.inr` and equal `S`-sums. -/
noncomputable def balancedCount (S : Finset ℕ) (m t : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset ((Fin t → {a : ℕ // a ∈ S} ⊕ Fin m) ×
      (Fin t → {a : ℕ // a ∈ S} ⊕ Fin m))).filter fun p =>
    (∃ i, (p.1 i).isRight) ∧ IsBalanced p.1 p.2 ∧ leftSum p.1 = leftSum p.2).card

/-- Number of unbalanced pairs `(v, w)` with equal `tagVal g`-sums. -/
noncomputable def unbalancedCount (S : Finset ℕ) (m t : ℕ) (g : Fin m → ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset ((Fin t → {a : ℕ // a ∈ S} ⊕ Fin m) ×
      (Fin t → {a : ℕ // a ∈ S} ⊕ Fin m))).filter fun p =>
    ¬ IsBalanced p.1 p.2 ∧ ∑ i, tagVal g (p.1 i) = ∑ i, tagVal g (p.2 i)).card

/-- Energy decomposition when adjoining `Finset.univ.image g` to `S`. -/
lemma energy_union_le (S : Finset ℕ) (m t : ℕ) (g : Fin m → ℕ) :
    energy (S ∪ Finset.univ.image g) t ≤
      energy S t + balancedCount S m t + unbalancedCount S m t g := by
  classical
  set T := S ∪ Finset.univ.image g
  set E_T := (Fintype.piFinset (fun _ : Fin t => T) ×ˢ
    Fintype.piFinset (fun _ : Fin t => T)).filter (fun p => ∑ i, p.1 i = ∑ i, p.2 i)
  set E_S := (Fintype.piFinset (fun _ : Fin t => S) ×ˢ
    Fintype.piFinset (fun _ : Fin t => S)).filter (fun p => ∑ i, p.1 i = ∑ i, p.2 i)
  -- Split E_T into E_S and E_T \ E_S
  have hsub : E_S ⊆ E_T := by
    intro p hp
    simp only [E_S, E_T, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    exact ⟨⟨fun i => Finset.mem_union_left _ (hp.1.1 i),
      fun i => Finset.mem_union_left _ (hp.1.2 i)⟩, hp.2⟩
  have hsplit : E_T.card = E_S.card + (E_T \ E_S).card := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  change E_T.card ≤ E_S.card + balancedCount S m t + unbalancedCount S m t g
  rw [hsplit, add_assoc]
  apply Nat.add_le_add_left
  -- Define a right-inverse lift from T to {a // a ∈ S} ⊕ Fin m
  have hlift_exists : ∀ a : ℕ, a ∈ T → ∃ x : {a : ℕ // a ∈ S} ⊕ Fin m,
      tagVal g x = a ∧ (a ∈ S ↔ x.isLeft) := by
    intro a ha
    by_cases hS : a ∈ S
    · exact ⟨Sum.inl ⟨a, hS⟩, rfl, by simp [hS]⟩
    · have hg : a ∈ Finset.univ.image g := by
        rcases Finset.mem_union.mp ha with h | h
        · exact absurd h hS
        · exact h
      rcases Finset.mem_image.mp hg with ⟨j, _, rfl⟩
      exact ⟨Sum.inr j, rfl, by simp [hS]⟩
  let liftPair : (Fin t → ℕ) × (Fin t → ℕ) →
      Option ((Fin t → {a : ℕ // a ∈ S} ⊕ Fin m) × (Fin t → {a : ℕ // a ∈ S} ⊕ Fin m)) :=
    fun p =>
      if hp : (∀ i, p.1 i ∈ T) ∧ (∀ i, p.2 i ∈ T) then
        some (fun i => (hlift_exists (p.1 i) (hp.1 i)).choose,
              fun i => (hlift_exists (p.2 i) (hp.2 i)).choose)
      else none
  set Bal := (Finset.univ : Finset ((Fin t → {a : ℕ // a ∈ S} ⊕ Fin m) ×
      (Fin t → {a : ℕ // a ∈ S} ⊕ Fin m))).filter fun p =>
    (∃ i, (p.1 i).isRight) ∧ IsBalanced p.1 p.2 ∧ leftSum p.1 = leftSum p.2
  set Unbal := (Finset.univ : Finset ((Fin t → {a : ℕ // a ∈ S} ⊕ Fin m) ×
      (Fin t → {a : ℕ // a ∈ S} ⊕ Fin m))).filter fun p =>
    ¬ IsBalanced p.1 p.2 ∧ ∑ i, tagVal g (p.1 i) = ∑ i, tagVal g (p.2 i)
  have hcard_union : (Bal ∪ Unbal).card ≤ Bal.card + Unbal.card := Finset.card_union_le _ _
  refine le_trans ?_ hcard_union
  -- Show (E_T \ E_S).card ≤ (Bal ∪ Unbal).card via injective map into (Bal ∪ Unbal).image some
  have hinj : Set.InjOn liftPair ((E_T \ E_S : Finset _) : Set _) := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_sdiff] at hp hq
    have hpT : (∀ i, p.1 i ∈ T) ∧ (∀ i, p.2 i ∈ T) := by
      have h := (Finset.mem_filter.mp hp.1).1
      rcases Finset.mem_product.mp h with ⟨h1, h2⟩
      exact ⟨Fintype.mem_piFinset.mp h1, Fintype.mem_piFinset.mp h2⟩
    have hqT : (∀ i, q.1 i ∈ T) ∧ (∀ i, q.2 i ∈ T) := by
      have h := (Finset.mem_filter.mp hq.1).1
      rcases Finset.mem_product.mp h with ⟨h1, h2⟩
      exact ⟨Fintype.mem_piFinset.mp h1, Fintype.mem_piFinset.mp h2⟩
    dsimp only [liftPair] at hpq
    rw [dite_eq_left_of_eq_true (eq_true hpT), dite_eq_left_of_eq_true (eq_true hqT)] at hpq
    simp only [Option.some.injEq, Prod.mk.injEq] at hpq
    apply Prod.ext <;> funext i
    · have h1 := (hlift_exists (p.1 i) (hpT.1 i)).choose_spec.1
      have h2 := (hlift_exists (q.1 i) (hqT.1 i)).choose_spec.1
      have h3 := congr_fun hpq.1 i
      rw [← h1, ← h2, h3]
    · have h1 := (hlift_exists (p.2 i) (hpT.2 i)).choose_spec.1
      have h2 := (hlift_exists (q.2 i) (hqT.2 i)).choose_spec.1
      have h3 := congr_fun hpq.2 i
      rw [← h1, ← h2, h3]
  have hmaps : ∀ p ∈ E_T \ E_S, liftPair p ∈ (Bal ∪ Unbal).image some := by
    intro p hp
    simp only [Finset.mem_sdiff, E_T, E_S, Finset.mem_filter, Finset.mem_product,
      Fintype.mem_piFinset] at hp
    have hpT : (∀ i, p.1 i ∈ T) ∧ (∀ i, p.2 i ∈ T) := hp.1.1
    set v : Fin t → {a : ℕ // a ∈ S} ⊕ Fin m :=
      fun i => (hlift_exists (p.1 i) (hpT.1 i)).choose
    set w : Fin t → {a : ℕ // a ∈ S} ⊕ Fin m :=
      fun i => (hlift_exists (p.2 i) (hpT.2 i)).choose
    have hv_val : ∀ i, tagVal g (v i) = p.1 i := fun i =>
      (hlift_exists (p.1 i) (hpT.1 i)).choose_spec.1
    have hw_val : ∀ i, tagVal g (w i) = p.2 i := fun i =>
      (hlift_exists (p.2 i) (hpT.2 i)).choose_spec.1
    have hv_left : ∀ i, p.1 i ∈ S ↔ (v i).isLeft := fun i =>
      (hlift_exists (p.1 i) (hpT.1 i)).choose_spec.2
    have hw_left : ∀ i, p.2 i ∈ S ↔ (w i).isLeft := fun i =>
      (hlift_exists (p.2 i) (hpT.2 i)).choose_spec.2
    have hsum : ∑ i, tagVal g (v i) = ∑ i, tagVal g (w i) := by
      simp_rw [hv_val, hw_val]; exact hp.1.2
    have hlift_eq : liftPair p = some (v, w) := by
      simp [liftPair, hpT, v, w]
    rw [hlift_eq]
    refine Finset.mem_image.mpr ⟨(v, w), ?_, rfl⟩
    by_cases hbal : IsBalanced v w
    · refine Finset.mem_union_left _ ?_
      simp only [Bal, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hbal, leftSum_eq_of_isBalanced g hbal hsum⟩
      -- Since p ∉ E_S, either some p.1 i ∉ S or some p.2 i ∉ S
      have hnotS : ¬ ((∀ i, p.1 i ∈ S) ∧ (∀ i, p.2 i ∈ S)) := fun h => hp.2 ⟨h, hp.1.2⟩
      by_contra hnoR
      push Not at hnoR
      have h1L : ∀ i, (v i).isLeft := fun i => by
        cases hv : v i with
        | inl _ => rfl
        | inr j => exact absurd (by simp [hv]) (hnoR i)
      -- Since v has no Sum.inr and IsBalanced v w, w also has no Sum.inr
      have h2L : ∀ i, (w i).isLeft := fun i => by
        cases hw : w i with
        | inl _ => rfl
        | inr j =>
          have hpos : 0 < (Finset.univ.filter (fun k : Fin t => w k = Sum.inr j)).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
          rw [← hbal j] at hpos
          rcases Finset.card_pos.mp hpos with ⟨k, hk⟩
          have hk' := (Finset.mem_filter.mp hk).2
          have := h1L k
          rw [hk'] at this
          simp at this
      exact hnotS ⟨fun i => (hv_left i).mpr (h1L i), fun i => (hw_left i).mpr (h2L i)⟩
    · refine Finset.mem_union_right _ ?_
      simp only [Unbal, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hbal, hsum⟩
  calc (E_T \ E_S).card
      ≤ ((Bal ∪ Unbal).image some).card := Finset.card_le_card_of_injOn liftPair hmaps hinj
    _ ≤ (Bal ∪ Unbal).card := Finset.card_image_le

/-- If two functions `u, u' : Fin s → Fin m` have the same fiber cardinalities, then `u' = u ∘ σ`
for some permutation `σ : Equiv.Perm (Fin s)`. -/
lemma exists_perm_comp_of_card_filter_eq {s m : ℕ} (u u' : Fin s → Fin m)
    (h : ∀ j : Fin m,
      (Finset.univ.filter (fun i : Fin s => u i = j)).card =
        (Finset.univ.filter (fun i : Fin s => u' i = j)).card) :
    ∃ σ : Equiv.Perm (Fin s), u' = u ∘ σ := by
  classical
  have heq : ∀ j : Fin m,
      Fintype.card {i : Fin s // u' i = j} = Fintype.card {i : Fin s // u i = j} := by
    intro j
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (h j).symm
  have hex : ∀ j : Fin m, Nonempty ({i : Fin s // u' i = j} ≃ {i : Fin s // u i = j}) :=
    fun j => Fintype.card_eq.mp (heq j)
  let e : ∀ j : Fin m, {i : Fin s // u' i = j} ≃ {i : Fin s // u i = j} :=
    fun j => (hex j).some
  let σ_fun : Fin s → Fin s := fun i => (e (u' i) ⟨i, rfl⟩).val
  have hσ_comp : ∀ i, u (σ_fun i) = u' i := fun i => (e (u' i) ⟨i, rfl⟩).property
  have hσ_inj : Function.Injective σ_fun := by
    intro i₁ i₂ h12
    have hj : u' i₁ = u' i₂ := by rw [← hσ_comp i₁, ← hσ_comp i₂, h12]
    have h_eq : ∀ (j : Fin m) (a b : {i : Fin s // u' i = j}),
        (e j a).val = (e j b).val → a.val = b.val :=
      fun j a b hab => congrArg Subtype.val ((e j).injective (Subtype.ext hab))
    have hval : (e (u' i₁) ⟨i₁, rfl⟩).val = (e (u' i₁) ⟨i₂, hj.symm⟩).val := by
      have hcast : ∀ (j₁ j₂ : Fin m) (h : j₁ = j₂) (x : Fin s) (hx : u' x = j₂),
          (e j₁ ⟨x, hx.trans h.symm⟩).val = (e j₂ ⟨x, hx⟩).val := by
        rintro j _ rfl x hx; rfl
      rw [hcast (u' i₁) (u' i₂) hj i₂ rfl]
      exact h12
    exact h_eq (u' i₁) ⟨i₁, rfl⟩ ⟨i₂, hj.symm⟩ hval
  refine ⟨Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj), ?_⟩
  funext i
  exact (hσ_comp i).symm

/-- Upper bound on `balancedCount S m t` in terms of `energy S (t - s)`. -/
lemma balancedCount_le (S : Finset ℕ) (m t : ℕ) :
    balancedCount S m t ≤
      ∑ s ∈ Finset.Icc 1 t, (t.choose s) ^ 2 * s.factorial * m ^ s * energy S (t - s) := by
  classical
  set α := {a : ℕ // a ∈ S} ⊕ Fin m
  set Bal := (Finset.univ : Finset ((Fin t → α) × (Fin t → α))).filter fun p =>
    (∃ i, (p.1 i).isRight) ∧ IsBalanced p.1 p.2 ∧ leftSum p.1 = leftSum p.2
  change Bal.card ≤ _
  -- Partition Bal by the right-position sets P, Q : Finset (Fin t)
  let rPos (v : Fin t → α) : Finset (Fin t) := Finset.univ.filter (fun i => (v i).isRight)
  have hrPos_card_eq : ∀ p ∈ Bal, (rPos p.1).card = (rPos p.2).card := by
    intro p hp
    have hbal := (Finset.mem_filter.mp hp).2.2.1
    have hcard : ∀ v : Fin t → α,
        (rPos v).card = ∑ j : Fin m, (Finset.univ.filter (fun i : Fin t => v i = Sum.inr j)).card := by
      intro v
      rw [← Finset.card_biUnion]
      · congr 1
        ext i
        simp only [rPos, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        cases v i with
        | inl _ => simp
        | inr j => exact ⟨fun _ => ⟨j, rfl⟩, fun _ => rfl⟩
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have h1 := (Finset.mem_filter.mp hi1).2
        have h2 := (Finset.mem_filter.mp hi2).2
        exact hne (Sum.inr.inj (h1.symm.trans h2))
    rw [hcard p.1, hcard p.2]
    exact Finset.sum_congr rfl fun j _ => hbal j
  -- For fixed s ∈ Icc 1 t, P, Q of card s, bound the fiber Bal(P, Q)
  have hfiber : ∀ s ∈ Finset.Icc 1 t, ∀ P Q : Finset (Fin t),
      P.card = s → Q.card = s →
      (Bal.filter (fun p => rPos p.1 = P ∧ rPos p.2 = Q)).card ≤
        s.factorial * m ^ s * energy S (t - s) := by
    intro s hs P Q hP hQ
    by_cases hm0 : m = 0
    · subst hm0
      have hFempty : Bal.filter (fun p => rPos p.1 = P ∧ rPos p.2 = Q) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have hexR := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
        rcases hexR with ⟨i, hi⟩
        cases h : p.1 i with
        | inl _ => simp [h] at hi
        | inr j => exact Fin.elim0 j
      rw [hFempty, Finset.card_empty]
      exact Nat.zero_le _
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    set F := Bal.filter (fun p => rPos p.1 = P ∧ rPos p.2 = Q)
    have hPc : Pᶜ.card = t - s := by
      rw [Finset.card_compl, Fintype.card_fin, hP]
    have hQc : Qᶜ.card = t - s := by
      rw [Finset.card_compl, Fintype.card_fin, hQ]
    let eP : Fin s ≃o ↥P := P.orderIsoOfFin hP
    let eQ : Fin s ≃o ↥Q := Q.orderIsoOfFin hQ
    let ePc : Fin (t - s) ≃o ↥(Pᶜ) := Pᶜ.orderIsoOfFin hPc
    let eQc : Fin (t - s) ≃o ↥(Qᶜ) := Qᶜ.orderIsoOfFin hQc
    -- Target set: Perm (Fin s) × (Fin s → Fin m) × E_S(t - s)
    set E_rem := (Fintype.piFinset (fun _ : Fin (t - s) => S) ×ˢ
      Fintype.piFinset (fun _ : Fin (t - s) => S)).filter
        (fun q => ∑ i, q.1 i = ∑ i, q.2 i)
    have htarget_card :
        (Finset.univ ×ˢ (Finset.univ ×ˢ E_rem) :
          Finset (Equiv.Perm (Fin s) × (Fin s → Fin m) ×
            ((Fin (t - s) → ℕ) × (Fin (t - s) → ℕ)))).card =
          s.factorial * m ^ s * energy S (t - s) := by
      simp [E_rem, energy, Fintype.card_perm, Fintype.card_fin, mul_assoc]
    rw [← htarget_card]
    -- Extract components from p ∈ F
    have h_extract : ∀ p ∈ F,
        ∃ (σ : Equiv.Perm (Fin s)) (u : Fin s → Fin m)
          (q : (Fin (t - s) → ℕ) × (Fin (t - s) → ℕ)),
          q ∈ E_rem ∧
          (∀ k : Fin s, p.1 (eP k).val = Sum.inr (u k)) ∧
          (∀ k : Fin s, p.2 (eQ k).val = Sum.inr (u (σ k))) ∧
          (∀ k : Fin (t - s), ∃ h1 : q.1 k ∈ S, p.1 (ePc k).val = Sum.inl ⟨q.1 k, h1⟩) ∧
          (∀ k : Fin (t - s), ∃ h2 : q.2 k ∈ S, p.2 (eQc k).val = Sum.inl ⟨q.2 k, h2⟩) := by
      intro p hp
      have hpBal : p ∈ Bal := (Finset.mem_filter.mp hp).1
      have hPQ : rPos p.1 = P ∧ rPos p.2 = Q := (Finset.mem_filter.mp hp).2
      have hbal : IsBalanced p.1 p.2 := (Finset.mem_filter.mp hpBal).2.2.1
      have hlsum : leftSum p.1 = leftSum p.2 := (Finset.mem_filter.mp hpBal).2.2.2
      have hvR : ∀ k : Fin s, ∃ j : Fin m, p.1 (eP k).val = Sum.inr j := by
        intro k
        have hk : (eP k).val ∈ rPos p.1 := hPQ.1.symm ▸ (eP k).property
        have hR := (Finset.mem_filter.mp hk).2
        cases h : p.1 (eP k).val with
        | inl _ => simp [h] at hR
        | inr j => exact ⟨j, rfl⟩
      have hwR : ∀ k : Fin s, ∃ j : Fin m, p.2 (eQ k).val = Sum.inr j := by
        intro k
        have hk : (eQ k).val ∈ rPos p.2 := hPQ.2.symm ▸ (eQ k).property
        have hR := (Finset.mem_filter.mp hk).2
        cases h : p.2 (eQ k).val with
        | inl _ => simp [h] at hR
        | inr j => exact ⟨j, rfl⟩
      let u : Fin s → Fin m := fun k => (hvR k).choose
      let u' : Fin s → Fin m := fun k => (hwR k).choose
      have hu : ∀ k, p.1 (eP k).val = Sum.inr (u k) := fun k => (hvR k).choose_spec
      have hu' : ∀ k, p.2 (eQ k).val = Sum.inr (u' k) := fun k => (hwR k).choose_spec
      have hufib : ∀ j : Fin m,
          (Finset.univ.filter (fun k : Fin s => u k = j)).card =
            (Finset.univ.filter (fun k : Fin s => u' k = j)).card := by
        intro j
        have h1 : (Finset.univ.filter (fun k : Fin s => u k = j)).card =
            (Finset.univ.filter (fun i : Fin t => p.1 i = Sum.inr j)).card := by
          refine Finset.card_bij (fun k _ => (eP k).val) ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            rw [hu k, hk]
          · intro k₁ _ k₂ _ h12
            exact eP.injective (Subtype.ext h12)
          · intro i hi
            have hi' := (Finset.mem_filter.mp hi).2
            have hiP : i ∈ P := by
              rw [← hPQ.1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi']⟩
            refine ⟨eP.symm ⟨i, hiP⟩, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := hu (eP.symm ⟨i, hiP⟩)
            simp only [OrderIso.apply_symm_apply] at this
            exact Sum.inr.inj (this.symm.trans hi')
        have h2 : (Finset.univ.filter (fun k : Fin s => u' k = j)).card =
            (Finset.univ.filter (fun i : Fin t => p.2 i = Sum.inr j)).card := by
          refine Finset.card_bij (fun k _ => (eQ k).val) ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            rw [hu' k, hk]
          · intro k₁ _ k₂ _ h12
            exact eQ.injective (Subtype.ext h12)
          · intro i hi
            have hi' := (Finset.mem_filter.mp hi).2
            have hiQ : i ∈ Q := by
              rw [← hPQ.2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi']⟩
            refine ⟨eQ.symm ⟨i, hiQ⟩, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := hu' (eQ.symm ⟨i, hiQ⟩)
            simp only [OrderIso.apply_symm_apply] at this
            exact Sum.inr.inj (this.symm.trans hi')
        rw [h1, h2, hbal j]
      obtain ⟨σ, hσ⟩ := exists_perm_comp_of_card_filter_eq u u' hufib
      have hvL : ∀ k : Fin (t - s), ∃ a : {a : ℕ // a ∈ S}, p.1 (ePc k).val = Sum.inl a := by
        intro k
        have hk : (ePc k).val ∉ rPos p.1 := by
          rw [hPQ.1]; exact Finset.mem_compl.mp (ePc k).property
        cases h : p.1 (ePc k).val with
        | inl a => exact ⟨a, rfl⟩
        | inr j => exfalso; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩)
      have hwL : ∀ k : Fin (t - s), ∃ a : {a : ℕ // a ∈ S}, p.2 (eQc k).val = Sum.inl a := by
        intro k
        have hk : (eQc k).val ∉ rPos p.2 := by
          rw [hPQ.2]; exact Finset.mem_compl.mp (eQc k).property
        cases h : p.2 (eQc k).val with
        | inl a => exact ⟨a, rfl⟩
        | inr j => exfalso; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩)
      let q1 : Fin (t - s) → ℕ := fun k => (hvL k).choose.val
      let q2 : Fin (t - s) → ℕ := fun k => (hwL k).choose.val
      have hq1_sum : ∑ k : Fin (t - s), q1 k = leftSum p.1 := by
        unfold leftSum
        rw [← Finset.sum_subset (Finset.subset_univ Pᶜ)]
        · rw [← Finset.sum_attach Pᶜ]
          refine Fintype.sum_equiv ePc.toEquiv _ _ fun k => ?_
          dsimp [q1]
          have hspec := (hvL k).choose_spec
          generalize (hvL k).choose = a at hspec ⊢
          rw [hspec]
        · intro i _ hi
          have hiP : i ∈ rPos p.1 := by
            rw [hPQ.1]; exact Finset.notMem_compl.mp hi
          have hR := (Finset.mem_filter.mp hiP).2
          cases h : p.1 i with
          | inl _ => simp [h] at hR
          | inr _ => rfl
      have hq2_sum : ∑ k : Fin (t - s), q2 k = leftSum p.2 := by
        unfold leftSum
        rw [← Finset.sum_subset (Finset.subset_univ Qᶜ)]
        · rw [← Finset.sum_attach Qᶜ]
          refine Fintype.sum_equiv eQc.toEquiv _ _ fun k => ?_
          dsimp [q2]
          have hspec := (hwL k).choose_spec
          generalize (hwL k).choose = a at hspec ⊢
          rw [hspec]
        · intro i _ hi
          have hiQ : i ∈ rPos p.2 := by
            rw [hPQ.2]; exact Finset.notMem_compl.mp hi
          have hR := (Finset.mem_filter.mp hiQ).2
          cases h : p.2 i with
          | inl _ => simp [h] at hR
          | inr _ => rfl
      refine ⟨σ, u, (q1, q2), ?_, hu, fun k => by rw [hu' k, hσ]; rfl,
        fun k => ⟨(hvL k).choose.property, (hvL k).choose_spec⟩,
        fun k => ⟨(hwL k).choose.property, (hwL k).choose_spec⟩⟩
      simp only [E_rem, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
      exact ⟨⟨fun k => (hvL k).choose.property, fun k => (hwL k).choose.property⟩,
        hq1_sum.trans (hlsum.trans hq2_sum.symm)⟩
    -- Build injective map from F into Finset.univ ×ˢ (Finset.univ ×ˢ E_rem)
    refine Finset.card_le_card_of_injOn
      (fun p => if hp : p ∈ F then
        ((h_extract p hp).choose, (h_extract p hp).choose_spec.choose,
         (h_extract p hp).choose_spec.choose_spec.choose)
       else (1, fun _ => ⟨0, hm_pos⟩, (fun _ => 0, fun _ => 0))) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe] at hp
      simp only [Finset.mem_coe, hp, ↓reduceDIte, Finset.mem_product, Finset.mem_univ, true_and]
      exact (h_extract p hp).choose_spec.choose_spec.choose_spec.1
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe] at hp₁ hp₂
      simp only [hp₁, hp₂, ↓reduceDIte, Prod.mk.injEq] at heq
      rcases heq with ⟨hσ, hu, hq⟩
      have hs1 := (h_extract p₁ hp₁).choose_spec.choose_spec.choose_spec.2
      have hs2 := (h_extract p₂ hp₂).choose_spec.choose_spec.choose_spec.2
      apply Prod.ext
      · ext i
        by_cases hi : i ∈ P
        · set k := eP.symm ⟨i, hi⟩
          have hk : (eP k).val = i := by simp [k]
          rw [← hk, hs1.1 k, hs2.1 k, hu]
        · have hic : i ∈ Pᶜ := Finset.mem_compl.mpr hi
          set k := ePc.symm ⟨i, hic⟩
          have hk : (ePc k).val = i := by simp [k]
          obtain ⟨h1, h1'⟩ := hs1.2.2.1 k
          obtain ⟨h2, h2'⟩ := hs2.2.2.1 k
          rw [← hk, h1', h2']
          congr 1
          exact Subtype.ext (congrFun (congrArg Prod.fst hq) k)
      · ext i
        by_cases hi : i ∈ Q
        · set k := eQ.symm ⟨i, hi⟩
          have hk : (eQ k).val = i := by simp [k]
          rw [← hk, hs1.2.1 k, hs2.2.1 k]
          congr 1
          exact (congrFun hu _).trans (congrArg _ (congrFun (congrArg DFunLike.coe hσ) k))
        · have hic : i ∈ Qᶜ := Finset.mem_compl.mpr hi
          set k := eQc.symm ⟨i, hic⟩
          have hk : (eQc k).val = i := by simp [k]
          obtain ⟨h1, h1'⟩ := hs1.2.2.2 k
          obtain ⟨h2, h2'⟩ := hs2.2.2.2 k
          rw [← hk, h1', h2']
          congr 1
          exact Subtype.ext (congrFun (congrArg Prod.snd hq) k)
  -- Now sum over s ∈ Icc 1 t and P, Q of card s
  have hcover : Bal ⊆ (Finset.Icc 1 t).biUnion fun s =>
      ((Finset.powersetCard s (Finset.univ : Finset (Fin t))) ×ˢ
        (Finset.powersetCard s (Finset.univ : Finset (Fin t)))).biUnion fun PQ =>
        Bal.filter (fun p => rPos p.1 = PQ.1 ∧ rPos p.2 = PQ.2) := by
    intro p hp
    have hexR := (Finset.mem_filter.mp hp).2.1
    set s := (rPos p.1).card
    have hs1 : 1 ≤ s := by
      rcases hexR with ⟨i, hi⟩
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hs2 : s ≤ t := by
      calc s = (rPos p.1).card := rfl
        _ ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = t := Fintype.card_fin t
    refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨hs1, hs2⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨(rPos p.1, rPos p.2), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hrPos_card_eq p hp).symm⟩
    · exact Finset.mem_filter.mpr ⟨hp, rfl, rfl⟩
  calc Bal.card
      ≤ ((Finset.Icc 1 t).biUnion fun s =>
          ((Finset.powersetCard s (Finset.univ : Finset (Fin t))) ×ˢ
            (Finset.powersetCard s (Finset.univ : Finset (Fin t)))).biUnion fun PQ =>
            Bal.filter (fun p => rPos p.1 = PQ.1 ∧ rPos p.2 = PQ.2)).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ s ∈ Finset.Icc 1 t,
          (((Finset.powersetCard s (Finset.univ : Finset (Fin t))) ×ˢ
            (Finset.powersetCard s (Finset.univ : Finset (Fin t)))).biUnion fun PQ =>
            Bal.filter (fun p => rPos p.1 = PQ.1 ∧ rPos p.2 = PQ.2)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ s ∈ Finset.Icc 1 t,
          ∑ PQ ∈ (Finset.powersetCard s (Finset.univ : Finset (Fin t))) ×ˢ
            (Finset.powersetCard s (Finset.univ : Finset (Fin t))),
            (Bal.filter (fun p => rPos p.1 = PQ.1 ∧ rPos p.2 = PQ.2)).card :=
        Finset.sum_le_sum fun s _ => Finset.card_biUnion_le
    _ ≤ ∑ s ∈ Finset.Icc 1 t,
          ∑ _PQ ∈ (Finset.powersetCard s (Finset.univ : Finset (Fin t))) ×ˢ
            (Finset.powersetCard s (Finset.univ : Finset (Fin t))),
            (s.factorial * m ^ s * energy S (t - s)) := by
        refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun PQ hPQ => ?_
        rcases Finset.mem_product.mp hPQ with ⟨hP, hQ⟩
        exact hfiber s hs PQ.1 PQ.2 (Finset.mem_powersetCard.mp hP).2
          (Finset.mem_powersetCard.mp hQ).2
    _ = ∑ s ∈ Finset.Icc 1 t, (t.choose s) ^ 2 * s.factorial * m ^ s * energy S (t - s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_const, smul_eq_mul, Finset.card_product, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin]
        ring

/-- For a fixed unbalanced pair `(v, w)`, at most `|I|^(m-1)` functions `g : Fin m → I` satisfy
`∑ i, tagVal g (v i) = ∑ i, tagVal g (w i)`. -/
lemma card_unbalanced_eq_le (S I : Finset ℕ) (m t : ℕ)
    (v w : Fin t → {a : ℕ // a ∈ S} ⊕ Fin m) (hunb : ¬ IsBalanced v w) :
    I.card * (Finset.univ.filter (fun g : Fin m → {x : ℕ // x ∈ I} =>
      ∑ i, tagVal (fun j => (g j).val) (v i) =
        ∑ i, tagVal (fun j => (g j).val) (w i))).card ≤
      Fintype.card (Fin m → {x : ℕ // x ∈ I}) := by
  classical
  unfold IsBalanced at hunb
  push Not at hunb
  rcases hunb with ⟨j₀, hj₀⟩
  set Ω := Fin m → {x : ℕ // x ∈ I}
  set Good := (Finset.univ : Finset Ω).filter fun g =>
    ∑ i, tagVal (fun j => (g j).val) (v i) = ∑ i, tagVal (fun j => (g j).val) (w i)
  -- Split Ω ≃ {x // x ∈ I} × ({j : Fin m // j ≠ j₀} → {x // x ∈ I})
  let e := Equiv.piSplitAt j₀ (fun _ : Fin m => {x : ℕ // x ∈ I})
  have hcardΩ : Fintype.card Ω = I.card * Fintype.card ({j : Fin m // j ≠ j₀} → {x : ℕ // x ∈ I}) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe]
  rw [hcardΩ]
  apply Nat.mul_le_mul_left
  -- Show that projection `g ↦ (e g).2` is injective on `Good`!
  have hinj : Set.InjOn (fun g : Ω => (e g).2) (Good : Set Ω) := by
    intro g₁ hg₁ g₂ hg₂ hrest
    have h1 := (Finset.mem_filter.mp hg₁).2
    have h2 := (Finset.mem_filter.mp hg₂).2
    have hother : ∀ j : Fin m, j ≠ j₀ → g₁ j = g₂ j := fun j hj =>
      congrFun hrest ⟨j, hj⟩
    -- Compare the two equations at j₀
    have heq_val : ∀ g : Ω,
        ∑ i, tagVal (fun j => (g j).val) (v i) =
          leftSum v + (Finset.univ.filter (fun i : Fin t => v i = Sum.inr j₀)).card * (g j₀).val +
            ∑ j ∈ Finset.univ.erase j₀,
              (Finset.univ.filter (fun i : Fin t => v i = Sum.inr j)).card * (g j).val := by
      intro g
      rw [sum_tagVal_eq, rightSum_eq_sum_card_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      ring
    have heq_val_w : ∀ g : Ω,
        ∑ i, tagVal (fun j => (g j).val) (w i) =
          leftSum w + (Finset.univ.filter (fun i : Fin t => w i = Sum.inr j₀)).card * (g j₀).val +
            ∑ j ∈ Finset.univ.erase j₀,
              (Finset.univ.filter (fun i : Fin t => w i = Sum.inr j)).card * (g j).val := by
      intro g
      rw [sum_tagVal_eq, rightSum_eq_sum_card_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      ring
    rw [heq_val g₁, heq_val_w g₁] at h1
    rw [heq_val g₂, heq_val_w g₂] at h2
    have hsum_v : ∑ j ∈ Finset.univ.erase j₀,
        (Finset.univ.filter (fun i : Fin t => v i = Sum.inr j)).card * (g₁ j).val =
        ∑ j ∈ Finset.univ.erase j₀,
        (Finset.univ.filter (fun i : Fin t => v i = Sum.inr j)).card * (g₂ j).val := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hother j (Finset.ne_of_mem_erase hj)]
    have hsum_w : ∑ j ∈ Finset.univ.erase j₀,
        (Finset.univ.filter (fun i : Fin t => w i = Sum.inr j)).card * (g₁ j).val =
        ∑ j ∈ Finset.univ.erase j₀,
        (Finset.univ.filter (fun i : Fin t => w i = Sum.inr j)).card * (g₂ j).val := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hother j (Finset.ne_of_mem_erase hj)]
    rw [hsum_v, hsum_w] at h1
    set cL := (Finset.univ.filter (fun i : Fin t => v i = Sum.inr j₀)).card
    set cR := (Finset.univ.filter (fun i : Fin t => w i = Sum.inr j₀)).card
    have hgj0 : (g₁ j₀).val = (g₂ j₀).val := by
      have hZ : ((cL : ℤ) - (cR : ℤ)) * ((g₁ j₀).val - (g₂ j₀).val) = 0 := by
        have h1Z : (leftSum v : ℤ) + cL * (g₁ j₀).val +
            (∑ j ∈ Finset.univ.erase j₀,
              (Finset.univ.filter (fun i : Fin t => v i = Sum.inr j)).card * (g₂ j).val : ℕ) =
            (leftSum w : ℤ) + cR * (g₁ j₀).val +
            (∑ j ∈ Finset.univ.erase j₀,
              (Finset.univ.filter (fun i : Fin t => w i = Sum.inr j)).card * (g₂ j).val : ℕ) := by
          exact_mod_cast h1
        have h2Z : (leftSum v : ℤ) + cL * (g₂ j₀).val +
            (∑ j ∈ Finset.univ.erase j₀,
              (Finset.univ.filter (fun i : Fin t => v i = Sum.inr j)).card * (g₂ j).val : ℕ) =
            (leftSum w : ℤ) + cR * (g₂ j₀).val +
            (∑ j ∈ Finset.univ.erase j₀,
              (Finset.univ.filter (fun i : Fin t => w i = Sum.inr j)).card * (g₂ j).val : ℕ) := by
          exact_mod_cast h2
        linarith
      rcases mul_eq_zero.mp hZ with hc | hx
      · exfalso; exact hj₀ (by omega)
      · omega
    ext j
    by_cases hj : j = j₀
    · subst hj; exact hgj0
    · exact congrArg Subtype.val (hother j hj)
  calc Good.card
      ≤ (Finset.univ : Finset ({j : Fin m // j ≠ j₀} → {x : ℕ // x ∈ I})).card :=
        Finset.card_le_card_of_injOn (fun g => (e g).2) (fun _ _ => Finset.mem_univ _) hinj
    _ = Fintype.card ({j : Fin m // j ≠ j₀} → {x : ℕ // x ∈ I}) := Finset.card_univ

/-- Sum of `unbalancedCount` over all `g : Fin m → I`. -/
lemma sum_unbalancedCount_le (S I : Finset ℕ) (m t : ℕ) :
    I.card * ∑ g : Fin m → {x : ℕ // x ∈ I},
      unbalancedCount S m t (fun j => (g j).val) ≤
      (S.card + m) ^ (2 * t) * Fintype.card (Fin m → {x : ℕ // x ∈ I}) := by
  classical
  set α := {a : ℕ // a ∈ S} ⊕ Fin m
  set Ω := Fin m → {x : ℕ // x ∈ I}
  have hswap :
      ∑ g : Ω, unbalancedCount S m t (fun j => (g j).val) =
        ∑ p ∈ (Finset.univ : Finset ((Fin t → α) × (Fin t → α))).filter (fun p => ¬ IsBalanced p.1 p.2),
          (Finset.univ.filter (fun g : Ω =>
            ∑ i, tagVal (fun j => (g j).val) (p.1 i) =
              ∑ i, tagVal (fun j => (g j).val) (p.2 i))).card := by
    unfold unbalancedCount
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hb : ¬ IsBalanced p.1 p.2
    · simp [hb]
    · simp [hb]
  rw [hswap, Finset.mul_sum]
  calc ∑ p ∈ (Finset.univ : Finset ((Fin t → α) × (Fin t → α))).filter (fun p => ¬ IsBalanced p.1 p.2),
        I.card * (Finset.univ.filter (fun g : Ω =>
          ∑ i, tagVal (fun j => (g j).val) (p.1 i) =
            ∑ i, tagVal (fun j => (g j).val) (p.2 i))).card
      ≤ ∑ _p ∈ (Finset.univ : Finset ((Fin t → α) × (Fin t → α))).filter (fun p => ¬ IsBalanced p.1 p.2),
          Fintype.card Ω := by
        refine Finset.sum_le_sum fun p hp => ?_
        exact card_unbalanced_eq_le S I m t p.1 p.2 (Finset.mem_filter.mp hp).2
    _ = ((Finset.univ : Finset ((Fin t → α) × (Fin t → α))).filter (fun p => ¬ IsBalanced p.1 p.2)).card *
          Fintype.card Ω := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Fintype.card ((Fin t → α) × (Fin t → α)) * Fintype.card Ω := by
        apply Nat.mul_le_mul_right
        exact Finset.card_le_univ _
    _ = (S.card + m) ^ (2 * t) * Fintype.card Ω := by
        congr 1
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum,
          Fintype.card_coe, Fintype.card_fin, ← pow_add, ← two_mul]

/-- Number of colliding ordered pairs `i < j` with `g i = g j`. -/
def collCount {m : ℕ} (g : Fin m → ℕ) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter
    (fun p => p.1 < p.2 ∧ g p.1 = g p.2)).card

lemma le_card_image_add_collCount {m : ℕ} (g : Fin m → ℕ) :
    m ≤ (Finset.univ.image g).card + collCount g := by
  classical
  -- Partition Fin m into minimal representatives of each value and non-minimal indices
  let isMin (j : Fin m) : Prop := ∀ i : Fin m, g i = g j → j ≤ i
  set M := (Finset.univ : Finset (Fin m)).filter isMin
  set NM := (Finset.univ : Finset (Fin m)).filter (fun j => ¬ isMin j)
  have hpart : M.card + NM.card = m := by
    have hdisj : Disjoint M NM := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : M ∪ NM = Finset.univ := by
      ext j
      simp [M, NM, em]
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  calc m = M.card + NM.card := hpart.symm
    _ ≤ (Finset.univ.image g).card + collCount g := Nat.add_le_add ?_ ?_
  · -- g is injective on M
    refine Finset.card_le_card_of_injOn g (fun j _ => Finset.mem_image_of_mem g (Finset.mem_univ j)) ?_
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    exact le_antisymm (h1 j₂ heq.symm) (h2 j₁ heq)
  · -- Each j ∈ NM has some i < j with g i = g j, giving an injective map j ↦ (i, j) into collCount
    have hex : ∀ j ∈ NM, ∃ i : Fin m, i < j ∧ g i = g j := by
      intro j hj
      have hnm := (Finset.mem_filter.mp hj).2
      unfold isMin at hnm
      push Not at hnm
      rcases hnm with ⟨i, hig, hij⟩
      exact ⟨i, hij, hig⟩
    unfold collCount
    refine Finset.card_le_card_of_injOn
      (fun j => if hj : j ∈ NM then ((hex j hj).choose, j) else (j, j)) ?_ ?_
    · intro j hj
      rw [Finset.mem_coe] at hj
      simp only [Finset.mem_coe, hj, ↓reduceDIte, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and]
      exact (hex j hj).choose_spec
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe] at hj₁ hj₂
      simp only [hj₁, hj₂, ↓reduceDIte, Prod.mk.injEq] at heq
      exact heq.2

lemma sum_collCount_le (I : Finset ℕ) (m : ℕ) :
    2 * I.card * ∑ g : Fin m → {x : ℕ // x ∈ I}, collCount (fun j => (g j).val) ≤
      m ^ 2 * Fintype.card (Fin m → {x : ℕ // x ∈ I}) := by
  classical
  set Ω := Fin m → {x : ℕ // x ∈ I}
  set Pairs := (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)
  have hswap :
      ∑ g : Ω, collCount (fun j => (g j).val) =
        ∑ p ∈ Pairs, (Finset.univ.filter (fun g : Ω => (g p.1).val = (g p.2).val)).card := by
    unfold collCount
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hlt : p.1 < p.2
    · simp [hlt]
    · simp [hlt]
  have hpair_eq : ∀ p ∈ Pairs,
      I.card * (Finset.univ.filter (fun g : Ω => (g p.1).val = (g p.2).val)).card ≤
        Fintype.card Ω := by
    intro p hp
    have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
    let e := Equiv.piSplitAt p.1 (fun _ : Fin m => {x : ℕ // x ∈ I})
    have hcardΩ : Fintype.card Ω =
        I.card * Fintype.card ({j : Fin m // j ≠ p.1} → {x : ℕ // x ∈ I}) := by
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe]
    rw [hcardΩ]
    apply Nat.mul_le_mul_left
    have hinj : Set.InjOn (fun g : Ω => (e g).2)
        ((Finset.univ.filter (fun g : Ω => (g p.1).val = (g p.2).val)) : Set Ω) := by
      intro g₁ hg₁ g₂ hg₂ hrest
      have h1 := (Finset.mem_filter.mp hg₁).2
      have h2 := (Finset.mem_filter.mp hg₂).2
      have hother : ∀ j : Fin m, j ≠ p.1 → g₁ j = g₂ j := fun j hj => congrFun hrest ⟨j, hj⟩
      ext j
      by_cases hj : j = p.1
      · subst hj
        rw [h1, h2]
        exact congrArg Subtype.val (hother p.2 hne.symm)
      · exact congrArg Subtype.val (hother j hj)
    calc (Finset.univ.filter (fun g : Ω => (g p.1).val = (g p.2).val)).card
        ≤ (Finset.univ : Finset ({j : Fin m // j ≠ p.1} → {x : ℕ // x ∈ I})).card :=
          Finset.card_le_card_of_injOn (fun g => (e g).2) (fun _ _ => Finset.mem_univ _) hinj
      _ = Fintype.card ({j : Fin m // j ≠ p.1} → {x : ℕ // x ∈ I}) := Finset.card_univ
  have hPairs_card : 2 * Pairs.card ≤ m ^ 2 := by
    set Pairs2 := (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1)
    have hdisj : Disjoint Pairs Pairs2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      exact lt_asymm h1 h2
    have hcard_eq : Pairs.card = Pairs2.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Pairs, Pairs2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [Pairs, Pairs2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at hp ⊢
        exact hp
    calc 2 * Pairs.card = Pairs.card + Pairs2.card := by omega
      _ = (Pairs ∪ Pairs2).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = m ^ 2 := by simp [sq]
  rw [hswap, mul_assoc, Finset.mul_sum]
  calc 2 * ∑ p ∈ Pairs, I.card *
          (Finset.univ.filter (fun g : Ω => (g p.1).val = (g p.2).val)).card
      ≤ 2 * ∑ _p ∈ Pairs, Fintype.card Ω :=
        Nat.mul_le_mul_left 2 (Finset.sum_le_sum hpair_eq)
    _ = (2 * Pairs.card) * Fintype.card Ω := by
        rw [Finset.sum_const, smul_eq_mul, mul_assoc]
    _ ≤ m ^ 2 * Fintype.card Ω := Nat.mul_le_mul_right _ hPairs_card

/-- Recursive constants `C r t` for the energy bounds `E_t(S_k) ≤ C r t * L^(t*k)`. -/
def C (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 =>
    4 * r * ((∑ s ∈ Finset.range (t + 1),
      ((t + 1).choose (s + 1)) ^ 2 * (s + 1).factorial * C r (t - s)) + 4 ^ (t + 1))

lemma C_succ (r t : ℕ) :
    C r (t + 1) =
      4 * r * ((∑ s ∈ Finset.Icc 1 (t + 1),
        ((t + 1).choose s) ^ 2 * s.factorial * C r (t + 1 - s)) + 4 ^ (t + 1)) := by
  rw [C]
  congr 2
  refine Finset.sum_bij (fun s _ => s + 1) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_range] at hs
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro s₁ _ s₂ _ h; omega
  · intro s hs
    rcases Finset.mem_Icc.mp hs with ⟨h1, h2⟩
    exact ⟨s - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro s _
    congr 1
    rw [Nat.add_sub_add_right]

lemma C_pos (r t : ℕ) (hr : 1 ≤ r) : 1 ≤ C r t := by
  cases t with
  | zero => simp [C]
  | succ t =>
    rw [C]
    have h4 : 1 ≤ 4 ^ (t + 1) := Nat.one_le_pow _ _ (by omega)
    calc 1 ≤ 4 * r * 1 := by omega
      _ ≤ 4 * r * ((∑ s ∈ Finset.range (t + 1),
            ((t + 1).choose (s + 1)) ^ 2 * (s + 1).factorial * C r (t - s)) + 4 ^ (t + 1)) :=
          Nat.mul_le_mul_left _ (by omega)

/-- One inductive step of the block construction. -/
lemma exists_next_block (r k : ℕ) (hr : 2 ≤ r) (hk : 1 ≤ k) (S : Finset ℕ)
    (hScard : S.card ≤ (4 * r) ^ k)
    (hSenergy : ∀ t ≤ r, energy S t ≤ C r t * (4 * r) ^ (t * (k - 1))) :
    ∃ A : Finset ℕ,
      A ⊆ Finset.Ico (((4 * r) ^ r) ^ k) (2 * ((4 * r) ^ r) ^ k) ∧
      (4 * r) ^ k / 2 ≤ A.card ∧
      A.card ≤ (4 * r) ^ k ∧
      ∀ t ≤ r, energy (S ∪ A) t ≤ C r t * (4 * r) ^ (t * k) := by
  classical
  set L := 4 * r
  set B := L ^ r
  set I := Finset.Ico (B ^ k) (2 * B ^ k)
  set m := L ^ k
  set Ω := Fin m → {x : ℕ // x ∈ I}
  have hL : 8 ≤ L := by omega
  have hIcard : I.card = L ^ (r * k) := by
    simp only [I, Nat.card_Ico, B, ← pow_mul]
    omega
  have hIpos : 0 < I.card := by
    rw [hIcard]; positivity
  have hΩpos : 0 < Fintype.card Ω := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    exact pow_pos hIpos m
  have hm_ge : 8 ≤ m := by
    calc 8 ≤ L := hL
      _ = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ k := Nat.pow_le_pow_right (by omega) hk
  -- Define the real-valued badness functional Z(g)
  let Z (g : Ω) : ℝ :=
    (collCount (fun j => (g j).val) : ℝ) / ((m : ℝ) / 2) +
      ∑ t ∈ Finset.Icc 1 r,
        (energy (S ∪ Finset.univ.image (fun j => (g j).val)) t : ℝ) /
          ((C r t : ℝ) * ((L ^ (t * k) : ℕ) : ℝ))
  -- Bound the sum of the collision term
  have hsum_coll :
      ∑ g : Ω, (collCount (fun j => (g j).val) : ℝ) / ((m : ℝ) / 2) ≤
        (1 / 4 : ℝ) * (Fintype.card Ω : ℝ) := by
    rw [← Finset.sum_div]
    have hm_pos : (0 : ℝ) < (m : ℝ) / 2 := by positivity
    rw [div_le_iff₀ hm_pos]
    have hcoll_nat := sum_collCount_le I m
    have hcoll_real : (2 : ℝ) * (I.card : ℝ) *
        (∑ g : Ω, (collCount (fun j => (g j).val) : ℝ)) ≤
        (m : ℝ) ^ 2 * (Fintype.card Ω : ℝ) := by
      exact_mod_cast hcoll_nat
    have hm2_le_I : (m : ℝ) ^ 2 ≤ (I.card : ℝ) := by
      have : m ^ 2 ≤ I.card := by
        rw [hIcard]
        calc m ^ 2 = (L ^ k) ^ 2 := rfl
          _ = L ^ (2 * k) := by rw [← pow_mul, mul_comm]
          _ ≤ L ^ (r * k) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right k hr)
      exact_mod_cast this
    have hI_pos : (0 : ℝ) < I.card := by exact_mod_cast hIpos
    have hsum_nn : 0 ≤ ∑ g : Ω, (collCount (fun j => (g j).val) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1 : (∑ g : Ω, (collCount (fun j => (g j).val) : ℝ)) ≤ (1 / 2 : ℝ) * (Fintype.card Ω : ℝ) := by
      have h2 : (2 : ℝ) * (I.card : ℝ) * (∑ g : Ω, (collCount (fun j => (g j).val) : ℝ)) ≤
          (I.card : ℝ) * (Fintype.card Ω : ℝ) :=
        le_trans hcoll_real (mul_le_mul_of_nonneg_right hm2_le_I (Nat.cast_nonneg _))
      nlinarith
    have hm_real : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    nlinarith
  -- Bound the sum of the t-energy term for each t ∈ Icc 1 r
  have hsum_energy : ∀ t ∈ Finset.Icc 1 r,
      ∑ g : Ω, (energy (S ∪ Finset.univ.image (fun j => (g j).val)) t : ℝ) /
        ((C r t : ℝ) * ((L ^ (t * k) : ℕ) : ℝ)) ≤
        (1 / (2 * (r : ℝ))) * (Fintype.card Ω : ℝ) := by
    intro t ht
    rcases Finset.mem_Icc.mp ht with ⟨ht1, htr⟩
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [← Finset.sum_div]
    have hCpos : (0 : ℝ) < C r (t' + 1) := by exact_mod_cast C_pos r (t' + 1) (by omega)
    have hLtk_pos : (0 : ℝ) < ((L ^ ((t' + 1) * k) : ℕ) : ℝ) := by positivity
    have hdenom_pos : (0 : ℝ) < (C r (t' + 1) : ℝ) * ((L ^ ((t' + 1) * k) : ℕ) : ℝ) :=
      mul_pos hCpos hLtk_pos
    rw [div_le_iff₀ hdenom_pos]
    -- Use energy_union_le
    have hpoint : ∀ g : Ω,
        (energy (S ∪ Finset.univ.image (fun j => (g j).val)) (t' + 1) : ℝ) ≤
          (energy S (t' + 1) : ℝ) + (balancedCount S m (t' + 1) : ℝ) +
            (unbalancedCount S m (t' + 1) (fun j => (g j).val) : ℝ) := fun g => by
      exact_mod_cast energy_union_le S m (t' + 1) (fun j => (g j).val)
    have hsum1 : ∑ g : Ω, (energy (S ∪ Finset.univ.image (fun j => (g j).val)) (t' + 1) : ℝ) ≤
        ((energy S (t' + 1) : ℝ) + (balancedCount S m (t' + 1) : ℝ)) * (Fintype.card Ω : ℝ) +
          ∑ g : Ω, (unbalancedCount S m (t' + 1) (fun j => (g j).val) : ℝ) := by
      calc ∑ g : Ω, (energy (S ∪ Finset.univ.image (fun j => (g j).val)) (t' + 1) : ℝ)
          ≤ ∑ g : Ω, ((energy S (t' + 1) : ℝ) + (balancedCount S m (t' + 1) : ℝ) +
              (unbalancedCount S m (t' + 1) (fun j => (g j).val) : ℝ)) :=
            Finset.sum_le_sum fun g _ => hpoint g
        _ = ((energy S (t' + 1) : ℝ) + (balancedCount S m (t' + 1) : ℝ)) * (Fintype.card Ω : ℝ) +
              ∑ g : Ω, (unbalancedCount S m (t' + 1) (fun j => (g j).val) : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    -- 1. Bound energy S (t' + 1) ≤ (C r (t' + 1) / (4 * r)) * L^((t' + 1) * k)
    have hE_old : (4 * (r : ℝ)) * (energy S (t' + 1) : ℝ) ≤
        (C r (t' + 1) : ℝ) * ((L ^ ((t' + 1) * k) : ℕ) : ℝ) := by
      have h1 : 4 * r * energy S (t' + 1) ≤ C r (t' + 1) * L ^ ((t' + 1) * k) := by
        calc 4 * r * energy S (t' + 1)
            ≤ L * (C r (t' + 1) * L ^ ((t' + 1) * (k - 1))) :=
              Nat.mul_le_mul_left L (hSenergy (t' + 1) htr)
          _ = C r (t' + 1) * (L ^ ((t' + 1) * (k - 1) + 1)) := by
              rw [pow_succ]; ring
          _ ≤ C r (t' + 1) * L ^ ((t' + 1) * k) := by
              apply Nat.mul_le_mul_left
              apply Nat.pow_le_pow_right (by omega)
              have : (t' + 1) * (k - 1) + (t' + 1) = (t' + 1) * k := by
                calc (t' + 1) * (k - 1) + (t' + 1)
                    = (t' + 1) * ((k - 1) + 1) := by ring
                  _ = (t' + 1) * k := by rw [Nat.sub_add_cancel hk]
              omega
      exact_mod_cast h1
    -- 2. Bound balancedCount S m (t' + 1)
    set D : ℕ := (∑ s ∈ Finset.Icc 1 (t' + 1),
      ((t' + 1).choose s) ^ 2 * s.factorial * C r (t' + 1 - s)) + 4 ^ (t' + 1)
    have hC_eq : C r (t' + 1) = 4 * r * D := C_succ r t'
    have hBal_nat : balancedCount S m (t' + 1) ≤
        (∑ s ∈ Finset.Icc 1 (t' + 1),
          ((t' + 1).choose s) ^ 2 * s.factorial * C r (t' + 1 - s)) * L ^ ((t' + 1) * k) := by
      calc balancedCount S m (t' + 1)
          ≤ ∑ s ∈ Finset.Icc 1 (t' + 1),
              ((t' + 1).choose s) ^ 2 * s.factorial * m ^ s * energy S (t' + 1 - s) :=
            balancedCount_le S m (t' + 1)
        _ ≤ ∑ s ∈ Finset.Icc 1 (t' + 1),
              ((t' + 1).choose s) ^ 2 * s.factorial * L ^ (s * k) *
                (C r (t' + 1 - s) * L ^ ((t' + 1 - s) * k)) := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hsm : m ^ s = L ^ (s * k) := by
              simp only [m, ← pow_mul, mul_comm]
            rw [hsm]
            apply Nat.mul_le_mul_left
            calc energy S (t' + 1 - s)
                ≤ C r (t' + 1 - s) * L ^ ((t' + 1 - s) * (k - 1)) :=
                  hSenergy (t' + 1 - s) (by omega)
              _ ≤ C r (t' + 1 - s) * L ^ ((t' + 1 - s) * k) := by
                  apply Nat.mul_le_mul_left
                  exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.sub_le k 1))
        _ = (∑ s ∈ Finset.Icc 1 (t' + 1),
              ((t' + 1).choose s) ^ 2 * s.factorial * C r (t' + 1 - s)) * L ^ ((t' + 1) * k) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s hs => ?_
            have hsle : s ≤ t' + 1 := (Finset.mem_Icc.mp hs).2
            have hexp : s * k + (t' + 1 - s) * k = (t' + 1) * k := by
              rw [← add_mul, Nat.add_sub_cancel' hsle]
            calc ((t' + 1).choose s) ^ 2 * s.factorial * L ^ (s * k) *
                    (C r (t' + 1 - s) * L ^ ((t' + 1 - s) * k))
                = ((t' + 1).choose s) ^ 2 * s.factorial * C r (t' + 1 - s) *
                    (L ^ (s * k) * L ^ ((t' + 1 - s) * k)) := by ring
              _ = ((t' + 1).choose s) ^ 2 * s.factorial * C r (t' + 1 - s) * L ^ ((t' + 1) * k) := by
                  rw [← pow_add, hexp]
    -- 3. Bound ∑ g, unbalancedCount S m (t' + 1) g
    have hUnbal_real :
        ∑ g : Ω, (unbalancedCount S m (t' + 1) (fun j => (g j).val) : ℝ) ≤
          ((4 ^ (t' + 1) * L ^ ((t' + 1) * k) : ℕ) : ℝ) * (Fintype.card Ω : ℝ) := by
      have hI_pos : (0 : ℝ) < I.card := by exact_mod_cast hIpos
      have hnat := sum_unbalancedCount_le S I m (t' + 1)
      have h1 : (S.card + m) ^ (2 * (t' + 1)) ≤ 4 ^ (t' + 1) * L ^ ((t' + 1) * k) * I.card := by
        have hSm : S.card + m ≤ 2 * L ^ k := by omega
        calc (S.card + m) ^ (2 * (t' + 1))
            ≤ (2 * L ^ k) ^ (2 * (t' + 1)) := Nat.pow_le_pow_left hSm _
          _ = 4 ^ (t' + 1) * L ^ (2 * (t' + 1) * k) := by
              rw [mul_pow, ← pow_mul]
              have h24 : 2 ^ (2 * (t' + 1)) = 4 ^ (t' + 1) := by
                rw [pow_mul]; norm_num
              rw [h24, mul_comm k (2 * (t' + 1))]
          _ ≤ 4 ^ (t' + 1) * (L ^ ((t' + 1) * k) * L ^ (r * k)) := by
              rw [← pow_add]
              apply Nat.mul_le_mul_left
              apply Nat.pow_le_pow_right (by omega)
              have : 2 * (t' + 1) ≤ (t' + 1) + r := by omega
              calc 2 * (t' + 1) * k ≤ ((t' + 1) + r) * k := Nat.mul_le_mul_right k this
                _ = (t' + 1) * k + r * k := add_mul _ _ _
          _ = 4 ^ (t' + 1) * L ^ ((t' + 1) * k) * I.card := by rw [hIcard]; ring
      have hnat2 : I.card * ∑ g : Ω, unbalancedCount S m (t' + 1) (fun j => (g j).val) ≤
          I.card * (4 ^ (t' + 1) * L ^ ((t' + 1) * k) * Fintype.card Ω) := by
        calc I.card * ∑ g : Ω, unbalancedCount S m (t' + 1) (fun j => (g j).val)
            ≤ (S.card + m) ^ (2 * (t' + 1)) * Fintype.card Ω := hnat
          _ ≤ (4 ^ (t' + 1) * L ^ ((t' + 1) * k) * I.card) * Fintype.card Ω :=
              Nat.mul_le_mul_right _ h1
          _ = I.card * (4 ^ (t' + 1) * L ^ ((t' + 1) * k) * Fintype.card Ω) := by ring
      have hnat3 := Nat.le_of_mul_le_mul_left hnat2 hIpos
      exact_mod_cast hnat3
    -- Combine 1, 2, 3
    have hBal_real : (balancedCount S m (t' + 1) : ℝ) ≤
        ((∑ s ∈ Finset.Icc 1 (t' + 1),
          ((t' + 1).choose s) ^ 2 * s.factorial * C r (t' + 1 - s) : ℕ) : ℝ) *
          ((L ^ ((t' + 1) * k) : ℕ) : ℝ) := by
      exact_mod_cast hBal_nat
    have hD_real : ((D : ℕ) : ℝ) =
        ((∑ s ∈ Finset.Icc 1 (t' + 1),
          ((t' + 1).choose s) ^ 2 * s.factorial * C r (t' + 1 - s) : ℕ) : ℝ) +
        ((4 ^ (t' + 1) : ℕ) : ℝ) := by
      exact_mod_cast rfl
    have hC_real : (C r (t' + 1) : ℝ) = 4 * (r : ℝ) * (D : ℝ) := by
      exact_mod_cast hC_eq
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hΩ_nn : (0 : ℝ) ≤ Fintype.card Ω := Nat.cast_nonneg _
    have hcomb :
        ∑ g : Ω, (energy (S ∪ Finset.univ.image (fun j => (g j).val)) (t' + 1) : ℝ) ≤
          ((energy S (t' + 1) : ℝ) + (D : ℝ) * ((L ^ ((t' + 1) * k) : ℕ) : ℝ)) *
            (Fintype.card Ω : ℝ) := by
      have h4_cast : ((4 ^ (t' + 1) * L ^ ((t' + 1) * k) : ℕ) : ℝ) =
          ((4 ^ (t' + 1) : ℕ) : ℝ) * ((L ^ ((t' + 1) * k) : ℕ) : ℝ) := by push_cast; rfl
      rw [h4_cast] at hUnbal_real
      have hBal_mul := mul_le_mul_of_nonneg_right hBal_real hΩ_nn
      rw [hD_real]
      linarith
    have hfinal :
        (energy S (t' + 1) : ℝ) + (D : ℝ) * ((L ^ ((t' + 1) * k) : ℕ) : ℝ) ≤
          (1 / (2 * (r : ℝ))) * ((C r (t' + 1) : ℝ) * ((L ^ ((t' + 1) * k) : ℕ) : ℝ)) := by
      have h1 : (energy S (t' + 1) : ℝ) ≤
          (1 / (4 * (r : ℝ))) * ((C r (t' + 1) : ℝ) * ((L ^ ((t' + 1) * k) : ℕ) : ℝ)) := by
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (r : ℝ))]
        linarith
      have h2 : (D : ℝ) * ((L ^ ((t' + 1) * k) : ℕ) : ℝ) =
          (1 / (4 * (r : ℝ))) * ((C r (t' + 1) : ℝ) * ((L ^ ((t' + 1) * k) : ℕ) : ℝ)) := by
        rw [hC_real]
        field_simp
      have h3 : (1 / (4 * (r : ℝ))) + (1 / (4 * (r : ℝ))) = 1 / (2 * (r : ℝ)) := by
        field_simp; ring
      nlinarith
    calc ∑ g : Ω, (energy (S ∪ Finset.univ.image (fun j => (g j).val)) (t' + 1) : ℝ)
        ≤ ((energy S (t' + 1) : ℝ) + (D : ℝ) * ((L ^ ((t' + 1) * k) : ℕ) : ℝ)) *
            (Fintype.card Ω : ℝ) := hcomb
      _ ≤ (1 / (2 * (r : ℝ))) * ((C r (t' + 1) : ℝ) * ((L ^ ((t' + 1) * k) : ℕ) : ℝ)) *
            (Fintype.card Ω : ℝ) :=
          mul_le_mul_of_nonneg_right hfinal hΩ_nn
      _ = 1 / (2 * (r : ℝ)) * (Fintype.card Ω : ℝ) *
            ((C r (t' + 1) : ℝ) * ((L ^ ((t' + 1) * k) : ℕ) : ℝ)) := by ring
  -- Sum Z(g) over all g : Ω
  have hsumZ : ∑ g : Ω, Z g < (Fintype.card Ω : ℝ) := by
    have hZ_eq : ∑ g : Ω, Z g =
        (∑ g : Ω, (collCount (fun j => (g j).val) : ℝ) / ((m : ℝ) / 2)) +
          ∑ t ∈ Finset.Icc 1 r,
            ∑ g : Ω, (energy (S ∪ Finset.univ.image (fun j => (g j).val)) t : ℝ) /
              ((C r t : ℝ) * ((L ^ (t * k) : ℕ) : ℝ)) := by
      simp only [Z, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
    rw [hZ_eq]
    have h2 : ∑ t ∈ Finset.Icc 1 r,
        ∑ g : Ω, (energy (S ∪ Finset.univ.image (fun j => (g j).val)) t : ℝ) /
          ((C r t : ℝ) * ((L ^ (t * k) : ℕ) : ℝ)) ≤
        (1 / 2 : ℝ) * (Fintype.card Ω : ℝ) := by
      calc _ ≤ ∑ _t ∈ Finset.Icc 1 r, (1 / (2 * (r : ℝ))) * (Fintype.card Ω : ℝ) :=
            Finset.sum_le_sum hsum_energy
        _ = (r : ℝ) * ((1 / (2 * (r : ℝ))) * (Fintype.card Ω : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ = (1 / 2 : ℝ) * (Fintype.card Ω : ℝ) := by
            have hr0 : (r : ℝ) ≠ 0 := by positivity
            field_simp
    have hΩ_pos_real : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hΩpos
    linarith
  -- By finite averaging, there exists g : Ω with Z g < 1
  have hex_g : ∃ g : Ω, Z g < 1 := by
    by_contra hall
    push Not at hall
    have : (Fintype.card Ω : ℝ) ≤ ∑ g : Ω, Z g := by
      calc (Fintype.card Ω : ℝ) = ∑ _g : Ω, (1 : ℝ) := by simp
        _ ≤ ∑ g : Ω, Z g := Finset.sum_le_sum fun g _ => hall g
    linarith
  rcases hex_g with ⟨g, hg⟩
  set A := Finset.univ.image (fun j : Fin m => (g j).val)
  have hZ_coll_nn : 0 ≤ (collCount (fun j => (g j).val) : ℝ) / ((m : ℝ) / 2) := by positivity
  have hZ_term_nn : ∀ t ∈ Finset.Icc 1 r,
      0 ≤ (energy (S ∪ A) t : ℝ) / ((C r t : ℝ) * ((L ^ (t * k) : ℕ) : ℝ)) := fun t _ => by
    positivity
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact (g j).property
  · -- m / 2 ≤ A.card
    have hcoll_lt : (collCount (fun j => (g j).val) : ℝ) / ((m : ℝ) / 2) < 1 := by
      have hsum_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 r,
          (energy (S ∪ A) t : ℝ) / ((C r t : ℝ) * ((L ^ (t * k) : ℕ) : ℝ)) :=
        Finset.sum_nonneg hZ_term_nn
      dsimp only [Z] at hg
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) / 2 := by positivity
    rw [div_lt_one hm_pos] at hcoll_lt
    have hcoll_nat : 2 * collCount (fun j => (g j).val) < m := by
      have : (2 : ℝ) * (collCount (fun j => (g j).val) : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast this
    have hle : m ≤ A.card + collCount (fun j => (g j).val) :=
      le_card_image_add_collCount (fun j => (g j).val)
    omega
  · calc A.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := Fintype.card_fin m
  · intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simp [energy_zero, C]
    · have htIcc : t ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨by omega, ht⟩
      have hterm_le : (energy (S ∪ A) t : ℝ) / ((C r t : ℝ) * ((L ^ (t * k) : ℕ) : ℝ)) ≤
          ∑ s ∈ Finset.Icc 1 r,
            (energy (S ∪ A) s : ℝ) / ((C r s : ℝ) * ((L ^ (s * k) : ℕ) : ℝ)) :=
        Finset.single_le_sum hZ_term_nn htIcc
      have hterm_lt : (energy (S ∪ A) t : ℝ) / ((C r t : ℝ) * ((L ^ (t * k) : ℕ) : ℝ)) < 1 := by
        dsimp only [Z] at hg
        linarith
      have hCpos : (0 : ℝ) < C r t := by exact_mod_cast C_pos r t (by omega)
      have hdenom_pos : (0 : ℝ) < (C r t : ℝ) * ((L ^ (t * k) : ℕ) : ℝ) := by positivity
      rw [div_lt_one hdenom_pos] at hterm_lt
      have : (energy (S ∪ A) t : ℝ) ≤ ((C r t * L ^ (t * k) : ℕ) : ℝ) := by
        rw [Nat.cast_mul]; linarith
      exact_mod_cast this

/-- State of the inductive construction at stage `k`. -/
structure Stage (r k : ℕ) where
  S : Finset ℕ
  card_le : S.card ≤ (4 * r) ^ (k + 1)
  card_ge : (4 * r) ^ k / 2 ≤ S.card
  mem_bounds : ∀ x ∈ S, 1 ≤ x ∧ x < 2 * ((4 * r) ^ r) ^ k
  energy_le : ∀ t ≤ r, energy S t ≤ C r t * (4 * r) ^ (t * k)

/-- Build the inductive sequence of stages `k ↦ Stage r k`. -/
noncomputable def buildStage (r : ℕ) (hr : 2 ≤ r) : ∀ k : ℕ, Stage r k
  | 0 =>
    { S := {1}
      card_le := by simp only [Finset.card_singleton, zero_add, pow_one]; omega
      card_ge := by simp
      mem_bounds := by intro x hx; simp at hx; subst hx; rw [pow_zero]; omega
      energy_le := fun t _ => by
        rw [energy_singleton_one, mul_zero, pow_zero, mul_one]
        exact C_pos r t (by omega) }
  | k + 1 =>
    let prev := buildStage r hr k
    let h := exists_next_block r (k + 1) hr (Nat.succ_pos k) prev.S prev.card_le
      (by simpa using prev.energy_le)
    let A := h.choose
    have hA := h.choose_spec
    { S := prev.S ∪ A
      card_le := by
        have h1 : (prev.S ∪ A).card ≤ prev.S.card + A.card := Finset.card_union_le _ _
        have h2 : prev.S.card + A.card ≤ (4 * r) ^ (k + 1) + (4 * r) ^ (k + 1) :=
          Nat.add_le_add prev.card_le hA.2.2.1
        have h3 : (4 * r) ^ (k + 1) + (4 * r) ^ (k + 1) ≤ (4 * r) ^ (k + 1 + 1) := by
          calc (4 * r) ^ (k + 1) + (4 * r) ^ (k + 1)
              = (4 * r) ^ (k + 1) * 2 := by ring
            _ ≤ (4 * r) ^ (k + 1) * (4 * r) := Nat.mul_le_mul_left _ (by omega)
            _ = (4 * r) ^ (k + 1 + 1) := (pow_succ _ _).symm
        exact le_trans h1 (le_trans h2 h3)
      card_ge := le_trans hA.2.1 (Finset.card_le_card Finset.subset_union_right)
      mem_bounds := by
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · have hb := prev.mem_bounds x h1
          refine ⟨hb.1, lt_of_lt_of_le hb.2 ?_⟩
          apply Nat.mul_le_mul_left 2
          exact Nat.pow_le_pow_right (Nat.one_le_pow r (4 * r) (by omega)) (Nat.le_succ k)
        · have hI := Finset.mem_Ico.mp (hA.1 h2)
          exact ⟨le_trans (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))) hI.1, hI.2⟩
      energy_le := hA.2.2.2 }

lemma buildStage_subset (r : ℕ) (hr : 2 ≤ r) (k : ℕ) :
    (buildStage r hr k).S ⊆ (buildStage r hr (k + 1)).S :=
  Finset.subset_union_left

lemma buildStage_new_ge (r : ℕ) (hr : 2 ≤ r) (k : ℕ) {x : ℕ}
    (hx : x ∈ (buildStage r hr (k + 1)).S) (hnot : x ∉ (buildStage r hr k).S) :
    ((4 * r) ^ r) ^ (k + 1) ≤ x := by
  dsimp [buildStage] at hx
  rcases Finset.mem_union.mp hx with h1 | h2
  · exact absurd h1 hnot
  · have hspec := (exists_next_block r (k + 1) hr (Nat.succ_pos k) (buildStage r hr k).S
      (buildStage r hr k).card_le (by simpa using (buildStage r hr k).energy_le)).choose_spec
    exact (Finset.mem_Ico.mp (hspec.1 h2)).1

lemma buildStage_mono (r : ℕ) (hr : 2 ≤ r) {j k : ℕ} (hjk : j ≤ k) :
    (buildStage r hr j).S ⊆ (buildStage r hr k).S := by
  induction hjk with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact Finset.Subset.trans ih (buildStage_subset r hr _)

lemma buildStage_lt_mem (r : ℕ) (hr : 2 ≤ r) {k j : ℕ} {x : ℕ}
    (hx : x ∈ (buildStage r hr j).S) (hlt : x < ((4 * r) ^ r) ^ (k + 1)) :
    x ∈ (buildStage r hr k).S := by
  by_cases hjk : j ≤ k
  · exact buildStage_mono r hr hjk hx
  · push Not at hjk
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj : j = k
      · subst hj
        by_contra hnot
        have hge := buildStage_new_ge r hr j hx hnot
        omega
      · have hkj : k < j := by omega
        by_cases hmem : x ∈ (buildStage r hr j).S
        · exact ih hmem hkj
        · exfalso
          have hge := buildStage_new_ge r hr j hx hmem
          have hpow : ((4 * r) ^ r) ^ (k + 1) ≤ ((4 * r) ^ r) ^ (j + 1) :=
            Nat.pow_le_pow_right (Nat.one_le_pow r (4 * r) (by omega)) (by omega)
          omega

end RenyiProof

open scoped Classical in
/--
Erdős and Rényi proved by the probabilistic method that there exists a set $A$ such that
$$\sum_{n\leq x}f_r(n)^2 \ll x$$ and $$\lvert A\cap [1,x]\rvert\gg x^{1/r}$$ for all $x$.
-/
theorem erdos_1192.variants.renyi :
    ∀ r ≥ 2, ∃ A : Set ℕ,
      ((fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A r n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ))) ∧
      ((fun (x : ℕ) ↦ (x : ℝ) ^ (1 / (r : ℝ))) =O[atTop]
        (fun (x : ℕ) ↦ (count (· ∈ A) x : ℝ))) := by
  intro r hr
  set L := 4 * r
  set B := L ^ r
  have hL : 8 ≤ L := by omega
  have hB : 2 ≤ B := by
    calc 2 ≤ L := by omega
      _ = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ r := Nat.pow_le_pow_right (by omega) (by omega)
  let A : Set ℕ := ⋃ k : ℕ, ((RenyiProof.buildStage r hr k).S : Set ℕ)
  refine ⟨A, ?_, ?_⟩
  · -- 1. L² bound: ∑_{n ≤ x} f_r(A, r, n)^2 ≤ C r r * x
    rw [Asymptotics.isBigO_iff]
    refine ⟨(RenyiProof.C r r : ℝ), Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩⟩
    set k := Nat.log B x
    have hBk_le : B ^ k ≤ x := Nat.pow_log_le_self B (by omega)
    have hx_lt : x < B ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) x
    set S := (RenyiProof.buildStage r hr k).S
    have hf_eq : ∀ n ∈ range (x + 1), f_r A r n = f_r (S : Set ℕ) r n := by
      intro n hn
      have hnx : n ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      unfold f_r
      congr 1
      ext v
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hvA, hsum⟩
        refine ⟨fun i => ?_, hsum⟩
        have hvi_le : v i ≤ n := by
          rw [← hsum]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        rcases Set.mem_iUnion.mp (hvA i) with ⟨j, hj⟩
        exact RenyiProof.buildStage_lt_mem r hr hj (lt_of_le_of_lt (le_trans hvi_le hnx) hx_lt)
      · rintro ⟨hvS, hsum⟩
        exact ⟨fun i => Set.mem_iUnion.mpr ⟨k, hvS i⟩, hsum⟩
    have hsum_le : ∑ n ∈ range (x + 1), (f_r A r n) ^ 2 ≤ RenyiProof.C r r * x := by
      have h1 : ∑ n ∈ range (x + 1), (f_r A r n) ^ 2 =
          ∑ n ∈ range (x + 1), (f_r (S : Set ℕ) r n) ^ 2 :=
        Finset.sum_congr rfl fun n hn => by rw [hf_eq n hn]
      rw [h1]
      calc ∑ n ∈ range (x + 1), (f_r (S : Set ℕ) r n) ^ 2
          ≤ RenyiProof.energy S r := RenyiProof.sum_f_r_sq_le_energy S r x
        _ ≤ RenyiProof.C r r * L ^ (r * k) := (RenyiProof.buildStage r hr k).energy_le r le_rfl
        _ = RenyiProof.C r r * B ^ k := by simp only [B, pow_mul]
        _ ≤ RenyiProof.C r r * x := Nat.mul_le_mul_left _ hBk_le
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg x)]
    exact_mod_cast hsum_le
  · -- 2. Lower bound on |A ∩ [0, x)|: x^(1/r) ≤ 4 * L * count (· ∈ A) x for x ≥ 2 * B
    rw [Asymptotics.isBigO_iff]
    refine ⟨(8 * L : ℝ), Filter.eventually_atTop.mpr ⟨2 * B, fun x hx => ?_⟩⟩
    set k := Nat.log B (x / 2)
    have hx2_pos : x / 2 ≠ 0 := by omega
    have hBk_le : B ^ k ≤ x / 2 := Nat.pow_log_le_self B hx2_pos
    have hx2_lt : x / 2 < B ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) (x / 2)
    have h2Bk_le : 2 * B ^ k ≤ x := by omega
    have hx_lt : x < 2 * B ^ (k + 1) := by omega
    set S := (RenyiProof.buildStage r hr k).S
    have hS_sub : S ⊆ (Finset.range x).filter (fun a => a ∈ A) := by
      intro a ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Set.mem_iUnion.mpr ⟨k, ha⟩⟩
      exact lt_of_lt_of_le ((RenyiProof.buildStage r hr k).mem_bounds a ha).2 h2Bk_le
    have hcount_ge : L ^ k / 2 ≤ count (· ∈ A) x := by
      rw [Nat.count_eq_card_filter_range]
      exact le_trans (RenyiProof.buildStage r hr k).card_ge (Finset.card_le_card hS_sub)
    have hLk_ge : (L ^ k : ℝ) ≤ 4 * (count (· ∈ A) x : ℝ) := by
      have hk_ge : 1 ≤ k := by
        have hB_le : B ^ 1 ≤ x / 2 := by rw [pow_one]; omega
        exact Nat.le_log_of_pow_le (by omega) hB_le
      have hLk_ge2 : 2 ≤ L ^ k := by
        calc 2 ≤ L := by omega
          _ = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ k := Nat.pow_le_pow_right (by omega) hk_ge
      have hnat : L ^ k ≤ 4 * (L ^ k / 2) := by omega
      have hnat2 : L ^ k ≤ 4 * count (· ∈ A) x := le_trans hnat (Nat.mul_le_mul_left 4 hcount_ge)
      exact_mod_cast hnat2
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hx_real_lt : (x : ℝ) ≤ (2 : ℝ) * ((L : ℝ) ^ (k + 1)) ^ r := by
      have hnat : x ≤ 2 * (L ^ (k + 1)) ^ r := by
        calc x ≤ 2 * B ^ (k + 1) := le_of_lt hx_lt
          _ = 2 * (L ^ (k + 1)) ^ r := by simp only [B, ← pow_mul, mul_comm]
      exact_mod_cast hnat
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have h1r_nn : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
    calc (x : ℝ) ^ (1 / (r : ℝ))
        ≤ ((2 : ℝ) * ((L : ℝ) ^ (k + 1)) ^ r) ^ (1 / (r : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg x) hx_real_lt h1r_nn
      _ = (2 : ℝ) ^ (1 / (r : ℝ)) * (((L : ℝ) ^ (k + 1)) ^ r) ^ (1 / (r : ℝ)) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * ((L : ℝ) ^ (k + 1)) := by
          apply mul_le_mul
          · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
              rw [div_le_one hr_pos]; exact_mod_cast (by omega : 1 ≤ r))
          · rw [← Real.rpow_natCast ((L : ℝ) ^ (k + 1)) r, ← Real.rpow_mul (by positivity)]
            have : (r : ℝ) * (1 / (r : ℝ)) = 1 := mul_one_div_cancel (ne_of_gt hr_pos)
            rw [this, Real.rpow_one]
          · positivity
          · positivity
      _ = 2 * (L : ℝ) * ((L : ℝ) ^ k) := by rw [Real.rpow_one, pow_succ]; ring
      _ ≤ 2 * (L : ℝ) * (4 * (count (· ∈ A) x : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast hLk_ge
      _ = (8 * (L : ℝ)) * (count (· ∈ A) x : ℝ) := by ring
      -- Wait: 2 * L * 4 = 8 * L, let's use 8 * L as the constant!

end Erdos1192
