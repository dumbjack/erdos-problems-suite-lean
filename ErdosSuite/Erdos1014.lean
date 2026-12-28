module

public import Mathlib
public import ErdosSuite.Common

@[expose] public section

namespace SimpleGraph

/-- The classical two-color Ramsey number `R(k, l) = R(K_k, K_l)`. -/
noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

end SimpleGraph

open Filter

open scoped Topology

namespace Erdos1014

local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l

namespace UpperBoundProof

open SimpleGraph Finset

/-! ### 1. Basic Ramsey API and Erdős–Szekeres upper bound -/

private lemma isContained_completeGraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    (completeGraph (Fin k)).IsContained G ↔
      ∃ S : Finset V, S.card = k ∧ G.IsClique (S : Set V) := by
  constructor
  · rintro ⟨f⟩
    refine ⟨Finset.univ.image f.toHom, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
    · intro x hx y hy hxy
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
      rcases hx with ⟨i, rfl⟩
      rcases hy with ⟨j, rfl⟩
      have hij : i ≠ j := fun h => hxy (congrArg f.toHom h)
      exact f.toHom.map_rel hij
  · rintro ⟨S, hcard, hclique⟩
    have e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    refine ⟨⟨⟨fun i => (e i).1, ?_⟩, ?_⟩⟩
    · intro i j hij
      have hne : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
      exact hclique (e i).2 (e j).2 hne
    · intro i j hij
      exact e.injective (Subtype.ext hij)

private lemma isContained_completeGraph_compl_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (l : ℕ) :
    (completeGraph (Fin l)).IsContained Gᶜ ↔
      ∃ S : Finset V, S.card = l ∧ G.IsIndepSet (S : Set V) := by
  rw [isContained_completeGraph_iff]
  constructor <;> rintro ⟨S, hcard, h⟩ <;> refine ⟨S, hcard, ?_⟩
  · intro x hx y hy hxy hadj
    exact (h hx hy hxy).2 hadj
  · intro x hx y hy hxy
    exact ⟨hxy, h hx hy hxy⟩

private lemma ramseySet_one_left (l : ℕ) :
    ∀ C : SimpleGraph (Fin 1),
      (completeGraph (Fin 1)).IsContained C ∨ (completeGraph (Fin l)).IsContained Cᶜ := by
  intro C
  left
  rw [isContained_completeGraph_iff]
  refine ⟨Finset.univ, by simp, ?_⟩
  intro x _ y _ hxy
  exact (hxy (Subsingleton.elim x y)).elim

private lemma ramseySet_one_right (k : ℕ) :
    ∀ C : SimpleGraph (Fin 1),
      (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin 1)).IsContained Cᶜ := by
  intro C
  right
  rw [isContained_completeGraph_iff]
  refine ⟨Finset.univ, by simp, ?_⟩
  intro x _ y _ hxy
  exact (hxy (Subsingleton.elim x y)).elim

private lemma ramseySet_mono {k l n m : ℕ} (hnm : n ≤ m)
    (hn : ∀ C : SimpleGraph (Fin n),
      (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin l)).IsContained Cᶜ) :
    ∀ C : SimpleGraph (Fin m),
      (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin l)).IsContained Cᶜ := by
  intro C
  let emb : Fin n ↪ Fin m := Fin.castLEEmb hnm
  let C' : SimpleGraph (Fin n) := C.comap emb
  have hC' := hn C'
  rcases hC' with h | h
  · left
    rcases h with ⟨f⟩
    exact ⟨⟨⟨emb ∘ f.toHom, fun {i j} hij => f.toHom.map_rel hij⟩, emb.injective.comp f.injective⟩⟩
  · right
    rcases h with ⟨f⟩
    refine ⟨⟨⟨emb ∘ f.toHom, ?_⟩, emb.injective.comp f.injective⟩⟩
    intro i j hij
    have h1 := f.toHom.map_rel hij
    exact ⟨fun heq => h1.1 (emb.injective heq), h1.2⟩

private lemma ramseySet_step {k l n₁ n₂ : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l)
    (h₁ : ∀ C : SimpleGraph (Fin n₁),
      (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin (l + 1))).IsContained Cᶜ)
    (h₂ : ∀ C : SimpleGraph (Fin n₂),
      (completeGraph (Fin (k + 1))).IsContained C ∨ (completeGraph (Fin l)).IsContained Cᶜ) :
    ∀ C : SimpleGraph (Fin (n₁ + n₂)),
      (completeGraph (Fin (k + 1))).IsContained C ∨ (completeGraph (Fin (l + 1))).IsContained Cᶜ := by
  intro C
  classical
  have hpos : 0 < n₁ + n₂ := by
    by_contra h0
    have hn1 : n₁ = 0 := by omega
    have hn2 : n₂ = 0 := by omega
    subst hn1
    have hbot := h₁ ⊥
    rcases hbot with h | h
    · rw [isContained_completeGraph_iff] at h
      rcases h with ⟨S, hcard, _⟩
      have : S.card = 0 := by rw [Finset.eq_empty_of_isEmpty S]; rfl
      omega
    · rw [isContained_completeGraph_iff] at h
      rcases h with ⟨S, hcard, _⟩
      have : S.card = 0 := by rw [Finset.eq_empty_of_isEmpty S]; rfl
      omega
  let v₀ : Fin (n₁ + n₂) := ⟨0, hpos⟩
  let N1 : Finset (Fin (n₁ + n₂)) := Finset.univ.filter fun u => C.Adj v₀ u
  let N2 : Finset (Fin (n₁ + n₂)) := (Finset.univ.erase v₀).filter fun u => ¬ C.Adj v₀ u
  have hcard_sum : N1.card + N2.card = n₁ + n₂ - 1 := by
    have hdisj : Disjoint N1 N2 := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [N1, N2, Finset.mem_filter] at hu1 hu2
      exact hu2.2 hu1.2
    have hunion : N1 ∪ N2 = Finset.univ.erase v₀ := by
      ext u
      simp only [N1, N2, Finset.mem_union, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_univ, and_true, true_and]
      constructor
      · rintro (hadj | ⟨hne, _⟩)
        · exact (C.ne_of_adj hadj).symm
        · exact hne
      · intro hne
        by_cases hadj : C.Adj v₀ u
        · exact Or.inl hadj
        · exact Or.inr ⟨hne, hadj⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ v₀),
      Finset.card_univ, Fintype.card_fin]
  by_cases hN1 : n₁ ≤ N1.card
  · -- Apply h₁ to `N1`
    have e : Fin N1.card ≃ N1 := (Fintype.equivFinOfCardEq (by simp)).symm
    let C1 : SimpleGraph (Fin N1.card) := C.comap (e.toEmbedding.trans (Function.Embedding.subtype _))
    rcases ramseySet_mono hN1 h₁ C1 with h | h
    · left
      rw [isContained_completeGraph_iff] at h ⊢
      rcases h with ⟨S, hcard, hcl⟩
      let S' : Finset (Fin (n₁ + n₂)) := S.image fun i => (e i).1
      have hS'_card : S'.card = k := by
        rw [Finset.card_image_of_injective _ (fun i j hij => e.injective (Subtype.ext hij)), hcard]
      have hv0_not : v₀ ∉ S' := by
        intro hmem
        simp only [S', Finset.mem_image] at hmem
        rcases hmem with ⟨i, _, hi⟩
        have hmemN1 : (e i).1 ∈ N1 := (e i).2
        simp only [N1, Finset.mem_filter, hi] at hmemN1
        exact C.loopless.irrefl v₀ hmemN1.2
      refine ⟨insert v₀ S', by rw [Finset.card_insert_of_notMem hv0_not, hS'_card], ?_⟩
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · simp only [S', Finset.coe_image, Set.mem_image] at hy
        rcases hy with ⟨j, _, rfl⟩
        exact (Finset.mem_filter.mp (e j).2).2
      · simp only [S', Finset.coe_image, Set.mem_image] at hx
        rcases hx with ⟨i, _, rfl⟩
        exact (C.adj_comm _ _).mp (Finset.mem_filter.mp (e i).2).2
      · simp only [S', Finset.coe_image, Set.mem_image] at hx hy
        rcases hx with ⟨i, hi, rfl⟩
        rcases hy with ⟨j, hj, rfl⟩
        have hij : i ≠ j := fun h => hxy (congrArg (fun t => (e t).1) h)
        exact hcl hi hj hij
    · right
      rw [isContained_completeGraph_compl_iff] at h ⊢
      rcases h with ⟨S, hcard, hind⟩
      refine ⟨S.image fun i => (e i).1, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (fun i j hij => e.injective (Subtype.ext hij)), hcard]
      · intro x hx y hy hxy
        simp only [Finset.coe_image, Set.mem_image] at hx hy
        rcases hx with ⟨i, hi, rfl⟩
        rcases hy with ⟨j, hj, rfl⟩
        have hij : i ≠ j := fun h => hxy (congrArg (fun t => (e t).1) h)
        exact hind hi hj hij
  · -- Apply h₂ to `N2`
    have hN2 : n₂ ≤ N2.card := by omega
    have e : Fin N2.card ≃ N2 := (Fintype.equivFinOfCardEq (by simp)).symm
    let C2 : SimpleGraph (Fin N2.card) := C.comap (e.toEmbedding.trans (Function.Embedding.subtype _))
    rcases ramseySet_mono hN2 h₂ C2 with h | h
    · left
      rw [isContained_completeGraph_iff] at h ⊢
      rcases h with ⟨S, hcard, hcl⟩
      refine ⟨S.image fun i => (e i).1, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (fun i j hij => e.injective (Subtype.ext hij)), hcard]
      · intro x hx y hy hxy
        simp only [Finset.coe_image, Set.mem_image] at hx hy
        rcases hx with ⟨i, hi, rfl⟩
        rcases hy with ⟨j, hj, rfl⟩
        have hij : i ≠ j := fun h => hxy (congrArg (fun t => (e t).1) h)
        exact hcl hi hj hij
    · right
      rw [isContained_completeGraph_compl_iff] at h ⊢
      rcases h with ⟨S, hcard, hind⟩
      let S' : Finset (Fin (n₁ + n₂)) := S.image fun i => (e i).1
      have hS'_card : S'.card = l := by
        rw [Finset.card_image_of_injective _ (fun i j hij => e.injective (Subtype.ext hij)), hcard]
      have hv0_not : v₀ ∉ S' := by
        intro hmem
        simp only [S', Finset.mem_image] at hmem
        rcases hmem with ⟨i, _, hi⟩
        have hmemN2 : (e i).1 ∈ N2 := (e i).2
        simp only [N2, Finset.mem_filter, Finset.mem_erase, hi] at hmemN2
        exact hmemN2.1.1 rfl
      refine ⟨insert v₀ S', by rw [Finset.card_insert_of_notMem hv0_not, hS'_card], ?_⟩
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · simp only [S', Finset.coe_image, Set.mem_image] at hy
        rcases hy with ⟨j, _, rfl⟩
        exact (Finset.mem_filter.mp (e j).2).2
      · simp only [S', Finset.coe_image, Set.mem_image] at hx
        rcases hx with ⟨i, _, rfl⟩
        intro hadj
        exact (Finset.mem_filter.mp (e i).2).2 ((C.adj_comm _ _).mp hadj)
      · simp only [S', Finset.coe_image, Set.mem_image] at hx hy
        rcases hx with ⟨i, hi, rfl⟩
        rcases hy with ⟨j, hj, rfl⟩
        have hij : i ≠ j := fun h => hxy (congrArg (fun t => (e t).1) h)
        exact hind hi hj hij

private lemma ramseySet_choose (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∀ C : SimpleGraph (Fin ((k + l - 2).choose (k - 1))),
      (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin l)).IsContained Cᶜ := by
  induction hsum : k + l using Nat.strong_induction_on generalizing k l with
  | _ s ih =>
    rw [← hsum]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [Nat.sub_self, Nat.choose_zero_right]
      exact ramseySet_one_left l
    rcases eq_or_lt_of_le hl with rfl | hl2
    · have hc : (k + 1 - 2).choose (k - 1) = 1 := by
        have : k + 1 - 2 = k - 1 := by omega
        rw [this, Nat.choose_self]
      rw [hc]
      exact ramseySet_one_right k
    have hk' : 1 ≤ k - 1 := by omega
    have hl' : 1 ≤ l - 1 := by omega
    have h1 := ih (k - 1 + l) (by omega) (k - 1) l hk' hl rfl
    have h2 := ih (k + (l - 1)) (by omega) k (l - 1) hk hl' rfl
    have hchoose : (k + l - 2).choose (k - 1) =
        (k - 1 + l - 2).choose (k - 1 - 1) + (k + (l - 1) - 2).choose (k - 1) := by
      have ha : k + l - 2 = (k + l - 3) + 1 := by omega
      have hb : k - 1 = (k - 2) + 1 := by omega
      have hc1 : k - 1 + l - 2 = k + l - 3 := by omega
      have hc2 : k - 1 - 1 = k - 2 := by omega
      have hc3 : k + (l - 1) - 2 = k + l - 3 := by omega
      rw [hc1, hc2, hc3, ha, hb, Nat.choose_succ_succ]
    rw [hchoose]
    have hstep := ramseySet_step hk' hl' (by rwa [Nat.sub_add_cancel hl])
      (by rwa [Nat.sub_add_cancel hk])
    rwa [Nat.sub_add_cancel hk, Nat.sub_add_cancel hl] at hstep

private lemma classicalRamsey_nonempty {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    { n : ℕ | ∀ (C : SimpleGraph (Fin n)),
      (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin l)).IsContained Cᶜ }.Nonempty :=
  ⟨(k + l - 2).choose (k - 1), ramseySet_choose k l hk hl⟩

private lemma classicalRamsey_spec {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∀ C : SimpleGraph (Fin R(k, l)),
      (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin l)).IsContained Cᶜ :=
  Nat.sInf_mem (classicalRamsey_nonempty hk hl)

private lemma classicalRamsey_le_choose {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    R(k, l) ≤ (k + l - 2).choose (k - 1) :=
  Nat.sInf_le (ramseySet_choose k l hk hl)

private lemma classicalRamsey_pos {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    0 < R(k, l) := by
  by_contra h0
  have hzero : R(k, l) = 0 := by omega
  have hspec := classicalRamsey_spec hk hl
  rw [hzero] at hspec
  rcases hspec ⊥ with h | h
  · rw [isContained_completeGraph_iff] at h
    rcases h with ⟨S, hcard, _⟩
    have : S.card = 0 := by rw [Finset.eq_empty_of_isEmpty S]; rfl
    omega
  · rw [isContained_completeGraph_iff] at h
    rcases h with ⟨S, hcard, _⟩
    have : S.card = 0 := by rw [Finset.eq_empty_of_isEmpty S]; rfl
    omega

private lemma classicalRamsey_gt_of_exists_graph {k l n : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l)
    (G : SimpleGraph (Fin n))
    (hK : ¬ (completeGraph (Fin k)).IsContained G)
    (hI : ¬ (completeGraph (Fin l)).IsContained Gᶜ) :
    n < R(k, l) := by
  by_contra hle
  push Not at hle
  rcases ramseySet_mono hle (classicalRamsey_spec hk hl) G with h | h
  · exact hK h
  · exact hI h

private lemma exists_critical_graph {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∃ G : SimpleGraph (Fin (R(k, l) - 1)),
      ¬ (completeGraph (Fin k)).IsContained G ∧
      ¬ (completeGraph (Fin l)).IsContained Gᶜ := by
  have hpos : 0 < R(k, l) := classicalRamsey_pos hk hl
  have hlt : R(k, l) - 1 < R(k, l) := by omega
  have hnot : ¬ ∀ C : SimpleGraph (Fin (R(k, l) - 1)),
      (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin l)).IsContained Cᶜ :=
    fun h => absurd (Nat.sInf_le h) (not_le_of_gt hlt)
  rcases not_forall.mp hnot with ⟨G, hG⟩
  exact ⟨G, not_or.mp hG⟩

/-! ### 2. Elementary counting / alteration lower bound for `R(k, l)` -/

/-- Ordered pairs `u < v` in `Fin n` representing undirected edges of `K_n`. -/
private abbrev Edge (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

private lemma card_edge (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  classical
  have h : Fintype.card (Edge n) = (Finset.univ.powersetCard 2 : Finset (Finset (Fin n))).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hbij : Fintype.card (Edge n) =
        ((Finset.univ : Finset (Fin n)).offDiag.filter fun p => p.1 < p.2).card := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e _
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
        exact ⟨ne_of_lt e.2, e.2⟩
      · intro e₁ _ e₂ _ h
        exact Subtype.ext h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
        exact ⟨⟨p, hp.2⟩, Finset.mem_univ _, rfl⟩
    rw [hbij]
    -- Count pairs `p.1 < p.2` is `n * (n - 1) / 2 = n.choose 2`
    have htwice : 2 * ((Finset.univ : Finset (Fin n)).offDiag.filter fun p => p.1 < p.2).card =
        (Finset.univ : Finset (Fin n)).offDiag.card := by
      let S₁ := (Finset.univ : Finset (Fin n)).offDiag.filter fun p => p.1 < p.2
      let S₂ := (Finset.univ : Finset (Fin n)).offDiag.filter fun p => p.2 < p.1
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [S₁, S₂, Finset.mem_filter] at h1 h2
        exact lt_asymm h1.2 h2.2
      have hunion : S₁ ∪ S₂ = (Finset.univ : Finset (Fin n)).offDiag := by
        ext p
        simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag,
          Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hne
          rcases lt_or_gt_of_ne hne with h | h
          · exact Or.inl ⟨hne, h⟩
          · exact Or.inr ⟨hne, h⟩
      have heq : S₁.card = S₂.card := by
        refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
        · intro p hp
          simp only [S₁, S₂, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
            Prod.fst_swap, Prod.snd_swap] at hp ⊢
          exact ⟨hp.1.symm, hp.2⟩
        · intro p₁ _ p₂ _ h
          exact Prod.swap_injective h
        · intro p hp
          simp only [S₂, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
          exact ⟨p.swap, by simp [S₁, Finset.mem_offDiag, hp.1.symm, hp.2], Prod.swap_swap p⟩
      change 2 * S₁.card = _
      rw [← hunion, Finset.card_union_of_disjoint hdisj, ← heq, two_mul]
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at htwice
    rw [Nat.choose_two_right]
    have hmul : n * n - n = n * (n - 1) := by
      cases n with
      | zero => simp
      | succ m => simp [Nat.mul_succ, Nat.succ_mul]
    omega
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_internal_edges {n : ℕ} (A : Finset (Fin n)) :
    (Finset.univ.filter fun e : Edge n => e.1.1 ∈ A ∧ e.1.2 ∈ A).card = A.card.choose 2 := by
  classical
  have e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (by simp)).symm
  let f : Edge A.card → Edge n := fun x =>
    if h : (e x.1.1).1 < (e x.1.2).1 then ⟨((e x.1.1).1, (e x.1.2).1), h⟩
    else ⟨((e x.1.2).1, (e x.1.1).1),
      lt_of_le_of_ne (le_of_not_gt h) (fun heq => ne_of_lt x.2 (e.injective (Subtype.ext heq.symm)))⟩
  rw [← card_edge A.card, ← Finset.card_univ]
  refine (Finset.card_bij (fun x _ => f x) ?_ ?_ ?_).symm
  · intro x _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    split_ifs <;> exact ⟨(e _).2, (e _).2⟩
  · intro x _ y _ hxy
    simp only [f] at hxy
    split_ifs at hxy with hx hy hy
    · have h1 := congrArg (fun t : Edge n => t.1.1) hxy
      have h2 := congrArg (fun t : Edge n => t.1.2) hxy
      exact Subtype.ext (Prod.ext (e.injective (Subtype.ext h1)) (e.injective (Subtype.ext h2)))
    · have h1 := congrArg (fun t : Edge n => t.1.1) hxy
      have h2 := congrArg (fun t : Edge n => t.1.2) hxy
      have hx1 : x.1.1 = y.1.2 := e.injective (Subtype.ext h1)
      have hx2 : x.1.2 = y.1.1 := e.injective (Subtype.ext h2)
      exfalso
      exact lt_asymm x.2 (hx1 ▸ hx2 ▸ y.2)
    · have h1 := congrArg (fun t : Edge n => t.1.1) hxy
      have h2 := congrArg (fun t : Edge n => t.1.2) hxy
      have hx1 : x.1.2 = y.1.1 := e.injective (Subtype.ext h1)
      have hx2 : x.1.1 = y.1.2 := e.injective (Subtype.ext h2)
      exfalso
      exact lt_asymm x.2 (hx1 ▸ hx2 ▸ y.2)
    · have h1 := congrArg (fun t : Edge n => t.1.1) hxy
      have h2 := congrArg (fun t : Edge n => t.1.2) hxy
      exact Subtype.ext (Prod.ext (e.injective (Subtype.ext h2)) (e.injective (Subtype.ext h1)))
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    let i := e.symm ⟨y.1.1, hy.1⟩
    let j := e.symm ⟨y.1.2, hy.2⟩
    have hij : i ≠ j := fun h => ne_of_lt y.2 (by
      have := congrArg (fun t => (e t).1) h
      simpa [i, j] using this)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨⟨(i, j), hlt⟩, Finset.mem_univ _, ?_⟩
      simp only [f, i, j, Equiv.apply_symm_apply, y.2, ↓reduceDIte]
    · refine ⟨⟨(j, i), hgt⟩, Finset.mem_univ _, ?_⟩
      have hnot : ¬ y.1.2 < y.1.1 := not_lt_of_gt y.2
      simp only [f, i, j, Equiv.apply_symm_apply, hnot, ↓reduceDIte]

/-- Graph on `Fin n` induced by an edge coloring `c : Edge n → Fin M` (edge iff color is `0`). -/
private def graphOfColoring {n M : ℕ} [NeZero M] (c : Edge n → Fin M) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v,
    (if hlt : u < v then c ⟨(u, v), hlt⟩ else c ⟨(v, u), lt_of_le_of_ne (le_of_not_gt hlt) h.symm⟩) = 0
  symm := ⟨fun u v => by
    rintro ⟨hne, hc⟩
    refine ⟨hne.symm, ?_⟩
    split_ifs at hc ⊢ with h1 h2 h2
    · exact (lt_asymm h1 h2).elim
    · exact hc
    · exact hc
    · exfalso; exact hne (le_antisymm (le_of_not_gt h1) (le_of_not_gt h2))⟩
  loopless := ⟨fun u => by rintro ⟨h, _⟩; exact h rfl⟩

private lemma graphOfColoring_adj_edge {n M : ℕ} [NeZero M] (c : Edge n → Fin M) (e : Edge n) :
    (graphOfColoring c).Adj e.1.1 e.1.2 ↔ c e = 0 := by
  simp only [graphOfColoring, e.2, ↓reduceDIte]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨ne_of_lt e.2, h⟩⟩

open Classical in
private lemma card_colorings_clique {n M : ℕ} [NeZero M] (A : Finset (Fin n)) :
    (Finset.univ.filter fun c : Edge n → Fin M =>
      (graphOfColoring c).IsClique (A : Set (Fin n))).card =
      M ^ (n.choose 2 - A.card.choose 2) := by
  let E : Finset (Edge n) := Finset.univ.filter fun e : Edge n => e.1.1 ∈ A ∧ e.1.2 ∈ A
  have hE : E.card = A.card.choose 2 := card_internal_edges A
  have hiff : ∀ c : Edge n → Fin M,
      (graphOfColoring c).IsClique (A : Set (Fin n)) ↔ ∀ e ∈ E, c e = 0 := by
    intro c
    constructor
    · intro hcl e he
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact (graphOfColoring_adj_edge c e).mp (hcl he.1 he.2 (ne_of_lt e.2))
    · intro hall u hu v hv huv
      have hu' : u ∈ A := Finset.mem_coe.mp hu
      have hv' : v ∈ A := Finset.mem_coe.mp hv
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact (graphOfColoring_adj_edge c ⟨(u, v), hlt⟩).mpr (hall _ (by simp [E, hu', hv']))
      · exact ((graphOfColoring c).adj_comm _ _).mp
          ((graphOfColoring_adj_edge c ⟨(v, u), hgt⟩).mpr (hall _ (by simp [E, hu', hv'])))
  simp_rw [hiff]
  have hcard : (Finset.univ.filter fun c : Edge n → Fin M => ∀ e ∈ E, c e = 0).card =
      Fintype.card ({ e : Edge n // e ∉ E } → Fin M) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun c _ e => c e.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro c₁ hc₁ c₂ hc₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      funext e
      by_cases he : e ∈ E
      · rw [hc₁ e he, hc₂ e he]
      · exact congrFun heq ⟨e, he⟩
    · intro g _
      refine ⟨fun e => if h : e ∈ E then 0 else g ⟨e, h⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro e he; simp [he]
      · funext ⟨e, he⟩; simp [he]
  rw [hcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe, card_edge, hE]

open Classical in
private lemma card_colorings_indep {n M : ℕ} [NeZero M] (B : Finset (Fin n)) :
    (Finset.univ.filter fun c : Edge n → Fin M =>
      (graphOfColoring c).IsIndepSet (B : Set (Fin n))).card =
      (M - 1) ^ (B.card.choose 2) * M ^ (n.choose 2 - B.card.choose 2) := by
  let E : Finset (Edge n) := Finset.univ.filter fun e : Edge n => e.1.1 ∈ B ∧ e.1.2 ∈ B
  have hE : E.card = B.card.choose 2 := card_internal_edges B
  have hiff : ∀ c : Edge n → Fin M,
      (graphOfColoring c).IsIndepSet (B : Set (Fin n)) ↔ ∀ e ∈ E, c e ≠ 0 := by
    intro c
    constructor
    · intro hind e he
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact mt (graphOfColoring_adj_edge c e).mpr (hind he.1 he.2 (ne_of_lt e.2))
    · intro hall u hu v hv huv hadj
      have hu' : u ∈ B := Finset.mem_coe.mp hu
      have hv' : v ∈ B := Finset.mem_coe.mp hv
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact hall ⟨(u, v), hlt⟩ (by simp [E, hu', hv']) ((graphOfColoring_adj_edge c ⟨(u, v), hlt⟩).mp hadj)
      · exact hall ⟨(v, u), hgt⟩ (by simp [E, hu', hv'])
          ((graphOfColoring_adj_edge c ⟨(v, u), hgt⟩).mp (((graphOfColoring c).adj_comm _ _).mp hadj))
  simp_rw [hiff]
  have hcard : (Finset.univ.filter fun c : Edge n → Fin M => ∀ e ∈ E, c e ≠ 0).card =
      Fintype.card (({ e : Edge n // e ∈ E } → { x : Fin M // x ≠ 0 }) ×
                    ({ e : Edge n // e ∉ E } → Fin M)) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun c hc => (fun e => ⟨c e.1, (Finset.mem_filter.mp hc).2 e.1 e.2⟩, fun e => c e.1))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      funext e
      by_cases he : e ∈ E
      · exact congrArg Subtype.val (congrFun h1 ⟨e, he⟩)
      · exact congrFun h2 ⟨e, he⟩
    · rintro ⟨g₁, g₂⟩ _
      refine ⟨fun e => if h : e ∈ E then (g₁ ⟨e, h⟩).1 else g₂ ⟨e, h⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro e he; simp [he, (g₁ ⟨e, he⟩).2]
      · apply Prod.ext
        · funext ⟨e, he⟩; simp [he]
        · funext ⟨e, he⟩; simp [he]
  rw [hcard, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_fin,
      show Fintype.card { x : Fin M // x = 0 } = 1 by
        rw [Fintype.card_subtype_eq],
      Fintype.card_coe, card_edge, hE]

/-- Alteration lower bound: if `C(n,k) M^{-C(k,2)} + n C(n,l) (1 - 1/M)^{C(l,2)} < ⌊n/2⌋`,
then `n / 2 < R(k, l)`. -/
private lemma ramsey_alteration {k l n M : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hM : 2 ≤ M)
    (hsum : (n.choose k : ℝ) * ((M : ℝ) ^ (k.choose 2))⁻¹ +
      (n : ℝ) * (n.choose l : ℝ) * (1 - (M : ℝ)⁻¹) ^ (l.choose 2) < (n / 2 : ℕ)) :
    n - n / 2 < R(k, l) := by
  classical
  have : NeZero M := ⟨by omega⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  -- Count cliques + n * indep sets over all colorings `c : Edge n → Fin M`
  let cliques (c : Edge n → Fin M) : Finset (Finset (Fin n)) :=
    (Finset.univ.powersetCard k).filter fun A => (graphOfColoring c).IsClique (A : Set (Fin n))
  let indeps (c : Edge n → Fin M) : Finset (Finset (Fin n)) :=
    (Finset.univ.powersetCard l).filter fun B => (graphOfColoring c).IsIndepSet (B : Set (Fin n))
  have hsum_cliques :
      ∑ c : Edge n → Fin M, (cliques c).card =
      n.choose k * M ^ (n.choose 2 - k.choose 2) := by
    simp_rw [cliques, Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ c : Edge n → Fin M, (if (graphOfColoring c).IsClique (A : Set (Fin n)) then 1 else 0) =
        M ^ (n.choose 2 - k.choose 2) := by
      intro A hA
      rw [← Finset.card_filter, card_colorings_clique (M := M), (Finset.mem_powersetCard.mp hA).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_indeps :
      ∑ c : Edge n → Fin M, (indeps c).card =
      n.choose l * ((M - 1) ^ (l.choose 2) * M ^ (n.choose 2 - l.choose 2)) := by
    simp_rw [indeps, Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ B ∈ (Finset.univ : Finset (Fin n)).powersetCard l,
        ∑ c : Edge n → Fin M, (if (graphOfColoring c).IsIndepSet (B : Set (Fin n)) then 1 else 0) =
        (M - 1) ^ (l.choose 2) * M ^ (n.choose 2 - l.choose 2) := by
      intro B hB
      rw [← Finset.card_filter, card_colorings_indep (M := M), (Finset.mem_powersetCard.mp hB).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- Total coloring count is `M ^ (n.choose 2)`
  have htotal : (Finset.univ : Finset (Edge n → Fin M)).card = M ^ (n.choose 2) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_edge]
  -- Show total sum < (n / 2) * M ^ (n.choose 2)
  have hsum_lt :
      ∑ c : Edge n → Fin M, ((cliques c).card + n * (indeps c).card) <
      (n / 2) * M ^ (n.choose 2) := by
    have hcast : ((∑ c : Edge n → Fin M, ((cliques c).card + n * (indeps c).card) : ℕ) : ℝ) <
        (((n / 2) * M ^ (n.choose 2) : ℕ) : ℝ) := by
      push_cast
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : (∑ c : Edge n → Fin M, ((cliques c).card : ℝ)) =
          (n.choose k : ℝ) * (M : ℝ) ^ (n.choose 2 - k.choose 2) := by
        exact_mod_cast hsum_cliques
      have h2 : (∑ c : Edge n → Fin M, ((indeps c).card : ℝ)) =
          (n.choose l : ℝ) * (((M - 1 : ℕ) : ℝ) ^ (l.choose 2) * (M : ℝ) ^ (n.choose 2 - l.choose 2)) := by
        exact_mod_cast hsum_indeps
      rw [h1, h2]
      have hterm1 : (n.choose k : ℝ) * (M : ℝ) ^ (n.choose 2 - k.choose 2) ≤
          (n.choose k : ℝ) * ((M : ℝ) ^ (k.choose 2))⁻¹ * (M : ℝ) ^ (n.choose 2) := by
        by_cases hkn : k ≤ n
        · have hle : k.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hkn
          rw [mul_assoc, mul_comm ((M : ℝ) ^ (k.choose 2))⁻¹, ← pow_sub₀ _ hM_pos.ne' hle]
        · have : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [this]
      have hterm2 : (n : ℝ) * ((n.choose l : ℝ) * (((M - 1 : ℕ) : ℝ) ^ (l.choose 2) *
            (M : ℝ) ^ (n.choose 2 - l.choose 2))) ≤
          (n : ℝ) * (n.choose l : ℝ) * (1 - (M : ℝ)⁻¹) ^ (l.choose 2) * (M : ℝ) ^ (n.choose 2) := by
        by_cases hln : l ≤ n
        · have hle : l.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hln
          have hM1 : ((M - 1 : ℕ) : ℝ) / (M : ℝ) = 1 - (M : ℝ)⁻¹ := by
            rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one, sub_div, div_self hM_pos.ne', one_div]
          have heq : ((M - 1 : ℕ) : ℝ) ^ (l.choose 2) * (M : ℝ) ^ (n.choose 2 - l.choose 2) =
              (1 - (M : ℝ)⁻¹) ^ (l.choose 2) * (M : ℝ) ^ (n.choose 2) := by
            rw [← hM1, div_pow, pow_sub₀ _ hM_pos.ne' hle]
            ring
          rw [heq]; ring_nf; exact le_rfl
        · have : n.choose l = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [this]
      have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ (n.choose 2) := pow_pos hM_pos _
      calc (n.choose k : ℝ) * (M : ℝ) ^ (n.choose 2 - k.choose 2) +
            (n : ℝ) * ((n.choose l : ℝ) * (((M - 1 : ℕ) : ℝ) ^ (l.choose 2) *
              (M : ℝ) ^ (n.choose 2 - l.choose 2)))
          ≤ ((n.choose k : ℝ) * ((M : ℝ) ^ (k.choose 2))⁻¹ +
              (n : ℝ) * (n.choose l : ℝ) * (1 - (M : ℝ)⁻¹) ^ (l.choose 2)) *
              (M : ℝ) ^ (n.choose 2) := by linarith
        _ < ((n / 2 : ℕ) : ℝ) * (M : ℝ) ^ (n.choose 2) := by
            exact mul_lt_mul_of_pos_right hsum hMpow_pos
    exact_mod_cast hcast
  -- Pigeonhole: exists a coloring `c` with `|cliques c| + n * |indeps c| < n / 2`
  have hex : ∃ c : Edge n → Fin M, (cliques c).card + n * (indeps c).card < n / 2 := by
    by_contra hall
    push Not at hall
    have hge : (n / 2) * M ^ (n.choose 2) ≤
        ∑ c : Edge n → Fin M, ((cliques c).card + n * (indeps c).card) := by
      calc (n / 2) * M ^ (n.choose 2)
          = ∑ _c : Edge n → Fin M, (n / 2) := by
            rw [Finset.sum_const, htotal, smul_eq_mul, mul_comm]
        _ ≤ ∑ c : Edge n → Fin M, ((cliques c).card + n * (indeps c).card) :=
            Finset.sum_le_sum fun c _ => hall c
    omega
  rcases hex with ⟨c, hc⟩
  have hno_indep : (indeps c).card = 0 := by
    by_contra hne
    have hge1 : 1 ≤ (indeps c).card := Nat.pos_of_ne_zero hne
    have : n ≤ n * (indeps c).card := Nat.le_mul_of_pos_right n hge1
    omega
  have hcl_lt : (cliques c).card < n / 2 := by omega
  -- Delete one vertex from each `k`-clique
  have hne_cl : ∀ A ∈ cliques c, A.Nonempty := fun A hA => by
    have hcA := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
    exact Finset.card_pos.mp (by omega)
  let del : Finset (Fin n) := (cliques c).attach.image fun ⟨A, hA⟩ => (hne_cl A hA).choose
  have hdel_card : del.card ≤ (cliques c).card := by
    calc del.card ≤ (cliques c).attach.card := Finset.card_image_le
      _ = (cliques c).card := Finset.card_attach
  let keep : Finset (Fin n) := Finset.univ \ del
  have hkeep_card : n - n / 2 ≤ keep.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ del), Finset.card_univ, Fintype.card_fin]
    omega
  -- Induced subgraph on `keep` has no `K_k` and no `I_l`
  have e : Fin keep.card ≃ keep := (Fintype.equivFinOfCardEq (by simp)).symm
  let H : SimpleGraph (Fin keep.card) :=
    (graphOfColoring c).comap (e.toEmbedding.trans (Function.Embedding.subtype _))
  have hH_noK : ¬ (completeGraph (Fin k)).IsContained H := by
    rw [isContained_completeGraph_iff]
    rintro ⟨S, hScard, hScl⟩
    let A : Finset (Fin n) := S.image fun i => (e i).1
    have hAcard : A.card = k := by
      rw [Finset.card_image_of_injective _ (fun i j hij => e.injective (Subtype.ext hij)), hScard]
    have hAcl : (graphOfColoring c).IsClique (A : Set (Fin n)) := by
      intro x hx y hy hxy
      simp only [A, Finset.coe_image, Set.mem_image] at hx hy
      rcases hx with ⟨i, hi, rfl⟩
      rcases hy with ⟨j, hj, rfl⟩
      exact hScl hi hj (fun h => hxy (congrArg (fun t => (e t).1) h))
    have hAmem : A ∈ cliques c := by
      simp only [cliques, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, hAcard⟩, hAcl⟩
    have hchosen_mem_A : (hne_cl A hAmem).choose ∈ A := (hne_cl A hAmem).choose_spec
    have hchosen_del : (hne_cl A hAmem).choose ∈ del :=
      Finset.mem_image.mpr ⟨⟨A, hAmem⟩, Finset.mem_attach _ _, rfl⟩
    simp only [A, Finset.mem_image] at hchosen_mem_A
    rcases hchosen_mem_A with ⟨i, _, hi⟩
    have hmem_keep : (e i).1 ∈ keep := (e i).2
    rw [hi] at hmem_keep
    exact (Finset.mem_sdiff.mp hmem_keep).2 hchosen_del
  have hH_noI : ¬ (completeGraph (Fin l)).IsContained Hᶜ := by
    rw [isContained_completeGraph_compl_iff]
    rintro ⟨S, hScard, hSind⟩
    let B : Finset (Fin n) := S.image fun i => (e i).1
    have hBcard : B.card = l := by
      rw [Finset.card_image_of_injective _ (fun i j hij => e.injective (Subtype.ext hij)), hScard]
    have hBind : (graphOfColoring c).IsIndepSet (B : Set (Fin n)) := by
      intro x hx y hy hxy
      simp only [B, Finset.coe_image, Set.mem_image] at hx hy
      rcases hx with ⟨i, hi, rfl⟩
      rcases hy with ⟨j, hj, rfl⟩
      exact hSind hi hj (fun h => hxy (congrArg (fun t => (e t).1) h))
    have hBmem : B ∈ indeps c := by
      simp only [indeps, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, hBcard⟩, hBind⟩
    exact absurd (Finset.card_pos.mpr ⟨B, hBmem⟩) (by omega)
  exact lt_of_le_of_lt hkeep_card (classicalRamsey_gt_of_exists_graph hk hl H hH_noK hH_noI)

/-- Asymptotic off-diagonal Ramsey lower bound: for fixed `k ≥ 3`,
`R(k, l) ≥ (1/4) * l^(k/2 - 1/8)` for all sufficiently large `l`. -/
private lemma classicalRamsey_lower_bound {k : ℕ} (hk : 3 ≤ k) :
    ∀ᶠ l : ℕ in atTop, (1 / 4 : ℝ) * (l : ℝ) ^ ((k : ℝ) / 2 - 1 / 8) ≤ (R(k, l) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hexp_pos : (0 : ℝ) < 1 / (4 * (k : ℝ)) := by positivity
  -- Use `log l / l^(1 / (4k)) → 0`
  have hlog : Tendsto (fun l : ℕ => Real.log (l : ℝ) / (l : ℝ) ^ (1 / (4 * (k : ℝ)))) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hexp_pos).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ l : ℕ in atTop,
      Real.log (l : ℝ) / (l : ℝ) ^ (1 / (4 * (k : ℝ))) < 1 / (32 * (k : ℝ)) :=
    hlog.eventually (gt_mem_nhds (by positivity))
  -- Also `l^(k/2 - 1/8) → ∞`
  have hα_pos : (0 : ℝ) < (k : ℝ) / 2 - 1 / 8 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hev_pow : ∀ᶠ l : ℕ in atTop, (20 : ℝ) ≤ (l : ℝ) ^ ((k : ℝ) / 2 - 1 / 8) :=
    ((tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (20 : ℝ))
  have hev_l : ∀ᶠ l : ℕ in atTop, 10 ≤ l := eventually_ge_atTop 10
  filter_upwards [hev_log, hev_pow, hev_l] with l hlog_l hpow_l hl10
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  have hl_ge2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 2 ≤ l)
  set n : ℕ := Nat.floor ((l : ℝ) ^ ((k : ℝ) / 2 - 1 / 8))
  have hn_ge20 : 20 ≤ n := Nat.le_floor hpow_l
  have hn_le : (n : ℝ) ≤ (l : ℝ) ^ ((k : ℝ) / 2 - 1 / 8) := Nat.floor_le (by positivity)
  have hn_gt : (l : ℝ) ^ ((k : ℝ) / 2 - 1 / 8) - 1 < (n : ℝ) := Nat.sub_one_lt_floor _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set M : ℕ := Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / (k : ℝ)))
  have hM_ge_rpow : (n : ℝ) ^ ((2 : ℝ) / (k : ℝ)) ≤ (M : ℝ) := Nat.le_ceil _
  have hM_ge2 : 2 ≤ M := by
    have h1 : (1 : ℝ) < (n : ℝ) ^ ((2 : ℝ) / (k : ℝ)) :=
      Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < n)) (by positivity)
    exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by simpa using h1))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_lt : (M : ℝ) ≤ 2 * (l : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) := by
    have h1 : (n : ℝ) ^ ((2 : ℝ) / (k : ℝ)) ≤ (l : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) := by
      calc (n : ℝ) ^ ((2 : ℝ) / (k : ℝ))
          ≤ ((l : ℝ) ^ ((k : ℝ) / 2 - 1 / 8)) ^ ((2 : ℝ) / (k : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hn_le (by positivity)
        _ = (l : ℝ) ^ (((k : ℝ) / 2 - 1 / 8) * ((2 : ℝ) / (k : ℝ))) :=
            (Real.rpow_mul hl_pos.le _ _).symm
        _ = (l : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) := by
            congr 1; field_simp [hk_pos.ne']; ring
    have h1_ge1 : (1 : ℝ) ≤ (l : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) := by
      refine Real.one_le_rpow (by linarith) ?_
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have : 1 / (4 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have hceil : (M : ℝ) < (n : ℝ) ^ ((2 : ℝ) / (k : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  -- Term 1: `C(n, k) / M^C(k, 2) ≤ n / 6`
  have hterm1 : (n.choose k : ℝ) * ((M : ℝ) ^ (k.choose 2))⁻¹ ≤ (n : ℝ) / 6 := by
    have hch : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
      have hdesc : (n.choose k) * k.factorial = n.descFactorial k := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      have hle : n.descFactorial k ≤ n ^ k := Nat.descFactorial_le_pow n k
      rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k)]
      exact_mod_cast hdesc.le.trans hle
    have hkfac : (6 : ℝ) ≤ (k.factorial : ℝ) := by
      have : 6 ≤ k.factorial := by
        calc 6 = Nat.factorial 3 := by decide
          _ ≤ k.factorial := Nat.factorial_le hk
      exact_mod_cast this
    have hMpow : (n : ℝ) ^ (k - 1) ≤ (M : ℝ) ^ (k.choose 2) := by
      have h1 : ((n : ℝ) ^ ((2 : ℝ) / (k : ℝ))) ^ (k.choose 2) ≤ (M : ℝ) ^ (k.choose 2) :=
        pow_le_pow_left₀ (by positivity) hM_ge_rpow _
      have h2 : ((n : ℝ) ^ ((2 : ℝ) / (k : ℝ))) ^ (k.choose 2) = (n : ℝ) ^ (k - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast]
        congr 1
        have hc2 : (k.choose 2 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) / 2 := by
          rw [Nat.choose_two_right]
          have hdvd : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
          rw [Nat.cast_div hdvd (by norm_num)]
          push_cast; rfl
        rw [hc2]
        field_simp [hk_pos.ne']
      linarith
    have hinv : ((M : ℝ) ^ (k.choose 2))⁻¹ ≤ ((n : ℝ) ^ (k - 1))⁻¹ :=
      inv_anti₀ (by positivity) hMpow
    calc (n.choose k : ℝ) * ((M : ℝ) ^ (k.choose 2))⁻¹
        ≤ ((n : ℝ) ^ k / (k.factorial : ℝ)) * ((n : ℝ) ^ (k - 1))⁻¹ := by gcongr
      _ = (n : ℝ) / (k.factorial : ℝ) := by
          have hk1 : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          rw [hk1]
          have hnp : (n : ℝ) ^ (k - 1) ≠ 0 := (pow_pos hn_pos _).ne'
          field_simp [hnp]
      _ ≤ (n : ℝ) / 6 := by gcongr
  -- Term 2: `n * C(n, l) * (1 - 1/M)^C(l, 2) < 1`
  have hterm2 : (n : ℝ) * (n.choose l : ℝ) * (1 - (M : ℝ)⁻¹) ^ (l.choose 2) < 1 := by
    have hch : (n.choose l : ℝ) ≤ (n : ℝ) ^ l := by
      exact_mod_cast Nat.choose_le_pow n l
    have hbase_nn : 0 ≤ 1 - (M : ℝ)⁻¹ := by
      have : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ M))
      linarith
    have h1m : (1 - (M : ℝ)⁻¹) ^ (l.choose 2) ≤ Real.exp (-((l.choose 2 : ℝ) / (M : ℝ))) := by
      have hbase : 1 - (M : ℝ)⁻¹ ≤ Real.exp (-(M : ℝ)⁻¹) := by
        linarith [Real.add_one_le_exp (-(M : ℝ)⁻¹)]
      calc (1 - (M : ℝ)⁻¹) ^ (l.choose 2)
          ≤ (Real.exp (-(M : ℝ)⁻¹)) ^ (l.choose 2) := pow_le_pow_left₀ hbase_nn hbase _
        _ = Real.exp (-((l.choose 2 : ℝ) / (M : ℝ))) := by
            rw [← Real.exp_nat_mul]
            congr 1; ring
    have hnl : (n : ℝ) * (n : ℝ) ^ l = Real.exp (((l + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
      rw [← pow_succ', ← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, mul_comm]
    -- Show `(l + 1) * log n < C(l, 2) / M`
    have hexp_lt : ((l + 1 : ℕ) : ℝ) * Real.log (n : ℝ) < (l.choose 2 : ℝ) / (M : ℝ) := by
      have hlogn : Real.log (n : ℝ) ≤ ((k : ℝ) / 2) * Real.log (l : ℝ) := by
        have h1 : Real.log (n : ℝ) ≤ Real.log ((l : ℝ) ^ ((k : ℝ) / 2 - 1 / 8)) :=
          Real.log_le_log hn_pos hn_le
        rw [Real.log_rpow hl_pos] at h1
        have hlogl_nn : 0 ≤ Real.log (l : ℝ) := Real.log_nonneg (by linarith)
        nlinarith
      have hc2_ge : (l : ℝ) ^ 2 / 4 ≤ (l.choose 2 : ℝ) := by
        have hdvd : 2 ∣ l * (l - 1) := Nat.even_mul_pred_self l |>.two_dvd
        rw [Nat.choose_two_right, Nat.cast_div hdvd (by norm_num)]
        have hl1 : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
        push_cast; rw [hl1]
        have : (10 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl10
        nlinarith
      have hlp1 : ((l + 1 : ℕ) : ℝ) ≤ 2 * (l : ℝ) := by
        push_cast
        have : (10 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl10
        linarith
      have hl_rpow_pos : (0 : ℝ) < (l : ℝ) ^ (1 / (4 * (k : ℝ))) := Real.rpow_pos_of_pos hl_pos _
      have hlog_bound : Real.log (l : ℝ) < (l : ℝ) ^ (1 / (4 * (k : ℝ))) / (32 * (k : ℝ)) := by
        have hlt := (div_lt_iff₀ hl_rpow_pos).mp hlog_l
        rwa [one_div_mul_eq_div] at hlt
      rw [lt_div_iff₀ hM_pos]
      have hl_split : (l : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) * (l : ℝ) ^ (1 / (4 * (k : ℝ))) = (l : ℝ) := by
        rw [← Real.rpow_add hl_pos, sub_add_cancel, Real.rpow_one]
      have hLHS : ((l + 1 : ℕ) : ℝ) * Real.log (n : ℝ) * (M : ℝ) < (l : ℝ) ^ 2 / 4 := by
        have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        calc ((l + 1 : ℕ) : ℝ) * Real.log (n : ℝ) * (M : ℝ)
            ≤ (2 * (l : ℝ)) * (((k : ℝ) / 2) * Real.log (l : ℝ)) *
                (2 * (l : ℝ) ^ (1 - 1 / (4 * (k : ℝ)))) := by
              gcongr
          _ = 2 * (k : ℝ) * (l : ℝ) * (l : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) * Real.log (l : ℝ) := by ring
          _ < 2 * (k : ℝ) * (l : ℝ) * (l : ℝ) ^ (1 - 1 / (4 * (k : ℝ))) *
                ((l : ℝ) ^ (1 / (4 * (k : ℝ))) / (32 * (k : ℝ))) := by
              gcongr
          _ = (l : ℝ) ^ 2 / 16 := by
              rw [mul_div_assoc', mul_assoc (2 * (k : ℝ) * (l : ℝ)), hl_split]
              field_simp [hk_pos.ne']
              ring
          _ < (l : ℝ) ^ 2 / 4 := by nlinarith
      linarith
    have hpow_nn : 0 ≤ (1 - (M : ℝ)⁻¹) ^ (l.choose 2) := pow_nonneg hbase_nn _
    calc (n : ℝ) * (n.choose l : ℝ) * (1 - (M : ℝ)⁻¹) ^ (l.choose 2)
        ≤ (n : ℝ) * (n : ℝ) ^ l * Real.exp (-((l.choose 2 : ℝ) / (M : ℝ))) := by
          gcongr
      _ = Real.exp (((l + 1 : ℕ) : ℝ) * Real.log (n : ℝ) - (l.choose 2 : ℝ) / (M : ℝ)) := by
          rw [hnl, ← Real.exp_add, ← sub_eq_add_neg]
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  -- Combine via `ramsey_alteration`
  have hcomb : (n.choose k : ℝ) * ((M : ℝ) ^ (k.choose 2))⁻¹ +
      (n : ℝ) * (n.choose l : ℝ) * (1 - (M : ℝ)⁻¹) ^ (l.choose 2) < (n / 2 : ℕ) := by
    have hn2 : (n : ℝ) / 3 ≤ ((n / 2 : ℕ) : ℝ) := by
      have : n ≤ 3 * (n / 2) := by omega
      have : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hn6 : (n : ℝ) / 6 + 1 < (n : ℝ) / 3 := by
      have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge20
      linarith
    linarith
  have hR_gt : n - n / 2 < R(k, l) :=
    ramsey_alteration (by omega : 1 ≤ k) (by omega : 1 ≤ l) hM_ge2 hcomb
  have hR_ge : ((n - n / 2 : ℕ) : ℝ) ≤ (R(k, l) : ℝ) := by exact_mod_cast hR_gt.le
  have hquarter : (1 / 4 : ℝ) * (l : ℝ) ^ ((k : ℝ) / 2 - 1 / 8) ≤ ((n - n / 2 : ℕ) : ℝ) := by
    have hhalf : (n : ℝ) / 2 ≤ ((n - n / 2 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - n / 2) := by omega
      have : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    linarith
  linarith

/-! ### 3. Dependent Random Choice -/

/-- Common neighborhood of a vertex set `S` in `G`. -/
private def commonNeighbors {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (S : Finset (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter fun v => ∀ u ∈ S, G.Adj v u

/-- Dependent Random Choice (Fox–Sudakov): if `G` on `Fin N` has minimum degree `≥ d`,
then there is `U ⊆ Fin N` such that every `s`-subset of `U` has `≥ m` common neighbors,
and `|U| * N^q ≥ N * d^q - C(N, s) * (m - 1)^q`. -/
private lemma dependent_random_choice {N d q s m : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hN : 0 < N)
    (hmin : ∀ v : Fin N, d ≤ G.degree v)
    (hs : 1 ≤ s) (hm : 1 ≤ m) :
    ∃ U : Finset (Fin N),
      (∀ S ∈ U.powersetCard s, m ≤ (commonNeighbors G S).card) ∧
      (N : ℝ) * (d : ℝ) ^ q - (N.choose s : ℝ) * ((m - 1 : ℕ) : ℝ) ^ q ≤
        (U.card : ℝ) * (N : ℝ) ^ q := by
  classical
  -- For each `q`-tuple `T : Fin q → Fin N`, let `A T` be its common neighborhood
  let A (T : Fin q → Fin N) : Finset (Fin N) :=
    Finset.univ.filter fun v => ∀ i : Fin q, G.Adj v (T i)
  -- Let `B T` be the set of bad `s`-subsets of `A T`
  let Bad : Finset (Finset (Fin N)) :=
    (Finset.univ.powersetCard s).filter fun S => (commonNeighbors G S).card < m
  let B (T : Fin q → Fin N) : Finset (Finset (Fin N)) :=
    Bad.filter fun S => S ⊆ A T
  -- Sum 1: `∑ T, |A T| = ∑ v, deg(v)^q ≥ N * d^q`
  have hsumA : N * d ^ q ≤ ∑ T : Fin q → Fin N, (A T).card := by
    simp_rw [A, Finset.card_filter]
    rw [Finset.sum_comm]
    have hrow : ∀ v : Fin N,
        ∑ T : Fin q → Fin N, (if ∀ i : Fin q, G.Adj v (T i) then 1 else 0) =
        (G.degree v) ^ q := by
      intro v
      rw [← Finset.card_filter]
      have hcard : (Finset.univ.filter fun T : Fin q → Fin N => ∀ i : Fin q, G.Adj v (T i)).card =
          Fintype.card (Fin q → G.neighborFinset v) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun T hT i => ⟨T i, (G.mem_neighborFinset v _).mpr ((Finset.mem_filter.mp hT).2 i)⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro T₁ _ T₂ _ heq
          funext i
          exact congrArg Subtype.val (congrFun heq i)
        · intro f _
          refine ⟨fun i => (f i).1, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro i; exact (G.mem_neighborFinset v _).mp (f i).2
          · funext i; rfl
      rw [hcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_neighborFinset_eq_degree]
    simp_rw [hrow]
    calc N * d ^ q = ∑ _v : Fin N, d ^ q := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ v : Fin N, (G.degree v) ^ q :=
            Finset.sum_le_sum fun v _ => Nat.pow_le_pow_left (hmin v) q
  -- Sum 2: `∑ T, |B T| ≤ C(N, s) * (m - 1)^q`
  have hsumB : ∑ T : Fin q → Fin N, (B T).card ≤ N.choose s * (m - 1) ^ q := by
    simp_rw [B, Finset.card_filter]
    rw [Finset.sum_comm]
    have hrow : ∀ S ∈ Bad,
        ∑ T : Fin q → Fin N, (if S ⊆ A T then 1 else 0) ≤ (m - 1) ^ q := by
      intro S hS
      rw [← Finset.card_filter]
      have hiff : ∀ T : Fin q → Fin N, S ⊆ A T ↔ ∀ i : Fin q, T i ∈ commonNeighbors G S := by
        intro T
        simp only [A, commonNeighbors, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · intro h i u hu; exact (G.adj_comm _ _).mp (h hu i)
        · intro h u hu i; exact (G.adj_comm _ _).mp (h i u hu)
      simp_rw [hiff]
      have hcard : (Finset.univ.filter fun T : Fin q → Fin N => ∀ i : Fin q, T i ∈ commonNeighbors G S).card =
          (commonNeighbors G S).card ^ q := by
        have heq : (Finset.univ.filter fun T : Fin q → Fin N => ∀ i : Fin q, T i ∈ commonNeighbors G S).card =
            Fintype.card (Fin q → commonNeighbors G S) := by
          rw [← Finset.card_univ]
          refine Finset.card_bij
            (fun T hT i => ⟨T i, (Finset.mem_filter.mp hT).2 i⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro T₁ _ T₂ _ heq; funext i; exact congrArg Subtype.val (congrFun heq i)
          · intro f _
            exact ⟨fun i => (f i).1, by simp [(f _).2], by funext i; rfl⟩
        rw [heq, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      rw [hcard]
      have hlt : (commonNeighbors G S).card < m := (Finset.mem_filter.mp hS).2
      exact Nat.pow_le_pow_left (by omega) q
    calc ∑ S ∈ Bad, ∑ T : Fin q → Fin N, (if S ⊆ A T then 1 else 0)
        ≤ ∑ _S ∈ Bad, (m - 1) ^ q := Finset.sum_le_sum hrow
      _ = Bad.card * (m - 1) ^ q := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ N.choose s * (m - 1) ^ q := by
          apply Nat.mul_le_mul_right
          calc Bad.card ≤ (Finset.univ.powersetCard s : Finset (Finset (Fin N))).card :=
                Finset.card_filter_le _ _
            _ = N.choose s := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- Pigeonhole over `T : Fin q → Fin N`
  have hsum_diff :
      (N : ℝ) * (d : ℝ) ^ q - (N.choose s : ℝ) * ((m - 1 : ℕ) : ℝ) ^ q ≤
      ∑ T : Fin q → Fin N, ((A T).card - (B T).card : ℝ) := by
    rw [Finset.sum_sub_distrib]
    have hA : (N : ℝ) * (d : ℝ) ^ q ≤ ∑ T : Fin q → Fin N, ((A T).card : ℝ) := by
      exact_mod_cast hsumA
    have hB : ∑ T : Fin q → Fin N, ((B T).card : ℝ) ≤ (N.choose s : ℝ) * ((m - 1 : ℕ) : ℝ) ^ q := by
      exact_mod_cast hsumB
    linarith
  have hex : ∃ T : Fin q → Fin N,
      (N : ℝ) * (d : ℝ) ^ q - (N.choose s : ℝ) * ((m - 1 : ℕ) : ℝ) ^ q ≤
      (((A T).card - (B T).card : ℝ)) * (N : ℝ) ^ q := by
    by_contra hall
    push Not at hall
    have hcardT : (Finset.univ : Finset (Fin q → Fin N)).card = N ^ q := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hNq_pos : (0 : ℝ) < (N : ℝ) ^ q := pow_pos (by positivity) q
    have hlt : ∑ T : Fin q → Fin N, ((A T).card - (B T).card : ℝ) <
        (N : ℝ) * (d : ℝ) ^ q - (N.choose s : ℝ) * ((m - 1 : ℕ) : ℝ) ^ q := by
      have h1 : ∀ T ∈ (Finset.univ : Finset (Fin q → Fin N)),
          ((A T).card - (B T).card : ℝ) <
          ((N : ℝ) * (d : ℝ) ^ q - (N.choose s : ℝ) * ((m - 1 : ℕ) : ℝ) ^ q) / (N : ℝ) ^ q := by
        intro T _
        rw [lt_div_iff₀ hNq_pos]
        exact hall T
      have hne : (Finset.univ : Finset (Fin q → Fin N)).Nonempty := by
        exact ⟨fun _ => ⟨0, hN⟩, Finset.mem_univ _⟩
      calc ∑ T : Fin q → Fin N, ((A T).card - (B T).card : ℝ)
          < ∑ _T : Fin q → Fin N,
              (((N : ℝ) * (d : ℝ) ^ q - (N.choose s : ℝ) * ((m - 1 : ℕ) : ℝ) ^ q) / (N : ℝ) ^ q) :=
            Finset.sum_lt_sum_of_nonempty hne h1
        _ = (N : ℝ) * (d : ℝ) ^ q - (N.choose s : ℝ) * ((m - 1 : ℕ) : ℝ) ^ q := by
            rw [Finset.sum_const, hcardT, nsmul_eq_mul]
            push_cast
            field_simp [hNq_pos.ne']
    linarith
  rcases hex with ⟨T, hT⟩
  -- Delete one vertex from each bad `s`-subset in `B T`
  have hne_B : ∀ S ∈ B T, S.Nonempty := fun S hS => by
    have hBad := (Finset.mem_filter.mp hS).1
    have hcS := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hBad).1).2
    exact Finset.card_pos.mp (by omega)
  let del : Finset (Fin N) := (B T).attach.image fun ⟨S, hS⟩ => (hne_B S hS).choose
  let U : Finset (Fin N) := A T \ del
  refine ⟨U, ?_, ?_⟩
  · intro S hS
    rcases Finset.mem_powersetCard.mp hS with ⟨hSU, hScard⟩
    by_contra hlt
    push Not at hlt
    have hSBad : S ∈ Bad := by
      simp only [Bad, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, hScard⟩, hlt⟩
    have hSB : S ∈ B T := by
      simp only [B, Finset.mem_filter]
      exact ⟨hSBad, hSU.trans Finset.sdiff_subset⟩
    have hmem_S : (hne_B S hSB).choose ∈ S := (hne_B S hSB).choose_spec
    have hmem_del : (hne_B S hSB).choose ∈ del :=
      Finset.mem_image.mpr ⟨⟨S, hSB⟩, Finset.mem_attach _ _, rfl⟩
    exact (Finset.mem_sdiff.mp (hSU hmem_S)).2 hmem_del
  · have hdel_le : del.card ≤ (B T).card := by
      calc del.card ≤ (B T).attach.card := Finset.card_image_le
        _ = (B T).card := Finset.card_attach
    have hU_ge : ((A T).card : ℝ) - ((B T).card : ℝ) ≤ (U.card : ℝ) := by
      have hnat : (A T).card ≤ U.card + del.card := by
        have hUeq : U.card + (A T ∩ del).card = (A T).card := Finset.card_sdiff_add_card_inter (A T) del
        have hinter : (A T ∩ del).card ≤ del.card := Finset.card_le_card Finset.inter_subset_right
        omega
      have hreal : ((A T).card : ℝ) ≤ (U.card : ℝ) + (del.card : ℝ) := by exact_mod_cast hnat
      have hdel_real : (del.card : ℝ) ≤ ((B T).card : ℝ) := by exact_mod_cast hdel_le
      linarith
    have hNq_nn : (0 : ℝ) ≤ (N : ℝ) ^ q := by positivity
    calc (N : ℝ) * (d : ℝ) ^ q - (N.choose s : ℝ) * ((m - 1 : ℕ) : ℝ) ^ q
        ≤ (((A T).card - (B T).card : ℝ)) * (N : ℝ) ^ q := hT
      _ ≤ (U.card : ℝ) * (N : ℝ) ^ q := mul_le_mul_of_nonneg_right hU_ge hNq_nn

/-! ### 4. Main quantitative ratio theorem -/

private lemma ramsey_ratio_step {k l : ℕ} (hk : 3 ≤ k) (hl : 1 ≤ l) :
    let s := (k + 1) / 2
    let t := k / 2
    let q := k ^ 2
    let N := R(k, l + 1) - 1
    (0 < N) →
    (((R(k, l + 1) - R(k, l) - 1 : ℕ) : ℝ) / (N : ℝ)) ^ q ≤
      ((R(s, l + 1) - 1 : ℕ) : ℝ) / (N : ℝ) +
      (N.choose s : ℝ) * (((R(t, l + 1) - 1 : ℕ) : ℝ) / (N : ℝ)) ^ q / (N : ℝ) := by
  intro s t q N hN_pos
  classical
  have hs : 1 ≤ s := by omega
  have ht : 1 ≤ t := by omega
  have hst : s + t = k := by omega
  obtain ⟨G, hnoK, hnoI⟩ := exists_critical_graph (by omega : 1 ≤ k) (by omega : 1 ≤ l + 1)
  -- Minimum degree bound: `δ(G) ≥ R(k, l + 1) - R(k, l) - 1`
  set d := R(k, l + 1) - R(k, l) - 1
  have hmin : ∀ v : Fin N, d ≤ G.degree v := by
    intro v
    let nonNbr : Finset (Fin N) := (Finset.univ.erase v).filter fun u => ¬ G.Adj v u
    have hnonNbr_lt : nonNbr.card < R(k, l) := by
      have e : Fin nonNbr.card ≃ nonNbr := (Fintype.equivFinOfCardEq (by simp)).symm
      let H : SimpleGraph (Fin nonNbr.card) :=
        G.comap (e.toEmbedding.trans (Function.Embedding.subtype _))
      refine classicalRamsey_gt_of_exists_graph (by omega : 1 ≤ k) hl H ?_ ?_
      · intro hK
        apply hnoK
        rw [isContained_completeGraph_iff] at hK ⊢
        rcases hK with ⟨S, hScard, hScl⟩
        refine ⟨S.image fun i => (e i).1, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ (fun i j hij => e.injective (Subtype.ext hij)), hScard]
        · intro x hx y hy hxy
          simp only [Finset.coe_image, Set.mem_image] at hx hy
          rcases hx with ⟨i, hi, rfl⟩
          rcases hy with ⟨j, hj, rfl⟩
          exact hScl hi hj (fun h => hxy (congrArg (fun x => (e x).1) h))
      · intro hI
        apply hnoI
        rw [isContained_completeGraph_compl_iff] at hI ⊢
        rcases hI with ⟨S, hScard, hSind⟩
        let S' : Finset (Fin N) := S.image fun i => (e i).1
        have hS'card : S'.card = l := by
          rw [Finset.card_image_of_injective _ (fun i j hij => e.injective (Subtype.ext hij)), hScard]
        have hv_not : v ∉ S' := by
          intro hmem
          simp only [S', Finset.mem_image] at hmem
          rcases hmem with ⟨i, _, hi⟩
          have := (e i).2
          simp only [nonNbr, Finset.mem_filter, Finset.mem_erase, hi] at this
          exact this.1.1 rfl
        refine ⟨insert v S', by rw [Finset.card_insert_of_notMem hv_not, hS'card], ?_⟩
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact (hxy rfl).elim
        · simp only [S', Finset.coe_image, Set.mem_image] at hy
          rcases hy with ⟨j, _, rfl⟩
          exact (Finset.mem_filter.mp (e j).2).2
        · simp only [S', Finset.coe_image, Set.mem_image] at hx
          rcases hx with ⟨i, _, rfl⟩
          intro hadj
          exact (Finset.mem_filter.mp (e i).2).2 ((G.adj_comm _ _).mp hadj)
        · simp only [S', Finset.coe_image, Set.mem_image] at hx hy
          rcases hx with ⟨i, hi, rfl⟩
          rcases hy with ⟨j, hj, rfl⟩
          exact hSind hi hj (fun h => hxy (congrArg (fun x => (e x).1) h))
    have hsum : G.degree v + nonNbr.card = N - 1 := by
      have hdisj : Disjoint (G.neighborFinset v) nonNbr := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        exact (Finset.mem_filter.mp hu2).2 ((G.mem_neighborFinset v u).mp hu1)
      have hunion : G.neighborFinset v ∪ nonNbr = Finset.univ.erase v := by
        ext u
        simp only [nonNbr, Finset.mem_union, mem_neighborFinset, Finset.mem_filter,
          Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro (hadj | ⟨hne, _⟩)
          · exact (G.ne_of_adj hadj).symm
          · exact hne
        · intro hne
          by_cases hadj : G.Adj v u
          · exact Or.inl hadj
          · exact Or.inr ⟨hne, hadj⟩
      rw [← card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint hdisj, hunion,
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    omega
  -- Apply Dependent Random Choice with `m = R(t, l + 1)`
  have hm_pos : 1 ≤ R(t, l + 1) := classicalRamsey_pos ht (by omega)
  obtain ⟨U, hU_common, hU_card⟩ := dependent_random_choice G hN_pos hmin hs hm_pos (q := q)
  -- Show `|U| ≤ R(s, l + 1) - 1`
  have hU_lt : U.card < R(s, l + 1) := by
    have e : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (by simp)).symm
    let GU : SimpleGraph (Fin U.card) :=
      G.comap (e.toEmbedding.trans (Function.Embedding.subtype _))
    refine classicalRamsey_gt_of_exists_graph hs (by omega : 1 ≤ l + 1) GU ?_ ?_
    · -- If `GU` has a `K_s`, its common neighborhood has `≥ R(t, l+1)` vertices, hence a `K_t`, giving `K_k`
      intro hKs
      rw [isContained_completeGraph_iff] at hKs
      rcases hKs with ⟨S₀, hS₀card, hS₀cl⟩
      let S : Finset (Fin N) := S₀.image fun i => (e i).1
      have hScard : S.card = s := by
        rw [Finset.card_image_of_injective _ (fun i j hij => e.injective (Subtype.ext hij)), hS₀card]
      have hSU : S ⊆ U := by
        intro x hx
        simp only [S, Finset.mem_image] at hx
        rcases hx with ⟨i, _, rfl⟩
        exact (e i).2
      have hScl : G.IsClique (S : Set (Fin N)) := by
        intro x hx y hy hxy
        simp only [S, Finset.coe_image, Set.mem_image] at hx hy
        rcases hx with ⟨i, hi, rfl⟩
        rcases hy with ⟨j, hj, rfl⟩
        exact hS₀cl hi hj (fun h => hxy (congrArg (fun x => (e x).1) h))
      let W : Finset (Fin N) := commonNeighbors G S
      have hWcard : R(t, l + 1) ≤ W.card := hU_common S (Finset.mem_powersetCard.mpr ⟨hSU, hScard⟩)
      have eW : Fin W.card ≃ W := (Fintype.equivFinOfCardEq (by simp)).symm
      let GW : SimpleGraph (Fin W.card) :=
        G.comap (eW.toEmbedding.trans (Function.Embedding.subtype _))
      rcases ramseySet_mono hWcard (classicalRamsey_spec ht (by omega : 1 ≤ l + 1)) GW with hKt | hIl
      · -- Combine `S` (`K_s`) and `T` (`K_t`) into `K_k`
        apply hnoK
        rw [isContained_completeGraph_iff] at hKt ⊢
        rcases hKt with ⟨T₀, hT₀card, hT₀cl⟩
        let T : Finset (Fin N) := T₀.image fun i => (eW i).1
        have hTcard : T.card = t := by
          rw [Finset.card_image_of_injective _ (fun i j hij => eW.injective (Subtype.ext hij)), hT₀card]
        have hdisj : Disjoint S T := by
          rw [Finset.disjoint_left]
          intro x hxS hxT
          simp only [T, Finset.mem_image] at hxT
          rcases hxT with ⟨j, _, rfl⟩
          have hmemW : (eW j).1 ∈ commonNeighbors G S := (eW j).2
          exact G.loopless.irrefl _ ((Finset.mem_filter.mp hmemW).2 _ hxS)
        refine ⟨S ∪ T, by rw [Finset.card_union_of_disjoint hdisj, hScard, hTcard, hst], ?_⟩
        intro x hx y hy hxy
        simp only [Finset.coe_union, Set.mem_union] at hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact hScl hx hy hxy
        · simp only [T, Finset.coe_image, Set.mem_image] at hy
          rcases hy with ⟨j, _, rfl⟩
          exact (G.adj_comm _ _).mp ((Finset.mem_filter.mp (eW j).2).2 x hx)
        · simp only [T, Finset.coe_image, Set.mem_image] at hx
          rcases hx with ⟨i, _, rfl⟩
          exact (Finset.mem_filter.mp (eW i).2).2 y hy
        · simp only [T, Finset.coe_image, Set.mem_image] at hx hy
          rcases hx with ⟨i, hi, rfl⟩
          rcases hy with ⟨j, hj, rfl⟩
          exact hT₀cl hi hj (fun h => hxy (congrArg (fun z => (eW z).1) h))
      · -- Contradicts `hnoI`
        apply hnoI
        rw [isContained_completeGraph_compl_iff] at hIl ⊢
        rcases hIl with ⟨T₀, hT₀card, hT₀ind⟩
        refine ⟨T₀.image fun i => (eW i).1, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ (fun i j hij => eW.injective (Subtype.ext hij)), hT₀card]
        · intro x hx y hy hxy
          simp only [Finset.coe_image, Set.mem_image] at hx hy
          rcases hx with ⟨i, hi, rfl⟩
          rcases hy with ⟨j, hj, rfl⟩
          exact hT₀ind hi hj (fun h => hxy (congrArg (fun z => (eW z).1) h))
    · intro hIl
      apply hnoI
      rw [isContained_completeGraph_compl_iff] at hIl ⊢
      rcases hIl with ⟨T₀, hT₀card, hT₀ind⟩
      refine ⟨T₀.image fun i => (e i).1, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (fun i j hij => e.injective (Subtype.ext hij)), hT₀card]
      · intro x hx y hy hxy
        simp only [Finset.coe_image, Set.mem_image] at hx hy
        rcases hx with ⟨i, hi, rfl⟩
        rcases hy with ⟨j, hj, rfl⟩
        exact hT₀ind hi hj (fun h => hxy (congrArg (fun z => (e z).1) h))
  -- Divide `hU_card` by `N^(q + 1)`
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hU_le : (U.card : ℝ) ≤ ((R(s, l + 1) - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : U.card ≤ R(s, l + 1) - 1)
  have h1 : (N : ℝ) * (d : ℝ) ^ q ≤
      ((R(s, l + 1) - 1 : ℕ) : ℝ) * (N : ℝ) ^ q +
      (N.choose s : ℝ) * ((R(t, l + 1) - 1 : ℕ) : ℝ) ^ q := by
    have hNq_nn : (0 : ℝ) ≤ (N : ℝ) ^ q := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hU_le hNq_nn]
  have hNq1_pos : (0 : ℝ) < (N : ℝ) ^ (q + 1) := pow_pos hN_rpos _
  have hdiv := div_le_div_of_nonneg_right h1 hNq1_pos.le
  rw [add_div] at hdiv
  have hL : (N : ℝ) * (d : ℝ) ^ q / (N : ℝ) ^ (q + 1) = ((d : ℝ) / (N : ℝ)) ^ q := by
    rw [div_pow, pow_succ']
    field_simp [hN_rpos.ne']
  have hR1 : ((R(s, l + 1) - 1 : ℕ) : ℝ) * (N : ℝ) ^ q / (N : ℝ) ^ (q + 1) =
      ((R(s, l + 1) - 1 : ℕ) : ℝ) / (N : ℝ) := by
    rw [pow_succ]
    field_simp [hN_rpos.ne']
  have hR2 : (N.choose s : ℝ) * ((R(t, l + 1) - 1 : ℕ) : ℝ) ^ q / (N : ℝ) ^ (q + 1) =
      (N.choose s : ℝ) * (((R(t, l + 1) - 1 : ℕ) : ℝ) / (N : ℝ)) ^ q / (N : ℝ) := by
    rw [div_pow, pow_succ]
    field_simp [hN_rpos.ne']
  linarith

private lemma choose_le_pow_real (a l : ℕ) (ha : 1 ≤ a) (hl : a ≤ l) :
    (R(a, l + 1) : ℝ) ≤ (2 * (l : ℝ)) ^ (a - 1) := by
  have h1 : R(a, l + 1) ≤ (a + l - 1).choose (a - 1) := by
    have := classicalRamsey_le_choose ha (by omega : 1 ≤ l + 1)
    rwa [show a + (l + 1) - 2 = a + l - 1 by omega] at this
  have h2 : (a + l - 1).choose (a - 1) ≤ (a + l - 1) ^ (a - 1) := Nat.choose_le_pow (a + l - 1) (a - 1)
  have h3 : (a + l - 1) ^ (a - 1) ≤ (2 * l) ^ (a - 1) := Nat.pow_le_pow_left (by omega) _
  exact_mod_cast (h1.trans (h2.trans h3))

end UpperBoundProof

/--
That proof in fact shows that
$$R(k,l+1)\leq (1+O(l^{-c/k^2}))R(k,l)$$
for some constant $c>0$.
-/
theorem erdos_1014.variants.upper_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, ∀ᶠ l : ℕ in atTop,
      (R(k, l + 1) : ℝ) ≤ (1 + C * (l : ℝ) ^ (-c / (k : ℝ) ^ 2)) * (R(k, l) : ℝ) := by
  refine ⟨1 / 4, by norm_num, fun k hk => ?_⟩
  set s := (k + 1) / 2
  set t := k / 2
  set q := k ^ 2
  have hs : 1 ≤ s := by omega
  have ht : 1 ≤ t := by omega
  have hq_pos : 0 < q := by positivity
  -- Choose explicit constant `C`
  set A1 : ℝ := (2 : ℝ) ^ (s - 1) * 8
  set A2 : ℝ := ((2 : ℝ) ^ (t - 1)) ^ q * (8 : ℝ) ^ (q + 1 - s)
  set C₀ : ℝ := (A1 + A2) ^ ((1 : ℝ) / (q : ℝ))
  refine ⟨4 * C₀ + 16, ?_⟩
  have hev_lb : ∀ᶠ l : ℕ in atTop,
      (1 / 4 : ℝ) * (l : ℝ) ^ ((k : ℝ) / 2 - 1 / 8) ≤ (R(k, l) : ℝ) :=
    UpperBoundProof.classicalRamsey_lower_bound hk
  have hev_lb1 : ∀ᶠ l : ℕ in atTop,
      (1 / 4 : ℝ) * ((l + 1 : ℕ) : ℝ) ^ ((k : ℝ) / 2 - 1 / 8) ≤ (R(k, l + 1) : ℝ) :=
    (tendsto_add_atTop_nat 1).eventually hev_lb
  have hα_pos : (0 : ℝ) < (k : ℝ) / 2 - 1 / 8 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hev_big : ∀ᶠ l : ℕ in atTop, (8 : ℝ) ≤ (l : ℝ) ^ ((k : ℝ) / 2 - 1 / 8) :=
    ((tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (8 : ℝ))
  have hev_small : ∀ᶠ l : ℕ in atTop,
      C₀ * (l : ℝ) ^ (-(1 / 4 : ℝ) / (k : ℝ) ^ 2) ≤ 1 / 2 := by
    have hpos : (0 : ℝ) < (1 / 4 : ℝ) / (k : ℝ) ^ 2 := by positivity
    have htend : Tendsto (fun l : ℕ => C₀ * (l : ℝ) ^ (-(1 / 4 : ℝ) / (k : ℝ) ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun l : ℕ => C₀ * (l : ℝ) ^ (-((1 / 4 : ℝ) / (k : ℝ) ^ 2))) atTop (𝓝 (C₀ * 0)) :=
        ((tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop).const_mul C₀
      rw [mul_zero] at h1
      refine h1.congr fun l => ?_
      rw [neg_div]
    exact htend.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev_k : ∀ᶠ l : ℕ in atTop, k ≤ l := eventually_ge_atTop k
  filter_upwards [hev_lb, hev_lb1, hev_big, hev_small, hev_k] with l hlb hlb1 hbig hsmall hkl
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
  set N := R(k, l + 1) - 1
  have hR1_ge : (1 / 4 : ℝ) * (l : ℝ) ^ ((k : ℝ) / 2 - 1 / 8) ≤ (R(k, l + 1) : ℝ) := by
    refine le_trans ?_ hlb1
    gcongr
    exact_mod_cast Nat.le_succ l
  have hN_ge : (1 / 8 : ℝ) * (l : ℝ) ^ ((k : ℝ) / 2 - 1 / 8) ≤ (N : ℝ) := by
    have hR1_ge2 : 2 ≤ R(k, l + 1) := by
      have : (2 : ℝ) ≤ (R(k, l + 1) : ℝ) := by linarith
      exact_mod_cast this
    have hN_cast : (N : ℝ) = (R(k, l + 1) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ R(k, l + 1)), Nat.cast_one]
    linarith
  have hN_pos : 0 < N := by
    have : (1 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hstep := UpperBoundProof.ramsey_ratio_step hk (by omega : 1 ≤ l) hN_pos
  -- Bound Term 1: `(R(s, l+1) - 1) / N ≤ A1 * l^(-3/8)`
  have hT1 : ((R(s, l + 1) - 1 : ℕ) : ℝ) / (N : ℝ) ≤ A1 * (l : ℝ) ^ (-(3 / 8 : ℝ)) := by
    have hRs : ((R(s, l + 1) - 1 : ℕ) : ℝ) ≤ (2 * (l : ℝ)) ^ (s - 1) := by
      calc ((R(s, l + 1) - 1 : ℕ) : ℝ)
          ≤ (R(s, l + 1) : ℝ) := by exact_mod_cast Nat.sub_le _ _
        _ ≤ (2 * (l : ℝ)) ^ (s - 1) := UpperBoundProof.choose_le_pow_real s l hs (by omega)
    have hmul : (2 * (l : ℝ)) ^ (s - 1) = (2 : ℝ) ^ (s - 1) * (l : ℝ) ^ ((s - 1 : ℕ) : ℝ) := by
      rw [mul_pow, Real.rpow_natCast]
    have hs_le : ((s - 1 : ℕ) : ℝ) ≤ (k : ℝ) / 2 - 1 / 2 := by
      have : 2 * (s - 1) + 1 ≤ k := by omega
      have : 2 * ((s - 1 : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have hpow_le : (l : ℝ) ^ ((s - 1 : ℕ) : ℝ) ≤ (l : ℝ) ^ ((k : ℝ) / 2 - 1 / 2) :=
      Real.rpow_le_rpow_of_exponent_le hl_ge1 hs_le
    calc ((R(s, l + 1) - 1 : ℕ) : ℝ) / (N : ℝ)
        ≤ ((2 : ℝ) ^ (s - 1) * (l : ℝ) ^ ((k : ℝ) / 2 - 1 / 2)) /
            ((1 / 8 : ℝ) * (l : ℝ) ^ ((k : ℝ) / 2 - 1 / 8)) := by
          apply div_le_div₀ (by positivity)
          · rw [hmul] at hRs; linarith [mul_le_mul_of_nonneg_left hpow_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (s - 1))]
          · positivity
          · exact hN_ge
      _ = A1 * ((l : ℝ) ^ ((k : ℝ) / 2 - 1 / 2) / (l : ℝ) ^ ((k : ℝ) / 2 - 1 / 8)) := by
          unfold A1; ring
      _ = A1 * (l : ℝ) ^ (-(3 / 8 : ℝ)) := by
          rw [← Real.rpow_sub hl_pos]; congr 2; ring
  -- Bound Term 2: `C(N, s) * ((R(t, l+1) - 1) / N)^q / N ≤ A2 * l^(-3/8)`
  have hT2 : (N.choose s : ℝ) * (((R(t, l + 1) - 1 : ℕ) : ℝ) / (N : ℝ)) ^ q / (N : ℝ) ≤
      A2 * (l : ℝ) ^ (-(3 / 8 : ℝ)) := by
    have hchN : (N.choose s : ℝ) ≤ (N : ℝ) ^ s := by exact_mod_cast Nat.choose_le_pow N s
    have hRt : ((R(t, l + 1) - 1 : ℕ) : ℝ) ≤ (2 * (l : ℝ)) ^ (t - 1) := by
      calc ((R(t, l + 1) - 1 : ℕ) : ℝ)
          ≤ (R(t, l + 1) : ℝ) := by exact_mod_cast Nat.sub_le _ _
        _ ≤ (2 * (l : ℝ)) ^ (t - 1) := UpperBoundProof.choose_le_pow_real t l ht (by omega)
    have hsq : s ≤ q + 1 := by
      have : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
      omega
    have hsimp : (N.choose s : ℝ) * (((R(t, l + 1) - 1 : ℕ) : ℝ) / (N : ℝ)) ^ q / (N : ℝ) ≤
        ((2 * (l : ℝ)) ^ (t - 1)) ^ q / (N : ℝ) ^ (q + 1 - s) := by
      have h1 : (N.choose s : ℝ) * (((R(t, l + 1) - 1 : ℕ) : ℝ) / (N : ℝ)) ^ q / (N : ℝ) ≤
          (N : ℝ) ^ s * (((2 * (l : ℝ)) ^ (t - 1)) / (N : ℝ)) ^ q / (N : ℝ) := by
        gcongr
      have h2 : (N : ℝ) ^ s * (((2 * (l : ℝ)) ^ (t - 1)) / (N : ℝ)) ^ q / (N : ℝ) =
          ((2 * (l : ℝ)) ^ (t - 1)) ^ q / (N : ℝ) ^ (q + 1 - s) := by
        rw [div_pow, mul_div_assoc, div_div, ← pow_succ, mul_div_assoc']
        have hpow : (N : ℝ) ^ (q + 1) = (N : ℝ) ^ s * (N : ℝ) ^ (q + 1 - s) := by
          rw [← pow_add, Nat.add_sub_of_le hsq]
        rw [hpow]
        have hNs : (N : ℝ) ^ s ≠ 0 := (pow_pos hN_rpos _).ne'
        field_simp [hNs]
      linarith
    have hnum : ((2 * (l : ℝ)) ^ (t - 1)) ^ q =
        ((2 : ℝ) ^ (t - 1)) ^ q * (l : ℝ) ^ (((q * (t - 1) : ℕ) : ℝ)) := by
      rw [mul_pow, mul_pow]
      congr 1
      rw [← pow_mul, mul_comm (t - 1) q, Real.rpow_natCast]
    have hden : ((1 / 8 : ℝ) * (l : ℝ) ^ ((k : ℝ) / 2 - 1 / 8)) ^ (q + 1 - s) ≤
        (N : ℝ) ^ (q + 1 - s) := pow_le_pow_left₀ (by positivity) hN_ge _
    have hden_eq : ((1 / 8 : ℝ) * (l : ℝ) ^ ((k : ℝ) / 2 - 1 / 8)) ^ (q + 1 - s) =
        (1 / 8 : ℝ) ^ (q + 1 - s) * (l : ℝ) ^ (((q + 1 - s : ℕ) : ℝ) * ((k : ℝ) / 2 - 1 / 8)) := by
      rw [mul_pow, ← Real.rpow_natCast ((l : ℝ) ^ _), ← Real.rpow_mul hl_pos.le,
          mul_comm ((k : ℝ) / 2 - 1 / 8)]
    -- Exponent comparison: `q*(t-1) - (q+1-s)*(k/2 - 1/8) ≤ -3/8`
    have hexp_le : (((q * (t - 1) : ℕ) : ℝ)) -
        ((q + 1 - s : ℕ) : ℝ) * ((k : ℝ) / 2 - 1 / 8) ≤ -(3 / 8 : ℝ) := by
      have ht_le : ((t - 1 : ℕ) : ℝ) ≤ (k : ℝ) / 2 - 1 := by
        have : 2 * (t - 1) + 2 ≤ k := by omega
        have : 2 * ((t - 1 : ℕ) : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      have hqs_ge : (k : ℝ) ^ 2 - (k : ℝ) / 2 ≤ ((q + 1 - s : ℕ) : ℝ) := by
        have : 2 * q + 2 - 2 * s ≥ 2 * k ^ 2 - k := by omega
        have h1 : 2 * (q + 1 - s) + k ≥ 2 * k ^ 2 := by omega
        have h2 : 2 * ((q + 1 - s : ℕ) : ℝ) + (k : ℝ) ≥ 2 * (k : ℝ) ^ 2 := by exact_mod_cast h1
        linarith
      have hq_cast : (q : ℝ) = (k : ℝ) ^ 2 := by push_cast [q]; rfl
      have hqt : ((q * (t - 1) : ℕ) : ℝ) = (k : ℝ) ^ 2 * ((t - 1 : ℕ) : ℝ) := by
        push_cast [q]; rfl
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [hqt]
      nlinarith
    calc (N.choose s : ℝ) * (((R(t, l + 1) - 1 : ℕ) : ℝ) / (N : ℝ)) ^ q / (N : ℝ)
        ≤ ((2 * (l : ℝ)) ^ (t - 1)) ^ q / (N : ℝ) ^ (q + 1 - s) := hsimp
      _ ≤ (((2 : ℝ) ^ (t - 1)) ^ q * (l : ℝ) ^ (((q * (t - 1) : ℕ) : ℝ))) /
            ((1 / 8 : ℝ) ^ (q + 1 - s) * (l : ℝ) ^ (((q + 1 - s : ℕ) : ℝ) * ((k : ℝ) / 2 - 1 / 8))) := by
          rw [← hnum, ← hden_eq]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = A2 * ((l : ℝ) ^ (((q * (t - 1) : ℕ) : ℝ)) /
            (l : ℝ) ^ (((q + 1 - s : ℕ) : ℝ) * ((k : ℝ) / 2 - 1 / 8))) := by
          unfold A2
          rw [one_div_pow, div_eq_mul_inv, mul_inv, one_div, inv_inv]
          ring
      _ = A2 * (l : ℝ) ^ ((((q * (t - 1) : ℕ) : ℝ)) -
            ((q + 1 - s : ℕ) : ℝ) * ((k : ℝ) / 2 - 1 / 8)) := by
          rw [← Real.rpow_sub hl_pos]
      _ ≤ A2 * (l : ℝ) ^ (-(3 / 8 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hl_ge1 hexp_le) (by unfold A2; positivity)
  -- Combine `hT1` and `hT2`, take `q`-th root
  have hcomb_q : (((R(k, l + 1) - R(k, l) - 1 : ℕ) : ℝ) / (N : ℝ)) ^ q ≤
      (A1 + A2) * (l : ℝ) ^ (-(3 / 8 : ℝ)) := by
    linarith
  have hroot : ((R(k, l + 1) - R(k, l) - 1 : ℕ) : ℝ) / (N : ℝ) ≤
      C₀ * (l : ℝ) ^ (-(1 / 4 : ℝ) / (k : ℝ) ^ 2) := by
    have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    have h1 := Real.rpow_le_rpow (by positivity) hcomb_q (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hq_rpos.ne', Real.rpow_one,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hl_pos.le] at h1
    have hexp : -(3 / 8 : ℝ) * (1 / (q : ℝ)) ≤ -(1 / 4 : ℝ) / (k : ℝ) ^ 2 := by
      have hq_eq : (q : ℝ) = (k : ℝ) ^ 2 := by push_cast [q]; rfl
      rw [hq_eq]
      have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      rw [mul_one_div, div_le_div_iff_of_pos_right hk2]
      norm_num
    have h2 : (l : ℝ) ^ (-(3 / 8 : ℝ) * (1 / (q : ℝ))) ≤ (l : ℝ) ^ (-(1 / 4 : ℝ) / (k : ℝ) ^ 2) :=
      Real.rpow_le_rpow_of_exponent_le hl_ge1 hexp
    have hC₀_nn : (0 : ℝ) ≤ C₀ := by unfold C₀; positivity
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC₀_nn)
  -- Convert `((R(k, l+1) - R(k, l) - 1) / N) ≤ δ` into `R(k, l+1) ≤ (1 + C * l^(-1/(4k^2))) * R(k, l)`
  set δ : ℝ := (l : ℝ) ^ (-(1 / 4 : ℝ) / (k : ℝ) ^ 2)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hl_pos _
  have hR_diff : (R(k, l + 1) : ℝ) - (R(k, l) : ℝ) - 1 ≤ C₀ * δ * (R(k, l + 1) : ℝ) := by
    by_cases hle : R(k, l + 1) ≤ R(k, l) + 1
    · have : (R(k, l + 1) : ℝ) ≤ (R(k, l) : ℝ) + 1 := by exact_mod_cast hle
      have : (0 : ℝ) ≤ C₀ * δ * (R(k, l + 1) : ℝ) := by
        have : (0 : ℝ) ≤ C₀ := by unfold C₀; positivity
        positivity
      linarith
    · have hcast : ((R(k, l + 1) - R(k, l) - 1 : ℕ) : ℝ) = (R(k, l + 1) : ℝ) - (R(k, l) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      have hmul := (div_le_iff₀ hN_rpos).mp hroot
      rw [hcast] at hmul
      have hN_le : (N : ℝ) ≤ (R(k, l + 1) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      have hCδ_nn : (0 : ℝ) ≤ C₀ * δ := by unfold C₀; positivity
      nlinarith
  -- From `(1 - C₀ * δ) * R(k, l+1) ≤ R(k, l) + 1` and `C₀ * δ ≤ 1/2`, deduce `R(k, l+1) ≤ 2 * R(k, l) + 2`
  have hR1_le2 : (R(k, l + 1) : ℝ) ≤ 2 * (R(k, l) : ℝ) + 2 := by
    have hmul : C₀ * δ * (R(k, l + 1) : ℝ) ≤ (1 / 2 : ℝ) * (R(k, l + 1) : ℝ) :=
      mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _)
    linarith
  -- Also `1 ≤ 4 * δ * R(k, l)`
  have hinvR : (1 : ℝ) ≤ 4 * δ * (R(k, l) : ℝ) := by
    have hexp_le : (1 / 4 : ℝ) / (k : ℝ) ^ 2 ≤ (k : ℝ) / 2 - 1 / 8 := by
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk2 : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have h1 : (1 / 4 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have hprod : (1 : ℝ) ≤ δ * (l : ℝ) ^ ((k : ℝ) / 2 - 1 / 8) := by
      change (1 : ℝ) ≤ (l : ℝ) ^ (-(1 / 4 : ℝ) / (k : ℝ) ^ 2) * (l : ℝ) ^ ((k : ℝ) / 2 - 1 / 8)
      rw [← Real.rpow_add hl_pos]
      refine Real.one_le_rpow hl_ge1 ?_
      rw [neg_div]
      linarith
    have h4 : (4 : ℝ) * δ * ((1 / 4 : ℝ) * (l : ℝ) ^ ((k : ℝ) / 2 - 1 / 8)) ≤
        4 * δ * (R(k, l) : ℝ) :=
      mul_le_mul_of_nonneg_left hlb (by linarith)
    linarith
  -- Final assembly: `R(k, l+1) ≤ R(k, l) + 1 + C₀ * δ * (2 * R(k, l) + 2)`
  have hC₀_nn : (0 : ℝ) ≤ C₀ := by unfold C₀; positivity
  have hCδ_nn : (0 : ℝ) ≤ C₀ * δ := mul_nonneg hC₀_nn hδ_pos.le
  have hstep1 : C₀ * δ * (R(k, l + 1) : ℝ) ≤ C₀ * δ * (2 * (R(k, l) : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left hR1_le2 hCδ_nn
  have hstep2 : (1 : ℝ) + 2 * (C₀ * δ) ≤ (4 + 2 * C₀) * δ * (R(k, l) : ℝ) := by
    have h2C : 2 * (C₀ * δ) ≤ 2 * C₀ * δ * (R(k, l) : ℝ) := by
      have hR_ge1 : (1 : ℝ) ≤ (R(k, l) : ℝ) := by linarith
      have := mul_le_mul_of_nonneg_left hR_ge1 (by linarith : (0 : ℝ) ≤ 2 * (C₀ * δ))
      linarith
    linarith
  linarith

end Erdos1014
