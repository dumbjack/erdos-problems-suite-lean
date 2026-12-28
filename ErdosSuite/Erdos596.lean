module

public import Mathlib

/-!
# Erdős Problem #596 (`K4_K3_finite_ramsey`): Folkman–Nešetřil–Rödl Theorem

We prove `Erdos596.erdos_596.variants.K4_K3_finite_ramsey`: for every `n ≥ 1`, there exists
a `K₄`-free graph `H` such that every `n`-edge-colouring of `H` contains a monochromatic
triangle `K₃`.

The proof implements the Nešetřil–Rödl partite construction (1975):
1. Multicolor Ramsey theorem for triangles `K₃` on complete graphs `K_M`.
2. Partite Ramsey step using the Hales–Jewett theorem (`Combinatorics.Line.exists_mono_in_high_dimension`)
   applied to the `ι`-fold categorical product of the bipartite subgraph between parts `a` and `b`,
   amalgamated over all combinatorial lines while preserving `K₄`-freeness.
3. Induction over all pairs `{a, b}` of parts in `Fin M`, starting from a disjoint union `P₀` of
   triangles across all triples `a < b < c` in `Fin M`.
-/

@[expose] public section

namespace SimpleGraph

/-- `IsEdgeColouring H c` asserts that `c : ι → SimpleGraph V` is a partition of the edges
of `H`: the colour classes cover `H` (`H = ⨆ i, c i`) and are pairwise disjoint. -/
def IsEdgeColouring {V ι : Type*} (H : SimpleGraph V) (c : ι → SimpleGraph V) : Prop :=
  H = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

/-- The **finite Ramsey property** for the pair $(G_1, G_2)$: for every $n \geq 1$, there
exists a $G_1$-free graph `H` on some vertex type in `Type` (universe 0) such that every
`n`-edge-colouring of `H` contains a monochromatic copy of $G_2$. -/
def HasFiniteRamseyProperty {U₁ U₂ : Type*}
    (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
  ∃ (V : Type) (H : SimpleGraph V),
    G₁.Free H ∧
    ∀ (c : Fin n → SimpleGraph V), H.IsEdgeColouring c →
      ∃ i, G₂ ⊑ c i

end SimpleGraph

open SimpleGraph

namespace Erdos596

section Proof

/-! ### Part 1: Basic `IsEdgeColouring` helpers -/

private lemma isEdgeColouring_adj_iff {V ι : Type*} {H : SimpleGraph V}
    {c : ι → SimpleGraph V} (hc : H.IsEdgeColouring c) {u v : V} :
    H.Adj u v ↔ ∃ i, (c i).Adj u v := by
  have h1 := hc.1
  rw [h1]
  simp [SimpleGraph.iSup_adj]

private lemma isEdgeColouring_pullback {V₀ V ι : Type*} {H₀ : SimpleGraph V₀} {H : SimpleGraph V}
    (φ : H₀ →g H) {c : ι → SimpleGraph V} (hc : H.IsEdgeColouring c) :
    H₀.IsEdgeColouring (fun i => H₀ ⊓ (c i).comap φ) := by
  refine ⟨?_, ?_⟩
  · ext u v
    simp only [SimpleGraph.iSup_adj, SimpleGraph.inf_adj, SimpleGraph.comap_adj]
    constructor
    · intro huv
      have hφ : H.Adj (φ u) (φ v) := φ.map_rel huv
      obtain ⟨i, hi⟩ := (isEdgeColouring_adj_iff hc).mp hφ
      exact ⟨i, huv, hi⟩
    · rintro ⟨_, huv, _⟩
      exact huv
  · intro i j hij
    rw [disjoint_iff]
    ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.comap_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨⟨_, hi⟩, ⟨_, hj⟩⟩
    have hbot : c i ⊓ c j = ⊥ := (hc.2 i j hij).eq_bot
    have hadj : (c i ⊓ c j).Adj (φ u) (φ v) := ⟨hi, hj⟩
    rw [hbot] at hadj
    exact hadj

/-! ### Part 2: Multicolor Ramsey theorem for triangles -/

private theorem multicolor_ramsey_triangle :
    ∀ n : ℕ, ∃ M : ℕ, 2 ≤ M ∧
      ∀ (col : Fin M → Fin M → Fin n),
        (∀ u v, col u v = col v u) →
        ∃ (k : Fin n) (a b c : Fin M),
          a < b ∧ b < c ∧ col a b = k ∧ col b c = k ∧ col a c = k
  | 0 => ⟨2, le_rfl, fun col _ => Fin.elim0 (col 0 1)⟩
  | n + 1 => by
    obtain ⟨M₀, hM₀_ge, hM₀⟩ := multicolor_ramsey_triangle n
    refine ⟨(n + 1) * M₀ + 2, by omega, fun col hsym => ?_⟩
    classical
    let v0 : Fin ((n + 1) * M₀ + 2) := ⟨0, by omega⟩
    let rest : Finset (Fin ((n + 1) * M₀ + 2)) := Finset.univ.erase v0
    have hrest_card : rest.card = (n + 1) * M₀ + 1 := by
      simp [rest]
    have hpig : (Finset.univ : Finset (Fin (n + 1))).card * M₀ < rest.card := by
      simp [hrest_card]
    obtain ⟨k, _, hk_card⟩ :=
      Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f := fun v => col v0 v)
        (fun _ _ => Finset.mem_univ _) hpig
    set S : Finset (Fin ((n + 1) * M₀ + 2)) := rest.filter (fun v => col v0 v = k)
    have hS_card : M₀ ≤ S.card := Nat.le_of_lt hk_card
    by_cases hmono : ∃ u ∈ S, ∃ v ∈ S, u < v ∧ col u v = k
    · obtain ⟨u, huS, v, hvS, huv, hcoluv⟩ := hmono
      have hu_ne : u ≠ v0 := (Finset.mem_erase.mp (Finset.mem_filter.mp huS).1).1
      have hv0u : v0 < u := lt_of_le_of_ne (Fin.zero_le u) hu_ne.symm
      exact ⟨k, v0, u, v, hv0u, huv, (Finset.mem_filter.mp huS).2, hcoluv,
        (Finset.mem_filter.mp hvS).2⟩
    · push Not at hmono
      let emb : Fin S.card ↪o Fin ((n + 1) * M₀ + 2) := S.orderEmbOfFin rfl
      let f : Fin M₀ → Fin ((n + 1) * M₀ + 2) :=
        fun i => emb ⟨i.1, lt_of_lt_of_le i.2 hS_card⟩
      have hf_mem : ∀ i : Fin M₀, f i ∈ S := fun i => S.orderEmbOfFin_mem rfl _
      have hf_strict : StrictMono f := by
        intro i j hij
        exact emb.strictMono (by exact hij)
      let dropK : ∀ c : Fin (n + 1), c ≠ k → Fin n := fun c hc =>
        if hlt : c.1 < k.1 then ⟨c.1, by omega⟩
        else ⟨c.1 - 1, by
          have : c.1 ≠ k.1 := fun h => hc (Fin.ext h)
          omega⟩
      have hdropK_inj : ∀ c₁ c₂ (h₁ : c₁ ≠ k) (h₂ : c₂ ≠ k),
          dropK c₁ h₁ = dropK c₂ h₂ → c₁ = c₂ := by
        intro c₁ c₂ h₁ h₂ heq
        simp only [dropK] at heq
        have hc₁ : c₁.1 ≠ k.1 := fun h => h₁ (Fin.ext h)
        have hc₂ : c₂.1 ≠ k.1 := fun h => h₂ (Fin.ext h)
        split_ifs at heq with hlt₁ hlt₂ hlt₂
        · exact Fin.ext (Fin.mk.inj heq)
        · have := Fin.mk.inj heq; omega
        · have := Fin.mk.inj heq; omega
        · have := Fin.mk.inj heq; exact Fin.ext (by omega)
      have hne_k : ∀ i j : Fin M₀, i ≠ j → col (f i) (f j) ≠ k := by
        intro i j hij
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hmono (f i) (hf_mem i) (f j) (hf_mem j) (hf_strict hlt)
        · rw [hsym]
          exact hmono (f j) (hf_mem j) (f i) (hf_mem i) (hf_strict hgt)
      by_cases hn0 : n = 0
      · subst hn0
        have h01 : (⟨0, by omega⟩ : Fin M₀) ≠ ⟨1, by omega⟩ := by simp
        exact (hne_k ⟨0, by omega⟩ ⟨1, by omega⟩ h01 (Fin.ext (by omega))).elim
      · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
        let col' : Fin M₀ → Fin M₀ → Fin n := fun i j =>
          if h : i = j then Classical.arbitrary (Fin n)
          else dropK (col (f i) (f j)) (hne_k i j h)
        have hsym' : ∀ i j, col' i j = col' j i := by
          intro i j
          simp only [col']
          by_cases h : i = j
          · subst h; simp
          · have h' : j ≠ i := Ne.symm h
            simp only [h, h', ↓reduceDIte, dropK, hsym (f i) (f j)]
        obtain ⟨k', a, b, c, hab, hbc, h1, h2, h3⟩ := hM₀ col' hsym'
        have hab_ne : a ≠ b := ne_of_lt hab
        have hbc_ne : b ≠ c := ne_of_lt hbc
        have hac_ne : a ≠ c := ne_of_lt (lt_trans hab hbc)
        have h1' : dropK (col (f a) (f b)) (hne_k a b hab_ne) = k' := by
          simpa [col', hab_ne] using h1
        have h2' : dropK (col (f b) (f c)) (hne_k b c hbc_ne) = k' := by
          simpa [col', hbc_ne] using h2
        have h3' : dropK (col (f a) (f c)) (hne_k a c hac_ne) = k' := by
          simpa [col', hac_ne] using h3
        have heq12 : col (f a) (f b) = col (f b) (f c) :=
          hdropK_inj _ _ (hne_k a b hab_ne) (hne_k b c hbc_ne) (h1'.trans h2'.symm)
        have heq13 : col (f a) (f b) = col (f a) (f c) :=
          hdropK_inj _ _ (hne_k a b hab_ne) (hne_k a c hac_ne) (h1'.trans h3'.symm)
        exact ⟨col (f a) (f b), f a, f b, f c, hf_strict hab, hf_strict hbc,
          rfl, heq12.symm, heq13.symm⟩

/-! ### Part 3: Partite graphs and the Partite Ramsey Step via Hales–Jewett -/

private structure PartiteGraph (M : ℕ) where
  V : Type
  hFin : Finite V
  G : SimpleGraph V
  part : V → Fin M
  partite : ∀ u v, G.Adj u v → part u ≠ part v
  k4_free : (completeGraph (Fin 4)).Free G

private lemma finite_combinatorics_line (α ι : Type) [Finite α] [Finite ι] :
    Finite (Combinatorics.Line α ι) := by
  refine Finite.of_injective (fun l : Combinatorics.Line α ι => l.idxFun) ?_
  intro l₁ l₂ h
  cases l₁
  cases l₂
  congr 1

/-- A single Nešetřil–Rödl partite amalgamation step for a pair of distinct parts `(a, b)`.
Given an `M`-partite `K₄`-free finite graph `P`, produces an `M`-partite `K₄`-free finite graph
`P'` such that for every `n`-edge-colouring `c` of `P'`, there is a part-preserving graph
homomorphism `φ : P.G →g P'.G` and a single colour `k : Fin n` such that all edges of `P`
between part `a` and part `b` receive colour `k` under `c` via `φ`. -/
private theorem partite_ramsey_step {M n : ℕ} (hn : 1 ≤ n) (P : PartiteGraph M)
    (a b : Fin M) (hab : a ≠ b) :
    ∃ (P' : PartiteGraph M),
      ∀ (c : Fin n → SimpleGraph P'.V), P'.G.IsEdgeColouring c →
        ∃ (φ : P.G →g P'.G),
          (∀ v, P'.part (φ v) = P.part v) ∧
          ∃ k : Fin n, ∀ u v : P.V, P.G.Adj u v →
            ((P.part u = a ∧ P.part v = b) ∨ (P.part u = b ∧ P.part v = a)) →
            (c k).Adj (φ u) (φ v) := by
  classical
  have : Finite P.V := P.hFin
  let U : Type := {v : P.V // P.part v = a}
  let W : Type := {v : P.V // P.part v = b}
  let Rest : Type := {v : P.V // P.part v ≠ a ∧ P.part v ≠ b}
  let EdgeAB : Type := {p : U × W // P.G.Adj p.1.1 p.2.1}
  by_cases hEmpty : IsEmpty EdgeAB
  · refine ⟨P, fun c _ => ⟨SimpleGraph.Hom.id, fun _ => rfl, ⟨0, by omega⟩, ?_⟩⟩
    intro u v huv hparts
    rcases hparts with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact (hEmpty.false ⟨(⟨u, hu⟩, ⟨v, hv⟩), huv⟩).elim
    · exact (hEmpty.false ⟨(⟨v, hv⟩, ⟨u, hu⟩), huv.symm⟩).elim
  · rw [not_isEmpty_iff] at hEmpty
    obtain ⟨ι, hFintypeι, hHJ⟩ :=
      Combinatorics.Line.exists_mono_in_high_dimension EdgeAB (Fin n)
    have : Fintype ι := hFintypeι
    have : Finite (Combinatorics.Line EdgeAB ι) := finite_combinatorics_line EdgeAB ι
    let X : Type := ι → U
    let Y : Type := ι → W
    let LType : Type := Combinatorics.Line EdgeAB ι
    let adjXY : X → Y → Prop := fun x y => ∀ i : ι, P.G.Adj (x i).1 (y i).1
    let fL : LType → U → X := fun L u i =>
      match L.idxFun i with
      | none => u
      | some e => e.1.1
    let gL : LType → W → Y := fun L w i =>
      match L.idxFun i with
      | none => w
      | some e => e.1.2
    have hfL_inj : ∀ L : LType, Function.Injective (fL L) := by
      intro L u₁ u₂ heq
      obtain ⟨i₀, hi₀⟩ := L.proper
      have := congrFun heq i₀
      simpa [fL, hi₀] using this
    have hgL_inj : ∀ L : LType, Function.Injective (gL L) := by
      intro L w₁ w₂ heq
      obtain ⟨i₀, hi₀⟩ := L.proper
      have := congrFun heq i₀
      simpa [gL, hi₀] using this
    have hadjXY_line : ∀ (L : LType) (u : U) (w : W),
        adjXY (fL L u) (gL L w) ↔ P.G.Adj u.1 w.1 := by
      intro L u w
      constructor
      · intro h
        obtain ⟨i₀, hi₀⟩ := L.proper
        simpa [fL, gL, hi₀] using h i₀
      · intro huv i
        cases hi : L.idxFun i with
        | none => simpa [fL, gL, hi] using huv
        | some e => simpa [fL, gL, hi] using e.2
    let V' : Type := X ⊕ (Y ⊕ (LType × Rest))
    let part' : V' → Fin M
      | Sum.inl _ => a
      | Sum.inr (Sum.inl _) => b
      | Sum.inr (Sum.inr (_, r)) => P.part r.1
    let adj' : V' → V' → Prop
      | Sum.inl x, Sum.inr (Sum.inl y) => adjXY x y
      | Sum.inr (Sum.inl y), Sum.inl x => adjXY x y
      | Sum.inl x, Sum.inr (Sum.inr (L, r)) => ∃ u : U, x = fL L u ∧ P.G.Adj u.1 r.1
      | Sum.inr (Sum.inr (L, r)), Sum.inl x => ∃ u : U, x = fL L u ∧ P.G.Adj u.1 r.1
      | Sum.inr (Sum.inl y), Sum.inr (Sum.inr (L, r)) => ∃ w : W, y = gL L w ∧ P.G.Adj w.1 r.1
      | Sum.inr (Sum.inr (L, r)), Sum.inr (Sum.inl y) => ∃ w : W, y = gL L w ∧ P.G.Adj w.1 r.1
      | Sum.inr (Sum.inr (L₁, r₁)), Sum.inr (Sum.inr (L₂, r₂)) => L₁ = L₂ ∧ P.G.Adj r₁.1 r₂.1
      | _, _ => False
    let G' : SimpleGraph V' :=
      { Adj := adj'
        symm := ⟨by
          rintro (x | y | ⟨L₁, r₁⟩) (x' | y' | ⟨L₂, r₂⟩) h <;> simp only [adj'] at h ⊢
          · exact h
          · exact h
          · exact h
          · exact h
          · exact h
          · exact h
          · exact ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨by
          rintro (x | y | ⟨L, r⟩) h <;> simp only [adj'] at h
          exact P.G.loopless.irrefl r.1 h.2⟩ }
    have hpartite' : ∀ u v : V', G'.Adj u v → part' u ≠ part' v := by
      rintro (x | y | ⟨L₁, r₁⟩) (x' | y' | ⟨L₂, r₂⟩) h <;> simp only [G', adj', part'] at h ⊢
      · exact hab
      · exact r₂.2.1.symm
      · exact hab.symm
      · exact r₂.2.2.symm
      · exact r₁.2.1
      · exact r₁.2.2
      · exact P.partite r₁.1 r₂.1 h.2
    let Φ : LType → P.V → V' := fun L v =>
      if ha : P.part v = a then Sum.inl (fL L ⟨v, ha⟩)
      else if hb : P.part v = b then Sum.inr (Sum.inl (gL L ⟨v, hb⟩))
      else Sum.inr (Sum.inr (L, ⟨v, ha, hb⟩))
    have hΦ_part : ∀ L v, part' (Φ L v) = P.part v := by
      intro L v
      simp only [Φ]
      split_ifs with ha hb
      · simp [part', ha]
      · simp [part', hb]
      · simp [part']
    have hΦ_adj : ∀ L u v, G'.Adj (Φ L u) (Φ L v) ↔ P.G.Adj u v := by
      intro L u v
      by_cases hua : P.part u = a
      · by_cases hva : P.part v = a
        · simp only [Φ, hua, hva, ↓reduceDIte, G', adj', false_iff]
          intro h
          exact P.partite u v h (hua.trans hva.symm)
        · by_cases hvb : P.part v = b
          · simp only [Φ, hua, hvb, hab.symm, ↓reduceDIte, G', adj']
            exact hadjXY_line L ⟨u, hua⟩ ⟨v, hvb⟩
          · simp only [Φ, hua, hva, hvb, ↓reduceDIte, G', adj']
            constructor
            · rintro ⟨u', hu', huv'⟩
              have : u' = ⟨u, hua⟩ := hfL_inj L hu'.symm
              simpa [this] using huv'
            · intro huv
              exact ⟨⟨u, hua⟩, rfl, huv⟩
      · by_cases hub : P.part u = b
        · by_cases hva : P.part v = a
          · simp only [Φ, hub, hva, hab.symm, ↓reduceDIte, G', adj']
            rw [hadjXY_line L ⟨v, hva⟩ ⟨u, hub⟩, P.G.adj_comm]
          · by_cases hvb : P.part v = b
            · simp only [Φ, hub, hvb, hab.symm, ↓reduceDIte, G', adj', false_iff]
              intro h
              exact P.partite u v h (hub.trans hvb.symm)
            · simp only [Φ, hub, hva, hvb, hab.symm, ↓reduceDIte, G', adj']
              constructor
              · rintro ⟨w', hw', hvw'⟩
                have : w' = ⟨u, hub⟩ := hgL_inj L hw'.symm
                simpa [this] using hvw'
              · intro huv
                exact ⟨⟨u, hub⟩, rfl, huv⟩
        · by_cases hva : P.part v = a
          · simp only [Φ, hua, hub, hva, ↓reduceDIte, G', adj']
            constructor
            · rintro ⟨u', hu', hvu'⟩
              have : u' = ⟨v, hva⟩ := hfL_inj L hu'.symm
              exact (by simpa [this] using hvu' : P.G.Adj v u).symm
            · intro huv
              exact ⟨⟨v, hva⟩, rfl, huv.symm⟩
          · by_cases hvb : P.part v = b
            · simp only [Φ, hua, hub, hvb, hab.symm, ↓reduceDIte, G', adj']
              constructor
              · rintro ⟨w', hw', hvw'⟩
                have : w' = ⟨v, hvb⟩ := hgL_inj L hw'.symm
                exact (by simpa [this] using hvw' : P.G.Adj v u).symm
              · intro huv
                exact ⟨⟨v, hvb⟩, rfl, huv.symm⟩
            · simp [Φ, hua, hub, hva, hvb, G', adj']
    have hk4' : (completeGraph (Fin 4)).Free G' := by
      rintro ⟨q⟩
      have hexRest : ∃ i : Fin 4, ∃ L r, q i = Sum.inr (Sum.inr (L, r)) := by
        by_contra hall
        push Not at hall
        have hpart2 : ∀ i : Fin 4, part' (q i) = a ∨ part' (q i) = b := by
          intro i
          cases hqi : q i with
          | inl x => left; simp [part']
          | inr y =>
            cases y with
            | inl y => right; simp [part']
            | inr lr => exact (hall i lr.1 lr.2 hqi).elim
        rcases hpart2 0 with h0 | h0 <;> rcases hpart2 1 with h1 | h1 <;>
        rcases hpart2 2 with h2 | h2
        · exact hpartite' (q 0) (q 1) (q.toHom.map_rel (by decide : (0 : Fin 4) ≠ 1))
            (h0.trans h1.symm)
        · exact hpartite' (q 0) (q 1) (q.toHom.map_rel (by decide : (0 : Fin 4) ≠ 1))
            (h0.trans h1.symm)
        · exact hpartite' (q 0) (q 2) (q.toHom.map_rel (by decide : (0 : Fin 4) ≠ 2))
            (h0.trans h2.symm)
        · exact hpartite' (q 1) (q 2) (q.toHom.map_rel (by decide : (1 : Fin 4) ≠ 2))
            (h1.trans h2.symm)
        · exact hpartite' (q 1) (q 2) (q.toHom.map_rel (by decide : (1 : Fin 4) ≠ 2))
            (h1.trans h2.symm)
        · exact hpartite' (q 0) (q 2) (q.toHom.map_rel (by decide : (0 : Fin 4) ≠ 2))
            (h0.trans h2.symm)
        · exact hpartite' (q 0) (q 1) (q.toHom.map_rel (by decide : (0 : Fin 4) ≠ 1))
            (h0.trans h1.symm)
        · exact hpartite' (q 0) (q 1) (q.toHom.map_rel (by decide : (0 : Fin 4) ≠ 1))
            (h0.trans h1.symm)
      obtain ⟨i₀, L₀, r₀, hi₀⟩ := hexRest
      have hmem : ∀ j : Fin 4, ∃ v : P.V, q j = Φ L₀ v := by
        intro j
        by_cases hji : j = i₀
        · subst hji
          refine ⟨r₀.1, ?_⟩
          rw [hi₀]
          simp [Φ, r₀.2.1, r₀.2.2]
        · have hadj : G'.Adj (q j) (q i₀) := q.toHom.map_rel hji
          rw [hi₀] at hadj
          cases hqj : q j with
          | inl x =>
            rw [hqj] at hadj
            obtain ⟨u, rfl, _⟩ := hadj
            refine ⟨u.1, ?_⟩
            simp [Φ, u.2]
          | inr y =>
            cases y with
            | inl y =>
              rw [hqj] at hadj
              obtain ⟨w, rfl, _⟩ := hadj
              refine ⟨w.1, ?_⟩
              simp [Φ, w.2, hab.symm]
            | inr lr =>
              rw [hqj] at hadj
              obtain ⟨rfl, _⟩ := hadj
              refine ⟨lr.2.1, ?_⟩
              simp [Φ, lr.2.2.1, lr.2.2.2]
      choose pre hpre using hmem
      have hpre_adj : ∀ i j : Fin 4, i ≠ j → P.G.Adj (pre i) (pre j) := by
        intro i j hij
        have h1 : G'.Adj (q i) (q j) := q.toHom.map_rel hij
        rw [hpre i, hpre j] at h1
        exact (hΦ_adj L₀ (pre i) (pre j)).mp h1
      have hpre_inj : Function.Injective pre := by
        intro i j hij
        by_contra hne
        have := hpre_adj i j hne
        rw [hij] at this
        exact P.G.loopless.irrefl _ this
      exact P.k4_free ⟨⟨⟨pre, fun h => hpre_adj _ _ h⟩, hpre_inj⟩⟩
    let P' : PartiteGraph M :=
      { V := V'
        hFin := inferInstance
        G := G'
        part := part'
        partite := hpartite'
        k4_free := hk4' }
    refine ⟨P', fun c hc => ?_⟩
    let χ : (ι → EdgeAB) → Fin n := fun z =>
      let x : X := fun i => (z i).1.1
      let y : Y := fun i => (z i).1.2
      have hxy : G'.Adj (Sum.inl x) (Sum.inr (Sum.inl y)) := fun i => (z i).2
      Classical.choose ((isEdgeColouring_adj_iff hc).mp hxy)
    obtain ⟨L, k, hLk⟩ := hHJ χ
    let φ : P.G →g P'.G := ⟨Φ L, fun h => (hΦ_adj L _ _).mpr h⟩
    refine ⟨φ, hΦ_part L, k, ?_⟩
    intro u v huv hparts
    have hedge : ∀ e : EdgeAB,
        (c k).Adj (Sum.inl (fL L e.1.1)) (Sum.inr (Sum.inl (gL L e.1.2))) := by
      intro e
      let z : ι → EdgeAB := L e
      have hxz : (fun i => (z i).1.1) = fL L e.1.1 := by
        ext i; cases hi : L.idxFun i <;> simp [z, fL, hi, Combinatorics.Line.coe_apply]
      have hyz : (fun i => (z i).1.2) = gL L e.1.2 := by
        ext i; cases hi : L.idxFun i <;> simp [z, gL, hi, Combinatorics.Line.coe_apply]
      have hspec := Classical.choose_spec
        ((isEdgeColouring_adj_iff hc).mp (show G'.Adj (Sum.inl (fun i => (z i).1.1))
          (Sum.inr (Sum.inl (fun i => (z i).1.2))) from fun i => (z i).2))
      have hcol : χ z = k := hLk e
      dsimp only [χ] at hcol
      rw [hcol] at hspec
      simpa only [hxz, hyz] using hspec
    rcases hparts with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have h1 := hedge ⟨(⟨u, hu⟩, ⟨v, hv⟩), huv⟩
      simpa [φ, Φ, hu, hv, hab.symm] using h1
    · have h1 := hedge ⟨(⟨v, hv⟩, ⟨u, hu⟩), huv.symm⟩
      exact (by simpa [φ, Φ, hu, hv, hab.symm] using h1 : (c k).Adj (φ v) (φ u)).symm

/-! ### Part 4: Initial graph `P₀` and induction over all pairs of parts -/

private def P0 (M : ℕ) : PartiteGraph M where
  V := {t : Fin M × Fin M × Fin M // t.1 < t.2.1 ∧ t.2.1 < t.2.2} × Fin 3
  hFin := inferInstance
  G :=
    { Adj := fun p q => p.1 = q.1 ∧ p.2 ≠ q.2
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.2 rfl⟩ }
  part := fun p =>
    match p.2 with
    | ⟨0, _⟩ => p.1.1.1
    | ⟨1, _⟩ => p.1.1.2.1
    | ⟨2, _⟩ => p.1.1.2.2
  partite := by
    rintro ⟨⟨⟨a, b, c⟩, hab, hbc⟩, ⟨i, hi⟩⟩ ⟨⟨⟨a', b', c'⟩, _, _⟩, ⟨j, hj⟩⟩ ⟨ht, hij⟩
    have ht' : (a, b, c) = (a', b', c') := congrArg Subtype.val ht
    rcases Prod.mk.inj ht' with ⟨rfl, ht''⟩
    rcases Prod.mk.inj ht'' with ⟨rfl, rfl⟩
    have hne : i ≠ j := fun h => hij (Fin.ext h)
    have hac : a < c := lt_trans hab hbc
    interval_cases i <;> interval_cases j <;> simp_all [ne_of_lt, ne_of_gt]
  k4_free := by
    rintro ⟨q⟩
    have hinj : Function.Injective (fun i : Fin 4 => (q i).2) := by
      intro i j hij
      by_contra hne
      exact (q.toHom.map_rel hne).2 hij
    have := Fintype.card_le_of_injective _ hinj
    simp at this

private theorem partite_ramsey_pairs {M n : ℕ} (hn : 1 ≤ n) :
    ∀ (pairs : List (Fin M × Fin M)),
      (∀ p ∈ pairs, p.1 ≠ p.2) →
      ∃ (P : PartiteGraph M),
        ∀ (c : Fin n → SimpleGraph P.V), P.G.IsEdgeColouring c →
          ∃ (φ : (P0 M).G →g P.G),
            (∀ v, P.part (φ v) = (P0 M).part v) ∧
            ∀ p ∈ pairs, ∃ k : Fin n, ∀ u v : (P0 M).V, (P0 M).G.Adj u v →
              (((P0 M).part u = p.1 ∧ (P0 M).part v = p.2) ∨
               ((P0 M).part u = p.2 ∧ (P0 M).part v = p.1)) →
              (c k).Adj (φ u) (φ v)
  | [], _ =>
    ⟨P0 M, fun _ _ => ⟨SimpleGraph.Hom.id, fun _ => rfl, fun _ hp => by simp at hp⟩⟩
  | (a, b) :: rest, hne => by
    have hab : a ≠ b := hne (a, b) (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest, p.1 ≠ p.2 := fun p hp => hne p (List.mem_cons_of_mem _ hp)
    obtain ⟨P, hP⟩ := partite_ramsey_pairs hn rest hrest
    obtain ⟨P', hP'⟩ := partite_ramsey_step hn P a b hab
    refine ⟨P', fun c hc => ?_⟩
    obtain ⟨ψ, hψ_part, k_ab, hk_ab⟩ := hP' c hc
    let c_pull : Fin n → SimpleGraph P.V := fun i => P.G ⊓ (c i).comap ψ
    have hc_pull : P.G.IsEdgeColouring c_pull := isEdgeColouring_pullback ψ hc
    obtain ⟨φ₀, hφ₀_part, hφ₀_rest⟩ := hP c_pull hc_pull
    refine ⟨ψ.comp φ₀, fun v => by
      change P'.part (ψ (φ₀ v)) = (P0 M).part v
      rw [hψ_part, hφ₀_part], ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hprest
    · refine ⟨k_ab, fun u v huv hparts => ?_⟩
      have hφ_adj : P.G.Adj (φ₀ u) (φ₀ v) := φ₀.map_rel huv
      have hφ_parts : (P.part (φ₀ u) = a ∧ P.part (φ₀ v) = b) ∨
          (P.part (φ₀ u) = b ∧ P.part (φ₀ v) = a) := by
        simpa [hφ₀_part] using hparts
      exact hk_ab (φ₀ u) (φ₀ v) hφ_adj hφ_parts
    · obtain ⟨k_p, hk_p⟩ := hφ₀_rest p hprest
      refine ⟨k_p, fun u v huv hparts => ?_⟩
      exact (hk_p u v huv hparts).2

end Proof

/-- Folkman 1970 / Nešetřil–Rödl [NeRo75]: for every $n \geq 1$ there is a $K_4$-free
graph whose edges cannot be $n$-coloured without a monochromatic triangle. -/
theorem erdos_596.variants.K4_K3_finite_ramsey :
    HasFiniteRamseyProperty (completeGraph (Fin 4)) (completeGraph (Fin 3)) := by
  classical
  intro n hn
  obtain ⟨M, _, hM⟩ := multicolor_ramsey_triangle n
  let pairs : List (Fin M × Fin M) :=
    (Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2)).toList
  have hpairs_ne : ∀ p ∈ pairs, p.1 ≠ p.2 := by
    intro p hp
    have : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
    exact ne_of_lt this
  obtain ⟨P, hP⟩ := partite_ramsey_pairs hn pairs hpairs_ne
  refine ⟨P.V, P.G, P.k4_free, fun c hc => ?_⟩
  obtain ⟨φ, _, hcan⟩ := hP c hc
  have hcan_lt : ∀ a b : Fin M, a < b →
      ∃ k : Fin n, ∀ u v : (P0 M).V, (P0 M).G.Adj u v →
        (((P0 M).part u = a ∧ (P0 M).part v = b) ∨
         ((P0 M).part u = b ∧ (P0 M).part v = a)) →
        (c k).Adj (φ u) (φ v) := by
    intro a b hab
    apply hcan (a, b)
    rw [Finset.mem_toList, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hab⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let col : Fin M → Fin M → Fin n := fun a b =>
    if h : a < b then Classical.choose (hcan_lt a b h)
    else if h' : b < a then Classical.choose (hcan_lt b a h')
    else Classical.arbitrary (Fin n)
  have hsym : ∀ a b : Fin M, col a b = col b a := by
    intro a b
    simp only [col]
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hnot : ¬ b < a := not_lt.mpr (le_of_lt hab)
      simp [hab, hnot]
    · simp
    · have hnot : ¬ a < b := not_lt.mpr (le_of_lt hba)
      simp [hba, hnot]
  obtain ⟨k, a, b, d, hab, hbd, hcol_ab, hcol_bd, hcol_ad⟩ := hM col hsym
  have had : a < d := lt_trans hab hbd
  let t : {t : Fin M × Fin M × Fin M // t.1 < t.2.1 ∧ t.2.1 < t.2.2} := ⟨(a, b, d), hab, hbd⟩
  let f : Fin 3 → P.V := fun i => φ (t, i)
  have hf_adj : ∀ i j : Fin 3, i ≠ j → (c k).Adj (f i) (f j) := by
    intro i j hij
    have hp0_adj : (P0 M).G.Adj (t, i) (t, j) := ⟨rfl, hij⟩
    have hspec_ab := Classical.choose_spec (hcan_lt a b hab)
    have hspec_bd := Classical.choose_spec (hcan_lt b d hbd)
    have hspec_ad := Classical.choose_spec (hcan_lt a d had)
    have hk_ab : Classical.choose (hcan_lt a b hab) = k := by simpa [col, hab] using hcol_ab
    have hk_bd : Classical.choose (hcan_lt b d hbd) = k := by simpa [col, hbd] using hcol_bd
    have hk_ad : Classical.choose (hcan_lt a d had) = k := by simpa [col, had] using hcol_ad
    rw [hk_ab] at hspec_ab
    rw [hk_bd] at hspec_bd
    rw [hk_ad] at hspec_ad
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hspec_ab (t, 0) (t, 1) hp0_adj (Or.inl ⟨rfl, rfl⟩)
    · exact hspec_ad (t, 0) (t, 2) hp0_adj (Or.inl ⟨rfl, rfl⟩)
    · exact hspec_ab (t, 1) (t, 0) hp0_adj (Or.inr ⟨rfl, rfl⟩)
    · exact (hij rfl).elim
    · exact hspec_bd (t, 1) (t, 2) hp0_adj (Or.inl ⟨rfl, rfl⟩)
    · exact hspec_ad (t, 2) (t, 0) hp0_adj (Or.inr ⟨rfl, rfl⟩)
    · exact hspec_bd (t, 2) (t, 1) hp0_adj (Or.inr ⟨rfl, rfl⟩)
    · exact (hij rfl).elim
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have := hf_adj i j hne
    rw [hij] at this
    exact (c k).loopless.irrefl _ this
  exact ⟨k, ⟨⟨⟨f, fun h => hf_adj _ _ h⟩, hf_inj⟩⟩⟩

end Erdos596
