module

public import Mathlib
public import ErdosSuite.Common

/-!
# Formalization of Parsons' Theorem $R(C_4, S_{q^2+1}) = q^2 + q + 2$

Upstream target:
`Erdos552.erdos_552.variants.parsons_prime_power_sq_succ`
from `FormalConjectures/ErdosProblems/552.lean`.

Proof outline:
1. Lower bound ($R(C_4, S_{q^2+1}) \ge q^2 + q + 2$):
   - For $q = 1$, $K_3$ on $3$ vertices is $C_4$-free and its complement has no edges, hence no $K_{1,2}$.
   - For a prime power $q$, the Erdős–Rényi polarity graph on $\mathrm{PG}(2, q)$ (explicitly
     parametrized as $(F \times F) \oplus F \oplus \mathrm{Unit}$ of cardinality $q^2 + q + 1$)
     is $C_4$-free with minimum degree at least $q$, so its complement has maximum degree at most
     $q^2 < q^2 + 1$ and contains no $K_{1, q^2+1}$.
2. Upper bound ($R(C_4, S_{q^2+1}) \le q^2 + q + 2$):
   - Assume for contradiction a $C_4$-free graph $G$ on $N = q^2 + q + 2$ vertices has minimum
     degree $\ge q + 1$.
   - For $q = 1$, $N = 4$ and $\delta(G) \ge 2$ forces a $4$-cycle directly.
   - For $q \ge 2$, counting $2$-paths forces $G$ to be $(q+1)$-regular, with exact triangle-degree
     $q$ (even $q$) or $q + 1$ (odd $q$) at every vertex, and a unique fixed-point-free involution
     $\pi$ such that $A^2 = q I + J - P$ and $A P = P A$.
   - Using idempotent spectral projections $Q_\pm$ onto the $\pm\sqrt{q\pm 1}$ eigenspaces (avoiding
     diagonalization via $\operatorname{tr}(Q) = \operatorname{finrank}(\operatorname{range} Q) \in \mathbb{N}$),
     combining $\operatorname{tr}(A) = 0$ and $\operatorname{tr}(A^3)$ rules out all $q \ge 2$
     except $q = 5$.
   - For $q = 5$ ($N = 32$), the quotient $H = G / \pi$ is a $16$-vertex $6$-regular strongly
     regular graph $\mathrm{SRG}(16, 6, 2, 2)$ in which every vertex neighborhood is a $C_6$
     (ruled out $C_3 \sqcup C_3$ by the perfect matching induced by $N_G(v)$). Identifying $9$
     explicit vertices $\{X, u_0, u_2, u_3, u_5, y_2, y_5, z_0, z_2\}$ yields $9$ four-cycles in $H$
     whose $\mathbb{Z}/2\mathbb{Z}$ lift parities each equal $1$ (since $G$ is $C_4$-free), while
     every edge appears twice in the $9$ cycles, giving $0 = 1$ in $\mathbb{Z}/2\mathbb{Z}$.
-/

@[expose] public section

namespace SimpleGraph

end SimpleGraph

namespace Erdos552

section PrivateProof

open SimpleGraph

/-! ### Part 1: Characterizations of `C_4`-freeness and star containment -/

private lemma c4_free_of_commonNeighbors_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcn : ∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1) :
    ¬ (SimpleGraph.cycleGraph 4).IsContained G := by
  rintro ⟨f⟩
  have h02 : f.toHom 0 ≠ f.toHom 2 := fun h => by
    have := f.injective' h; omega
  have h13 : f.toHom 1 ≠ f.toHom 3 := fun h => by
    have := f.injective' h; omega
  have ha01 : G.Adj (f.toHom 0) (f.toHom 1) :=
    f.toHom.map_rel (by rw [SimpleGraph.cycleGraph_adj]; decide)
  have ha21 : G.Adj (f.toHom 2) (f.toHom 1) :=
    f.toHom.map_rel (by rw [SimpleGraph.cycleGraph_adj]; decide)
  have ha03 : G.Adj (f.toHom 0) (f.toHom 3) :=
    f.toHom.map_rel (by rw [SimpleGraph.cycleGraph_adj]; decide)
  have ha23 : G.Adj (f.toHom 2) (f.toHom 3) :=
    f.toHom.map_rel (by rw [SimpleGraph.cycleGraph_adj]; decide)
  have hsub : ({f.toHom 1, f.toHom 3} : Finset V) ⊆
      G.neighborFinset (f.toHom 0) ∩ G.neighborFinset (f.toHom 2) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [Finset.mem_inter, mem_neighborFinset]
    rcases hw with rfl | rfl
    · exact ⟨ha01, ha21⟩
    · exact ⟨ha03, ha23⟩
  have hcard : 2 ≤ (G.neighborFinset (f.toHom 0) ∩ G.neighborFinset (f.toHom 2)).card := by
    calc 2 = ({f.toHom 1, f.toHom 3} : Finset V).card := (Finset.card_pair h13).symm
      _ ≤ _ := Finset.card_le_card hsub
  have := hcn (f.toHom 0) (f.toHom 2) h02
  omega

private lemma commonNeighbors_le_one_of_c4_free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : ¬ (SimpleGraph.cycleGraph 4).IsContained G)
    {u v : V} (huv : u ≠ v) :
    (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
  simp only [Finset.mem_inter, mem_neighborFinset] at ha hb
  have hau : a ≠ u := (G.ne_of_adj ha.1).symm
  have hav : a ≠ v := (G.ne_of_adj ha.2).symm
  have hbu : b ≠ u := (G.ne_of_adj hb.1).symm
  have hbv : b ≠ v := (G.ne_of_adj hb.2).symm
  let g : Fin 4 → V := ![u, a, v, b]
  have hg_inj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
    all_goals first | exact absurd hij huv | exact absurd hij huv.symm
                    | exact absurd hij hau | exact absurd hij hau.symm
                    | exact absurd hij hav | exact absurd hij hav.symm
                    | exact absurd hij hbu | exact absurd hij hbu.symm
                    | exact absurd hij hbv | exact absurd hij hbv.symm
                    | exact absurd hij hab | exact absurd hij hab.symm
  have hg_rel : ∀ {i j : Fin 4}, (SimpleGraph.cycleGraph 4).Adj i j → G.Adj (g i) (g j) := by
    intro i j hij
    rw [SimpleGraph.cycleGraph_adj] at hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd hij (by decide)
      | (simp [g]; first | exact ha.1 | exact ha.1.symm | exact ha.2 | exact ha.2.symm
                         | exact hb.1 | exact hb.1.symm | exact hb.2 | exact hb.2.symm)
  exact hfree ⟨⟨⟨g, hg_rel⟩, hg_inj⟩⟩

private lemma star_contained_of_degree_le {n m : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) (hd : G.degree v + m + 1 ≤ n) :
    (completeBipartiteGraph (Fin 1) (Fin m)).IsContained Gᶜ := by
  classical
  have hcompl_deg : m ≤ Gᶜ.degree v := by
    have hsum : G.degree v + Gᶜ.degree v = n - 1 := by
      have h1 := G.degree_compl (v := v)
      rw [Fintype.card_fin] at h1
      have hle : G.degree v ≤ n - 1 := by
        have := G.degree_lt_card_verts v
        rw [Fintype.card_fin] at this
        omega
      omega
    omega
  rw [← card_neighborFinset_eq_degree] at hcompl_deg
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcompl_deg
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let g : Fin 1 ⊕ Fin m → Fin n := Sum.elim (fun _ => v) (fun i => (e i).1)
  have hg_inj : Function.Injective g := by
    intro x y hxy
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (Subsingleton.elim a b)
      | inr j =>
        simp only [g, Sum.elim_inl, Sum.elim_inr] at hxy
        have hmem : (e j).1 ∈ Gᶜ.neighborFinset v := hSsub (e j).2
        rw [mem_neighborFinset] at hmem
        exact absurd hxy (Gᶜ.ne_of_adj hmem)
    | inr i =>
      cases y with
      | inl b =>
        simp only [g, Sum.elim_inl, Sum.elim_inr] at hxy
        have hmem : (e i).1 ∈ Gᶜ.neighborFinset v := hSsub (e i).2
        rw [mem_neighborFinset] at hmem
        exact absurd hxy.symm (Gᶜ.ne_of_adj hmem)
      | inr j =>
        simp only [g, Sum.elim_inr] at hxy
        exact congrArg Sum.inr (e.injective (Subtype.ext hxy))
  have hg_rel : ∀ {x y : Fin 1 ⊕ Fin m},
      (completeBipartiteGraph (Fin 1) (Fin m)).Adj x y → Gᶜ.Adj (g x) (g y) := by
    intro x y hxy
    rw [completeBipartiteGraph_adj] at hxy
    cases x with
    | inl a =>
      cases y with
      | inl b => simp at hxy
      | inr j =>
        simp only [g, Sum.elim_inl, Sum.elim_inr]
        exact (mem_neighborFinset _ _ _).mp (hSsub (e j).2)
    | inr i =>
      cases y with
      | inl b =>
        simp only [g, Sum.elim_inl, Sum.elim_inr]
        exact ((mem_neighborFinset _ _ _).mp (hSsub (e i).2)).symm
      | inr j => simp at hxy
  exact ⟨⟨⟨g, hg_rel⟩, hg_inj⟩⟩

private lemma star_not_contained_of_degree_ge {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, Fintype.card V ≤ G.degree v + m) :
    ¬ (completeBipartiteGraph (Fin 1) (Fin m)).IsContained Gᶜ := by
  classical
  rintro ⟨f⟩
  let v := f.toHom (Sum.inl 0)
  have hsub : Finset.univ.image (fun i : Fin m => f.toHom (Sum.inr i)) ⊆ Gᶜ.neighborFinset v := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    rw [mem_neighborFinset]
    exact f.toHom.map_rel (by simp [completeBipartiteGraph_adj])
  have hinj : Set.InjOn (fun i : Fin m => f.toHom (Sum.inr i)) (Finset.univ : Finset (Fin m)) := by
    intro i _ j _ hij
    exact Sum.inr.inj (f.injective' hij)
  have hm : m ≤ Gᶜ.degree v := by
    rw [← card_neighborFinset_eq_degree]
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = (Finset.univ.image (fun i : Fin m => f.toHom (Sum.inr i))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Gᶜ.neighborFinset v).card := Finset.card_le_card hsub
  have h1 := G.degree_compl (v := v)
  have hlt := G.degree_lt_card_verts v
  have hd := hdeg v
  omega

private lemma graphRamsey_eq_of_bounds {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} {N : ℕ}
    (hUpper : ∀ (C : SimpleGraph (Fin N)), G.IsContained C ∨ H.IsContained Cᶜ)
    (hLower : ∃ (C₀ : SimpleGraph (Fin (N - 1))), ¬ G.IsContained C₀ ∧ ¬ H.IsContained C₀ᶜ) :
    SimpleGraph.graphRamsey G H = N := by
  apply le_antisymm
  · exact Nat.sInf_le hUpper
  · apply le_csInf ⟨N, hUpper⟩
    intro k hk
    by_contra hlt
    push Not at hlt
    obtain ⟨C₀, hC₀G, hC₀H⟩ := hLower
    have hkn : k ≤ N - 1 := by omega
    let emb : Fin k ↪ Fin (N - 1) := Fin.castLEEmb hkn
    let C : SimpleGraph (Fin k) := C₀.comap emb
    have hC := hk C
    rcases hC with hCG | hCH
    · rcases hCG with ⟨f⟩
      apply hC₀G
      refine ⟨⟨⟨emb ∘ f.toHom, ?_⟩, emb.injective.comp f.injective'⟩⟩
      intro u v huv
      exact f.toHom.map_rel huv
    · rcases hCH with ⟨f⟩
      apply hC₀H
      refine ⟨⟨⟨emb ∘ f.toHom, ?_⟩, emb.injective.comp f.injective'⟩⟩
      intro u v huv
      have h1 : Cᶜ.Adj (f.toHom u) (f.toHom v) := f.toHom.map_rel huv
      rw [SimpleGraph.compl_adj] at h1 ⊢
      exact ⟨fun h => h1.1 (emb.injective h), h1.2⟩

/-! ### Part 2: Lower bound via Erdős–Rényi polarity graph on PG(2, q) -/

private def pg2Vec {F : Type*} [Field F] : (F × F) ⊕ (F ⊕ Unit) → Fin 3 → F
  | Sum.inl (a, b) => ![1, a, b]
  | Sum.inr (Sum.inl c) => ![0, 1, c]
  | Sum.inr (Sum.inr ()) => ![0, 0, 1]

private def pg2Dot {F : Type*} [Field F] (u v : Fin 3 → F) : F :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

private lemma pg2Dot_comm {F : Type*} [Field F] (u v : Fin 3 → F) :
    pg2Dot u v = pg2Dot v u := by
  unfold pg2Dot; ring

private lemma pg2Vec_eq_of_smul {F : Type*} [Field F]
    {x y : (F × F) ⊕ (F ⊕ Unit)} {t : F} (ht : t ≠ 0)
    (h : ∀ i, pg2Vec x i = t * pg2Vec y i) : x = y := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  cases x with
  | inl ab =>
    rcases ab with ⟨a, b⟩
    cases y with
    | inl cd =>
      rcases cd with ⟨c, d⟩
      simp [pg2Vec] at h0 h1 h2
      have ht1 : t = 1 := by linear_combination -h0
      subst ht1; simp at h1 h2; simp [h1, h2]
    | inr y' =>
      cases y' with
      | inl c => simp [pg2Vec] at h0
      | inr u => cases u; simp [pg2Vec] at h0
  | inr x' =>
    cases x' with
    | inl a =>
      cases y with
      | inl cd =>
        rcases cd with ⟨c, d⟩
        simp [pg2Vec] at h0; exact absurd h0.symm ht
      | inr y' =>
        cases y' with
        | inl c =>
          simp [pg2Vec] at h1 h2
          have ht1 : t = 1 := by linear_combination -h1
          subst ht1; simp at h2; simp [h2]
        | inr u => cases u; simp [pg2Vec] at h1
    | inr u =>
      cases u
      cases y with
      | inl cd =>
        rcases cd with ⟨c, d⟩
        simp [pg2Vec] at h0; exact absurd h0.symm ht
      | inr y' =>
        cases y' with
        | inl c => simp [pg2Vec] at h1; exact absurd h1.symm ht
        | inr v => cases v; rfl

private lemma pg2_unique_orthogonal {F : Type*} [Field F]
    {x y z₁ z₂ : (F × F) ⊕ (F ⊕ Unit)} (hxy : x ≠ y)
    (hx1 : pg2Dot (pg2Vec x) (pg2Vec z₁) = 0)
    (hy1 : pg2Dot (pg2Vec y) (pg2Vec z₁) = 0)
    (hx2 : pg2Dot (pg2Vec x) (pg2Vec z₂) = 0)
    (hy2 : pg2Dot (pg2Vec y) (pg2Vec z₂) = 0) : z₁ = z₂ := by
  let u0 := pg2Vec x 0; let u1 := pg2Vec x 1; let u2 := pg2Vec x 2
  let v0 := pg2Vec y 0; let v1 := pg2Vec y 1; let v2 := pg2Vec y 2
  let w0 := u1 * v2 - u2 * v1
  let w1 := u2 * v0 - u0 * v2
  let w2 := u0 * v1 - u1 * v0
  have hw_ne : w0 ≠ 0 ∨ w1 ≠ 0 ∨ w2 ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨h0, h1, h2⟩
    have hu_ne : u0 ≠ 0 ∨ u1 ≠ 0 ∨ u2 ≠ 0 := by
      cases x with
      | inl ab => left; simp [u0, pg2Vec]
      | inr x' =>
        cases x' with
        | inl c => right; left; simp [u1, pg2Vec]
        | inr _ => right; right; simp [u2, pg2Vec]
    have hv_ne : v0 ≠ 0 ∨ v1 ≠ 0 ∨ v2 ≠ 0 := by
      cases y with
      | inl ab => left; simp [v0, pg2Vec]
      | inr y' =>
        cases y' with
        | inl c => right; left; simp [v1, pg2Vec]
        | inr _ => right; right; simp [v2, pg2Vec]
    have hprop_from : ∀ t : F, u0 = t * v0 → u1 = t * v1 → u2 = t * v2 → False := by
      intro t ht0 ht1 ht2
      have ht : t ≠ 0 := by
        intro htz; subst htz
        simp only [zero_mul] at ht0 ht1 ht2
        rcases hu_ne with h | h | h <;> contradiction
      exact hxy (pg2Vec_eq_of_smul ht fun i => by fin_cases i <;> assumption)
    rcases hv_ne with hv | hv | hv
    · exact hprop_from (u0 / v0) (by field_simp [hv])
        (by field_simp [hv]; linear_combination -h2)
        (by field_simp [hv]; linear_combination h1)
    · exact hprop_from (u1 / v1)
        (by field_simp [hv]; linear_combination h2)
        (by field_simp [hv])
        (by field_simp [hv]; linear_combination -h0)
    · exact hprop_from (u2 / v2)
        (by field_simp [hv]; linear_combination -h1)
        (by field_simp [hv]; linear_combination h0)
        (by field_simp [hv])
  have hcollinear : ∀ (z : (F × F) ⊕ (F ⊕ Unit)),
      pg2Dot (pg2Vec x) (pg2Vec z) = 0 → pg2Dot (pg2Vec y) (pg2Vec z) = 0 →
      ∃ t : F, t ≠ 0 ∧ pg2Vec z 0 = t * w0 ∧ pg2Vec z 1 = t * w1 ∧ pg2Vec z 2 = t * w2 := by
    intro z hzu hzv
    unfold pg2Dot at hzu hzv
    have hz_ne : pg2Vec z 0 ≠ 0 ∨ pg2Vec z 1 ≠ 0 ∨ pg2Vec z 2 ≠ 0 := by
      cases z with
      | inl ab => left; simp [pg2Vec]
      | inr z' =>
        cases z' with
        | inl c => right; left; simp [pg2Vec]
        | inr _ => right; right; simp [pg2Vec]
    have hcr01 : pg2Vec z 1 * w0 = pg2Vec z 0 * w1 := by
      dsimp only [w0, w1, u0, u1, u2, v0, v1, v2]; linear_combination v2 * hzu - u2 * hzv
    have hcr02 : pg2Vec z 2 * w0 = pg2Vec z 0 * w2 := by
      dsimp only [w0, w2, u0, u1, u2, v0, v1, v2]; linear_combination -v1 * hzu + u1 * hzv
    have hcr12 : pg2Vec z 2 * w1 = pg2Vec z 1 * w2 := by
      dsimp only [w1, w2, u0, u1, u2, v0, v1, v2]; linear_combination v0 * hzu - u0 * hzv
    have finish : ∀ t : F, pg2Vec z 0 = t * w0 → pg2Vec z 1 = t * w1 → pg2Vec z 2 = t * w2 →
        ∃ t : F, t ≠ 0 ∧ pg2Vec z 0 = t * w0 ∧ pg2Vec z 1 = t * w1 ∧ pg2Vec z 2 = t * w2 := by
      intro t h0 h1 h2
      refine ⟨t, ?_, h0, h1, h2⟩
      intro htz; subst htz; simp only [zero_mul] at h0 h1 h2
      rcases hz_ne with h | h | h <;> contradiction
    rcases hw_ne with hw | hw | hw
    · exact finish (pg2Vec z 0 / w0) (by field_simp [hw])
        (by field_simp [hw]; exact hcr01) (by field_simp [hw]; exact hcr02)
    · exact finish (pg2Vec z 1 / w1)
        (by field_simp [hw]; exact hcr01.symm) (by field_simp [hw])
        (by field_simp [hw]; exact hcr12)
    · exact finish (pg2Vec z 2 / w2)
        (by field_simp [hw]; exact hcr02.symm) (by field_simp [hw]; exact hcr12.symm)
        (by field_simp [hw])
  obtain ⟨t₁, ht₁, h10, h11, h12⟩ := hcollinear z₁ hx1 hy1
  obtain ⟨t₂, ht₂, h20, h21, h22⟩ := hcollinear z₂ hx2 hy2
  exact pg2Vec_eq_of_smul (div_ne_zero ht₁ ht₂) fun i => by
    fin_cases i
    · change pg2Vec z₁ 0 = (t₁ / t₂) * pg2Vec z₂ 0; rw [h10, h20]; field_simp [ht₂]
    · change pg2Vec z₁ 1 = (t₁ / t₂) * pg2Vec z₂ 1; rw [h11, h21]; field_simp [ht₂]
    · change pg2Vec z₁ 2 = (t₁ / t₂) * pg2Vec z₂ 2; rw [h12, h22]; field_simp [ht₂]

private def polarityGraph (F : Type*) [Field F] : SimpleGraph ((F × F) ⊕ (F ⊕ Unit)) where
  Adj x y := x ≠ y ∧ pg2Dot (pg2Vec x) (pg2Vec y) = 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [pg2Dot_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma polarityGraph_orth_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (x : (F × F) ⊕ (F ⊕ Unit)) :
    (Finset.univ.filter (fun y : (F × F) ⊕ (F ⊕ Unit) =>
      pg2Dot (pg2Vec x) (pg2Vec y) = 0)).card = Fintype.card F + 1 := by
  let S := Finset.univ.filter (fun y : (F × F) ⊕ (F ⊕ Unit) =>
    pg2Dot (pg2Vec x) (pg2Vec y) = 0)
  change S.card = Fintype.card F + 1
  cases x with
  | inr x' =>
    cases x' with
    | inr u =>
      cases u
      -- x = (0, 0, 1): orthogonal iff y_2 = 0, i.e., inl (a, 0) or inr (inl 0)
      let f : F ⊕ Unit → (F × F) ⊕ (F ⊕ Unit) :=
        Sum.elim (fun a => Sum.inl (a, 0)) (fun _ => Sum.inr (Sum.inl 0))
      have hS : S = Finset.univ.image f := by
        ext y
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        cases y with
        | inl ab =>
          rcases ab with ⟨a, b⟩
          simp only [pg2Dot, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            zero_mul, one_mul, zero_add]
          constructor
          · intro hb; subst hb; exact ⟨Sum.inl a, by simp [f]⟩
          · rintro ⟨w, hw⟩; cases w with
            | inl a' => simp [f] at hw; exact hw.2.symm
            | inr _ => simp [f] at hw
        | inr y' =>
          cases y' with
          | inl c =>
            simp only [pg2Dot, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              zero_mul, one_mul, zero_add]
            constructor
            · intro hc; subst hc; exact ⟨Sum.inr (), by simp [f]⟩
            · rintro ⟨w, hw⟩; cases w with
              | inl _ => simp [f] at hw
              | inr _ => simp [f] at hw; exact hw.symm
          | inr v =>
            cases v
            simp only [pg2Dot, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              zero_mul, one_mul, zero_add, one_ne_zero, false_iff]
            rintro ⟨w, hw⟩; cases w <;> simp [f] at hw
      rw [hS, Finset.card_image_of_injective]
      · simp
      · intro w₁ w₂ h
        cases w₁ <;> cases w₂ <;> simp [f] at h ⊢
        exact h
    | inl c =>
      -- x = (0, 1, c): orthogonal iff y_1 + c * y_2 = 0
      -- solutions: inl (-c * b, b) for b ∈ F, and inr (inr ()) if c = 0 else inr (inl (-c⁻¹))?
      -- Wait: for inr (inl d): 1 + c*d = 0; for inr (inr ()): c = 0.
      by_cases hc : c = 0
      · subst hc
        let f : F ⊕ Unit → (F × F) ⊕ (F ⊕ Unit) :=
          Sum.elim (fun b => Sum.inl (0, b)) (fun _ => Sum.inr (Sum.inr ()))
        have hS : S = Finset.univ.image f := by
          ext y
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          cases y with
          | inl ab =>
            rcases ab with ⟨a, b⟩
            simp only [pg2Dot, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              zero_mul, one_mul, zero_add, add_zero]
            constructor
            · intro ha; subst ha; exact ⟨Sum.inl b, by simp [f]⟩
            · rintro ⟨w, hw⟩; cases w with
              | inl b' => simp [f] at hw; exact hw.1.symm
              | inr _ => simp [f] at hw
          | inr y' =>
            cases y' with
            | inl d =>
              simp only [pg2Dot, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                zero_mul, one_mul, zero_add, add_zero, one_ne_zero, false_iff]
              rintro ⟨w, hw⟩; cases w <;> simp [f] at hw
            | inr v =>
              cases v
              simp only [pg2Dot, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                zero_mul, mul_zero, add_zero, true_iff]
              exact ⟨Sum.inr (), by simp [f]⟩
        rw [hS, Finset.card_image_of_injective]
        · simp
        · intro w₁ w₂ h; cases w₁ <;> cases w₂ <;> simp [f] at h ⊢; exact h
      · let f : F ⊕ Unit → (F × F) ⊕ (F ⊕ Unit) :=
          Sum.elim (fun b => Sum.inl (-c * b, b)) (fun _ => Sum.inr (Sum.inl (-c⁻¹)))
        have hS : S = Finset.univ.image f := by
          ext y
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          cases y with
          | inl ab =>
            rcases ab with ⟨a, b⟩
            simp only [pg2Dot, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              zero_mul, one_mul, zero_add]
            constructor
            · intro hab
              have ha : a = -c * b := by linear_combination hab
              subst ha; exact ⟨Sum.inl b, by simp [f]⟩
            · rintro ⟨w, hw⟩; cases w with
              | inl b' => simp [f] at hw; rw [← hw.1, ← hw.2]; ring
              | inr _ => simp [f] at hw
          | inr y' =>
            cases y' with
            | inl d =>
              simp only [pg2Dot, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                zero_mul, one_mul, zero_add]
              constructor
              · intro hd
                have hd' : d = -c⁻¹ := by
                  have h1 : c * d = -1 := by linear_combination hd
                  calc d = c⁻¹ * (c * d) := by field_simp [hc]
                    _ = c⁻¹ * (-1) := by rw [h1]
                    _ = -c⁻¹ := by ring
                subst hd'; exact ⟨Sum.inr (), by simp [f]⟩
              · rintro ⟨w, hw⟩; cases w with
                | inl _ => simp [f] at hw
                | inr _ => simp [f] at hw; rw [← hw]; field_simp [hc]; ring
            | inr v =>
              cases v
              simp only [pg2Dot, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                mul_zero, mul_one, zero_add]
              constructor
              · intro h; exact absurd h hc
              · rintro ⟨w, hw⟩; cases w <;> simp [f] at hw
        rw [hS, Finset.card_image_of_injective]
        · simp
        · intro w₁ w₂ h; cases w₁ <;> cases w₂ <;> simp [f] at h ⊢; exact h.2
  | inl ab =>
    rcases ab with ⟨a, b⟩
    -- x = (1, a, b): orthogonal iff y_0 + a*y_1 + b*y_2 = 0
    by_cases hb : b = 0
    · subst hb
      by_cases ha : a = 0
      · subst ha
        -- x = (1, 0, 0): orthogonal iff y_0 = 0
        let f : F ⊕ Unit → (F × F) ⊕ (F ⊕ Unit) := Sum.inr
        have hS : S = Finset.univ.image f := by
          ext y
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          cases y with
          | inl cd =>
            rcases cd with ⟨c, d⟩
            simp only [pg2Dot, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              one_mul, zero_mul, add_zero, one_ne_zero, false_iff]
            rintro ⟨w, hw⟩; simp [f] at hw
          | inr y' =>
            cases y' with
            | inl c =>
              simp only [pg2Dot, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                mul_zero, zero_mul, add_zero, true_iff]
              exact ⟨Sum.inl c, rfl⟩
            | inr v =>
              cases v
              simp only [pg2Dot, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                mul_zero, zero_mul, add_zero, true_iff]
              exact ⟨Sum.inr (), rfl⟩
        rw [hS, Finset.card_image_of_injective _ Sum.inr_injective]
        simp
      · -- x = (1, a, 0) with a ≠ 0: orthogonal iff y_0 + a*y_1 = 0
        -- solutions: inl (-a⁻¹, d) for d ∈ F, and inr (inr ())
        let f : F ⊕ Unit → (F × F) ⊕ (F ⊕ Unit) :=
          Sum.elim (fun d => Sum.inl (-a⁻¹, d)) (fun _ => Sum.inr (Sum.inr ()))
        have hS : S = Finset.univ.image f := by
          ext y
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          cases y with
          | inl cd =>
            rcases cd with ⟨c, d⟩
            simp only [pg2Dot, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              one_mul, zero_mul, add_zero]
            constructor
            · intro hcd
              have hc' : c = -a⁻¹ := by
                have h1 : a * c = -1 := by linear_combination hcd
                calc c = a⁻¹ * (a * c) := by field_simp [ha]
                  _ = a⁻¹ * (-1) := by rw [h1]
                  _ = -a⁻¹ := by ring
              subst hc'; exact ⟨Sum.inl d, by simp [f]⟩
            · rintro ⟨w, hw⟩; cases w with
              | inl d' => simp [f] at hw; rw [← hw.1]; field_simp [ha]; ring
              | inr _ => simp [f] at hw
          | inr y' =>
            cases y' with
            | inl c =>
              simp only [pg2Dot, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                mul_zero, mul_one, zero_mul, zero_add, add_zero]
              constructor
              · intro h; exact absurd h ha
              · rintro ⟨w, hw⟩; cases w <;> simp [f] at hw
            | inr v =>
              cases v
              simp only [pg2Dot, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                mul_zero, zero_mul, zero_add, true_iff]
              exact ⟨Sum.inr (), by simp [f]⟩
        rw [hS, Finset.card_image_of_injective]
        · simp
        · intro w₁ w₂ h; cases w₁ <;> cases w₂ <;> simp [f] at h ⊢; exact h
    · -- x = (1, a, b) with b ≠ 0: orthogonal iff y_0 + a*y_1 + b*y_2 = 0
      -- solutions: inl (c, -(1 + a*c)*b⁻¹) for c ∈ F, and inr (inl (-a*b⁻¹))
      let f : F ⊕ Unit → (F × F) ⊕ (F ⊕ Unit) :=
        Sum.elim (fun c => Sum.inl (c, -(1 + a * c) * b⁻¹))
                 (fun _ => Sum.inr (Sum.inl (-a * b⁻¹)))
      have hS : S = Finset.univ.image f := by
        ext y
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        cases y with
        | inl cd =>
          rcases cd with ⟨c, d⟩
          simp only [pg2Dot, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            one_mul]
          constructor
          · intro hcd
            have hd' : d = -(1 + a * c) * b⁻¹ := by
              have h1 : b * d = -(1 + a * c) := by linear_combination hcd
              calc d = (b * d) * b⁻¹ := by field_simp [hb]
                _ = -(1 + a * c) * b⁻¹ := by rw [h1]
            subst hd'; exact ⟨Sum.inl c, by simp [f]⟩
          · rintro ⟨w, hw⟩; cases w with
            | inl c' => simp [f] at hw; rw [← hw.1, ← hw.2]; field_simp [hb]; ring
            | inr _ => simp [f] at hw
        | inr y' =>
          cases y' with
          | inl c =>
            simp only [pg2Dot, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              mul_zero, mul_one, zero_add]
            constructor
            · intro hc
              have hc' : c = -a * b⁻¹ := by
                have h1 : b * c = -a := by linear_combination hc
                calc c = (b * c) * b⁻¹ := by field_simp [hb]
                  _ = -a * b⁻¹ := by rw [h1]
              subst hc'; exact ⟨Sum.inr (), by simp [f]⟩
            · rintro ⟨w, hw⟩; cases w with
              | inl _ => simp [f] at hw
              | inr _ => simp [f] at hw; rw [← hw]; field_simp [hb]; ring
          | inr v =>
            cases v
            simp only [pg2Dot, pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              mul_zero, mul_one, zero_add]
            constructor
            · intro h; exact absurd h hb
            · rintro ⟨w, hw⟩; cases w <;> simp [f] at hw
      rw [hS, Finset.card_image_of_injective]
      · simp
      · intro w₁ w₂ h; cases w₁ <;> cases w₂ <;> simp [f] at h ⊢; exact h.1

private lemma lower_bound_witness (q : ℕ) (hq : q = 1 ∨ IsPrimePow q) :
    ∃ C₀ : SimpleGraph (Fin (q ^ 2 + q + 1)),
      ¬ (SimpleGraph.cycleGraph 4).IsContained C₀ ∧
      ¬ (completeBipartiteGraph (Fin 1) (Fin (q ^ 2 + 1))).IsContained C₀ᶜ := by
  classical
  rcases hq with rfl | hpp
  · -- q = 1: K_3 on Fin 3
    refine ⟨⊤, ?_, ?_⟩
    · rintro ⟨f⟩
      have hcard := Fintype.card_le_of_injective f.toHom f.injective'
      simp at hcard
    · rintro ⟨f⟩
      have hadj : (⊤ : SimpleGraph (Fin 3))ᶜ.Adj (f.toHom (Sum.inl 0)) (f.toHom (Sum.inr 0)) :=
        f.toHom.map_rel (by simp [completeBipartiteGraph_adj])
      simp at hadj
  · rw [isPrimePow_def] at hpp
    obtain ⟨p, k, hp, hk, hpk⟩ := hpp
    have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp
    have : Fact (Nat.Prime p) := ⟨hp_nat⟩
    let F := GaloisField p k
    let : Fintype F := Fintype.ofFinite F
    have hcardF : Fintype.card F = q := by
      have h1 := GaloisField.card p k (Nat.pos_iff_ne_zero.mp hk)
      rw [Nat.card_eq_fintype_card] at h1
      rw [h1, hpk]
    let V := (F × F) ⊕ (F ⊕ Unit)
    have hcardV : Fintype.card V = q ^ 2 + q + 1 := by
      simp [V, hcardF, sq]; ring
    let e : Fin (q ^ 2 + q + 1) ≃ V := (Fintype.equivFinOfCardEq hcardV).symm
    let G := polarityGraph F
    let C₀ : SimpleGraph (Fin (q ^ 2 + q + 1)) := G.comap e
    refine ⟨C₀, ?_, ?_⟩
    · apply c4_free_of_commonNeighbors_le_one
      intro u v huv
      by_contra hlt
      push Not at hlt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
      simp only [Finset.mem_inter, mem_neighborFinset, C₀, SimpleGraph.comap_adj] at ha hb
      have heq := pg2_unique_orthogonal (fun h => huv (e.injective h))
        ha.1.2 ha.2.2 hb.1.2 hb.2.2
      exact hab (e.injective heq)
    · apply star_not_contained_of_degree_ge
      intro v
      rw [Fintype.card_fin]
      -- degree of v in C₀ equals degree of (e v) in G, which is ≥ q
      have hdeg_eq : C₀.degree v = G.degree (e v) := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        have himg : (C₀.neighborFinset v).image e = G.neighborFinset (e v) := by
          ext w
          simp only [Finset.mem_image, mem_neighborFinset, C₀, SimpleGraph.comap_adj]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact hu
          · intro hw; exact ⟨e.symm w, by simpa using hw, e.apply_symm_apply w⟩
        rw [← himg, Finset.card_image_of_injective _ e.injective]
      rw [hdeg_eq]
      have hGdeg : q ≤ G.degree (e v) := by
        rw [← card_neighborFinset_eq_degree]
        let S := Finset.univ.filter (fun y : V => pg2Dot (pg2Vec (e v)) (pg2Vec y) = 0)
        have hScard : S.card = q + 1 := by
          rw [← hcardF]; exact polarityGraph_orth_card (e v)
        have hsub : S.erase (e v) ⊆ G.neighborFinset (e v) := by
          intro y hy
          simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          rw [mem_neighborFinset]
          exact ⟨hy.1.symm, hy.2⟩
        have h1 : S.card - 1 ≤ (S.erase (e v)).card := Finset.pred_card_le_card_erase
        have h2 := Finset.card_le_card hsub
        omega
      omega

/-! ### Part 3: Upper bound for `q = 1` -/

private lemma upper_bound_q1 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (hfree : ¬ (SimpleGraph.cycleGraph 4).IsContained G)
    (hdeg : ∀ v : Fin 4, 2 ≤ G.degree v) : False := by
  have hcn := fun {u v} huv => commonNeighbors_le_one_of_c4_free G hfree (u := u) (v := v) huv
  -- Take vertex 0; it has at least 2 neighbors a ≠ b
  have h0 : 1 < (G.neighborFinset 0).card := by
    rw [card_neighborFinset_eq_degree]; have := hdeg 0; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h0
  rw [mem_neighborFinset] at ha hb
  have ha0 : a ≠ 0 := (G.ne_of_adj ha).symm
  have hb0 : b ≠ 0 := (G.ne_of_adj hb).symm
  -- Find the 4th vertex w ∉ {0, a, b}
  have hcard_sub : ({0, a, b} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
    have h1 : ({0, a, b} : Finset (Fin 4)).card ≤ 3 := by
      calc ({0, a, b} : Finset (Fin 4)).card ≤ ({a, b} : Finset (Fin 4)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ 2 + 1 := by grw [Finset.card_pair hab]
    simp; omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_sub
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  rcases hw with ⟨hw0, hwa, hwb⟩
  -- Since {0, a, b, w} has 4 distinct elements in Fin 4, it equals Finset.univ
  have huniv4 : ({0, a, b, w} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [ha0.symm, hb0.symm, Ne.symm hw0]),
        Finset.card_insert_of_notMem (by simp [hab, Ne.symm hwa]),
        Finset.card_pair (Ne.symm hwb), Fintype.card_fin]
  -- w has degree ≥ 2, so w is adjacent to at least 2 of {0, a, b}
  have hwall : G.neighborFinset w ⊆ {0, a, b} := by
    intro x hx
    rw [mem_neighborFinset] at hx
    have hxw : x ≠ w := (G.ne_of_adj hx).symm
    have hmem : x ∈ ({0, a, b, w} : Finset (Fin 4)) := by rw [huniv4]; exact Finset.mem_univ x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd rfl hxw
  have hwdeg : 2 ≤ (G.neighborFinset w).card := by
    rw [card_neighborFinset_eq_degree]; exact hdeg w
  -- Case split on whether w ~ a and w ~ b
  by_cases hwa_adj : G.Adj w a <;> by_cases hwb_adj : G.Adj w b
  · -- w ~ a and w ~ b: 0 and w share a, b
    have hsub : ({a, b} : Finset (Fin 4)) ⊆ G.neighborFinset 0 ∩ G.neighborFinset w := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_inter, mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact ⟨ha, hwa_adj⟩
      · exact ⟨hb, hwb_adj⟩
    have := hcn (Ne.symm hw0)
    have h2 : 2 ≤ (G.neighborFinset 0 ∩ G.neighborFinset w).card := by
      calc 2 = ({a, b} : Finset (Fin 4)).card := (Finset.card_pair hab).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega
  · -- ¬ G.Adj w b, so G.neighborFinset w ⊆ {0, a}, hence w ~ 0 and w ~ a
    have hsubw : G.neighborFinset w ⊆ {0, a} := by
      intro x hx
      have hx' := hwall hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
      rcases hx' with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd ((mem_neighborFinset _ _ _).mp hx) hwb_adj
    have hcard_eq : (G.neighborFinset w).card = ({0, a} : Finset (Fin 4)).card :=
      le_antisymm (Finset.card_le_card hsubw) (by rw [Finset.card_pair ha0.symm]; exact hwdeg)
    have hweq : G.neighborFinset w = {0, a} := Finset.eq_of_subset_of_card_le hsubw hcard_eq.ge
    have hw0_adj : G.Adj w 0 := (mem_neighborFinset _ _ _).mp (by rw [hweq]; simp)
    -- Now b has degree ≥ 2, and b ≁ w, so G.neighborFinset b ⊆ {0, a}, hence b ~ a
    have hbsub : G.neighborFinset b ⊆ {0, a} := by
      intro x hx
      rw [mem_neighborFinset] at hx
      have hxb : x ≠ b := (G.ne_of_adj hx).symm
      have hxw : x ≠ w := fun h => hwb_adj (h ▸ hx.symm)
      have hmem : x ∈ ({0, a, b, w} : Finset (Fin 4)) := by rw [huniv4]; exact Finset.mem_univ x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hxb
      · exact absurd rfl hxw
    have hba_adj : G.Adj b a := by
      have hbd : 2 ≤ (G.neighborFinset b).card := by
        rw [card_neighborFinset_eq_degree]; exact hdeg b
      have hbeq : G.neighborFinset b = {0, a} :=
        Finset.eq_of_subset_of_card_le hbsub (by rw [Finset.card_pair ha0.symm]; exact hbd)
      exact (mem_neighborFinset _ _ _).mp (by rw [hbeq]; simp)
    -- Now 0 and a share b and w? Wait: 0 ~ b, a ~ b, 0 ~ w, a ~ w!
    have hsub : ({b, w} : Finset (Fin 4)) ⊆ G.neighborFinset 0 ∩ G.neighborFinset a := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_inter, mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact ⟨hb, hba_adj.symm⟩
      · exact ⟨hw0_adj.symm, hwa_adj.symm⟩
    have := hcn ha0.symm
    have h2 : 2 ≤ (G.neighborFinset 0 ∩ G.neighborFinset a).card := by
      calc 2 = ({b, w} : Finset (Fin 4)).card := (Finset.card_pair (Ne.symm hwb)).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega
  · -- ¬ G.Adj w a, G.Adj w b: symmetric to above
    have hsubw : G.neighborFinset w ⊆ {0, b} := by
      intro x hx
      have hx' := hwall hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
      rcases hx' with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd ((mem_neighborFinset _ _ _).mp hx) hwa_adj
      · exact Or.inr rfl
    have hweq : G.neighborFinset w = {0, b} :=
      Finset.eq_of_subset_of_card_le hsubw (by rw [Finset.card_pair hb0.symm]; exact hwdeg)
    have hw0_adj : G.Adj w 0 := (mem_neighborFinset _ _ _).mp (by rw [hweq]; simp)
    have hasub : G.neighborFinset a ⊆ {0, b} := by
      intro x hx
      rw [mem_neighborFinset] at hx
      have hxa : x ≠ a := (G.ne_of_adj hx).symm
      have hxw : x ≠ w := fun h => hwa_adj (h ▸ hx.symm)
      have hmem : x ∈ ({0, a, b, w} : Finset (Fin 4)) := by rw [huniv4]; exact Finset.mem_univ x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl hxa
      · exact Or.inr rfl
      · exact absurd rfl hxw
    have hab_adj : G.Adj a b := by
      have had : 2 ≤ (G.neighborFinset a).card := by
        rw [card_neighborFinset_eq_degree]; exact hdeg a
      have haeq : G.neighborFinset a = {0, b} :=
        Finset.eq_of_subset_of_card_le hasub (by rw [Finset.card_pair hb0.symm]; exact had)
      exact (mem_neighborFinset _ _ _).mp (by rw [haeq]; simp)
    have hsub : ({a, w} : Finset (Fin 4)) ⊆ G.neighborFinset 0 ∩ G.neighborFinset b := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_inter, mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact ⟨ha, hab_adj.symm⟩
      · exact ⟨hw0_adj.symm, hwb_adj.symm⟩
    have := hcn hb0.symm
    have h2 : 2 ≤ (G.neighborFinset 0 ∩ G.neighborFinset b).card := by
      calc 2 = ({a, w} : Finset (Fin 4)).card := (Finset.card_pair (Ne.symm hwa)).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega
  · -- ¬ G.Adj w a ∧ ¬ G.Adj w b: G.neighborFinset w ⊆ {0}, card ≤ 1 < 2
    have hsubw : G.neighborFinset w ⊆ {0} := by
      intro x hx
      have hx' := hwall hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
      rcases hx' with rfl | rfl | rfl
      · rfl
      · exact absurd ((mem_neighborFinset _ _ _).mp hx) hwa_adj
      · exact absurd ((mem_neighborFinset _ _ _).mp hx) hwb_adj
    have := Finset.card_le_card hsubw
    rw [Finset.card_singleton] at this; omega

/-! ### Part 4: Structural properties of a `C_4`-free graph on `q^2 + q + 2` vertices with `δ ≥ q + 1` (`q ≥ 2`) -/

private lemma regular_and_triangles {q : ℕ} (hq : 2 ≤ q)
    (G : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel G.Adj]
    (hcn : ∀ u v : Fin (q ^ 2 + q + 2), u ≠ v →
      (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1)
    (hdeg : ∀ v : Fin (q ^ 2 + q + 2), q + 1 ≤ G.degree v) :
    (∀ v, G.degree v = q + 1) ∧
    (∀ v, (∑ u ∈ G.neighborFinset v, (G.neighborFinset v ∩ G.neighborFinset u).card) =
      if Even q then q else q + 1) := by
  let N := q ^ 2 + q + 2
  have hstep : ∀ v : Fin N,
      let S := G.neighborFinset v
      let R := Finset.univ \ insert v S
      (∑ u ∈ S, (G.degree u - 1 - (S ∩ G.neighborFinset u).card)) ≤ R.card := by
    intro v S R
    -- For each u ∈ S, its neighbors in R are pairwise disjoint across u ∈ S
    have hdisj : Set.PairwiseDisjoint (S : Set (Fin N)) (fun u => G.neighborFinset u ∩ R) := by
      intro u₁ hu₁ u₂ hu₂ hne
      change Disjoint (G.neighborFinset u₁ ∩ R) (G.neighborFinset u₂ ∩ R)
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_inter, mem_neighborFinset, R, Finset.mem_sdiff, Finset.mem_insert] at hw₁ hw₂
      have hwv : w ≠ v := fun h => hw₁.2.2 (Or.inl h)
      have hsub : ({u₁, u₂} : Finset (Fin N)) ⊆ G.neighborFinset v ∩ G.neighborFinset w := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_inter, mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact ⟨(mem_neighborFinset _ _ _).mp hu₁, hw₁.1.symm⟩
        · exact ⟨(mem_neighborFinset _ _ _).mp hu₂, hw₂.1.symm⟩
      have h2 : 2 ≤ (G.neighborFinset v ∩ G.neighborFinset w).card := by
        calc 2 = ({u₁, u₂} : Finset (Fin N)).card := (Finset.card_pair hne).symm
          _ ≤ _ := Finset.card_le_card hsub
      have := hcn v w hwv.symm
      omega
    have hbiUnion_sub : S.biUnion (fun u => G.neighborFinset u ∩ R) ⊆ R := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨u, _, hwu⟩
      exact (Finset.mem_inter.mp hwu).2
    have hcard_le : ∑ u ∈ S, (G.neighborFinset u ∩ R).card ≤ R.card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hbiUnion_sub
    refine le_trans ?_ hcard_le
    apply Finset.sum_le_sum
    intro u hu
    -- Neighbors of u partition into {v}, S ∩ N(u), and R ∩ N(u)
    have hsub : G.neighborFinset u ⊆ insert v ((S ∩ G.neighborFinset u) ∪ (G.neighborFinset u ∩ R)) := by
      intro w hw
      by_cases hwv : w = v
      · subst hwv; exact Finset.mem_insert_self w _
      · by_cases hwS : w ∈ S
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwS, hw⟩))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨hw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w,
              by simp [hwv, hwS]⟩⟩))
    have hc1 : (G.neighborFinset u).card ≤ 1 + (S ∩ G.neighborFinset u).card + (G.neighborFinset u ∩ R).card := by
      calc (G.neighborFinset u).card
          ≤ (insert v ((S ∩ G.neighborFinset u) ∪ (G.neighborFinset u ∩ R))).card :=
            Finset.card_le_card hsub
        _ ≤ ((S ∩ G.neighborFinset u) ∪ (G.neighborFinset u ∩ R)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (S ∩ G.neighborFinset u).card + (G.neighborFinset u ∩ R).card + 1 := by
            grw [Finset.card_union_le]
        _ = 1 + (S ∩ G.neighborFinset u).card + (G.neighborFinset u ∩ R).card := by omega
    rw [card_neighborFinset_eq_degree] at hc1
    omega
  -- First deduce regularity: G.degree v = q + 1 for all v
  have hreg : ∀ v : Fin N, G.degree v = q + 1 := by
    intro v
    let S := G.neighborFinset v
    let R := Finset.univ \ insert v S
    have hRcard : R.card = N - 1 - G.degree v := by
      have hvnot : v ∉ S := G.notMem_neighborFinset_self v
      have h1 : (insert v S).card = G.degree v + 1 := by
        rw [Finset.card_insert_of_notMem hvnot, card_neighborFinset_eq_degree]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, h1]
      omega
    have hsum_ge : G.degree v * (q - 1) ≤ ∑ u ∈ S, (G.degree u - 1 - (S ∩ G.neighborFinset u).card) := by
      calc G.degree v * (q - 1) = ∑ _u ∈ S, (q - 1) := by
            rw [Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
        _ ≤ ∑ u ∈ S, (G.degree u - 1 - (S ∩ G.neighborFinset u).card) := by
            apply Finset.sum_le_sum
            intro u hu
            have huv : v ≠ u := G.ne_of_adj ((mem_neighborFinset _ _ _).mp hu)
            have hle1 : (S ∩ G.neighborFinset u).card ≤ 1 := hcn v u huv
            have hdu := hdeg u
            omega
    have hbound := le_trans hsum_ge (hstep v)
    rw [hRcard] at hbound
    have hdv := hdeg v
    have hdv_lt := G.degree_lt_card_verts v
    rw [Fintype.card_fin] at hdv_lt
    -- d * (q - 1) ≤ (q^2 + q + 2) - 1 - d => d * q ≤ q^2 + q + 1
    have hmul : G.degree v * q ≤ q ^ 2 + q + 1 := by
      have hsub_eq : G.degree v * (q - 1) + G.degree v = G.degree v * q := by
        cases q with
        | zero => omega
        | succ q' => simp [Nat.mul_succ]
      omega
    have hle : G.degree v ≤ q + 1 := by
      by_contra hgt
      push Not at hgt
      have : (q + 2) * q ≤ G.degree v * q := Nat.mul_le_mul_right q hgt
      nlinarith
    omega
  refine ⟨hreg, ?_⟩
  -- Next deduce exact triangle-degree at every vertex v
  intro v
  let S := G.neighborFinset v
  let R := Finset.univ \ insert v S
  have hRcard : R.card = q ^ 2 := by
    have hvnot : v ∉ S := G.notMem_neighborFinset_self v
    have h1 : (insert v S).card = q + 2 := by
      rw [Finset.card_insert_of_notMem hvnot, card_neighborFinset_eq_degree, hreg v]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, h1]
    omega
  let T := ∑ u ∈ S, (S ∩ G.neighborFinset u).card
  have hT_le : T ≤ q + 1 := by
    calc T ≤ ∑ _u ∈ S, 1 := by
          apply Finset.sum_le_sum
          intro u hu
          exact hcn v u (G.ne_of_adj ((mem_neighborFinset _ _ _).mp hu))
      _ = q + 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, card_neighborFinset_eq_degree, hreg v]
  have hT_ge : q ≤ T := by
    have h1 := hstep v
    dsimp only at h1
    change (∑ u ∈ S, (G.degree u - 1 - (S ∩ G.neighborFinset u).card)) ≤ R.card at h1
    rw [hRcard] at h1
    have h2 : ∑ u ∈ S, (q - (S ∩ G.neighborFinset u).card) ≤ q ^ 2 := by
      refine le_trans ?_ h1
      apply Finset.sum_le_sum
      intro u _
      rw [hreg u]; omega
    have h3 : ∑ u ∈ S, ((q - (S ∩ G.neighborFinset u).card) + (S ∩ G.neighborFinset u).card) =
        ∑ _u ∈ S, q := by
      apply Finset.sum_congr rfl
      intro u hu
      have := hcn v u (G.ne_of_adj ((mem_neighborFinset _ _ _).mp hu))
      change (S ∩ G.neighborFinset u).card ≤ 1 at this
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree, hreg v] at h3
    change (∑ u ∈ S, (q - (S ∩ G.neighborFinset u).card)) + T = (q + 1) * q at h3
    nlinarith
  have hT_even : Even T := by
    -- T = ∑ u ∈ S, ∑ w ∈ S, if G.Adj u w then 1 else 0 is even by symmetry of G.Adj
    have hrewrite : T = ∑ u ∈ S, ∑ w ∈ S, if G.Adj u w then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      have : S ∩ G.neighborFinset u = S.filter (fun w => G.Adj u w) := by
        ext w; simp [mem_neighborFinset]
      rw [this, Finset.sum_filter]
    rw [hrewrite]
    -- Double counting on S × S with symmetry and looplessness
    let P := (S ×ˢ S).filter (fun p : Fin N × Fin N => G.Adj p.1 p.2)
    have hPcard : (∑ u ∈ S, ∑ w ∈ S, if G.Adj u w then 1 else 0) = P.card := by
      rw [Finset.card_filter, Finset.sum_product]
    rw [hPcard]
    let P₁ := P.filter (fun p => p.1 < p.2)
    let P₂ := P.filter (fun p => p.2 < p.1)
    have hdisj : Disjoint P₁ P₂ := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [P₁, P₂, Finset.mem_filter] at hp1 hp2
      exact lt_asymm hp1.2 hp2.2
    have hunion : P₁ ∪ P₂ = P := by
      ext p
      simp only [P₁, P₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hp
        have hne : p.1 ≠ p.2 := G.ne_of_adj (Finset.mem_filter.mp hp).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨hp, hgt⟩
    have hcard_eq : P₁.card = P₂.card := by
      apply Finset.card_bij (fun p _ => (p.2, p.1))
      · intro p hp
        simp only [P₁, P₂, P, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
      · intro p₁ _ p₂ _ h
        ext <;> simp_all
      · intro p hp
        refine ⟨(p.2, p.1), ?_, by simp⟩
        simp only [P₁, P₂, P, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
    exact ⟨P₂.card, rfl⟩
  change T = if Even q then q else q + 1
  split_ifs with hqeven
  · rcases hqeven with ⟨k, hk⟩
    rcases hT_even with ⟨m, hm⟩
    omega
  · have hqodd : Odd q := Nat.not_even_iff_odd.mp hqeven
    rcases hqodd with ⟨k, hk⟩
    rcases hT_even with ⟨m, hm⟩
    omega

private lemma exists_involution {q : ℕ} (hq : 2 ≤ q)
    (G : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel G.Adj]
    (hcn : ∀ u v : Fin (q ^ 2 + q + 2), u ≠ v →
      (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1)
    (hreg : ∀ v : Fin (q ^ 2 + q + 2), G.degree v = q + 1) :
    ∃ π : Fin (q ^ 2 + q + 2) → Fin (q ^ 2 + q + 2),
      (∀ v, π v ≠ v) ∧
      (∀ v, π (π v) = v) ∧
      (∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card =
        if v = π u then 0 else 1) := by
  let N := q ^ 2 + q + 2
  have huniq : ∀ u : Fin N, ∃! v : Fin N, v ≠ u ∧ (G.neighborFinset u ∩ G.neighborFinset v).card = 0 := by
    intro u
    -- Sum of commonNeighbors(u, v) over v ≠ u equals (q + 1) * q = N - 2
    have hsum : ∑ v ∈ Finset.univ.erase u, (G.neighborFinset u ∩ G.neighborFinset v).card = q ^ 2 + q := by
      calc ∑ v ∈ Finset.univ.erase u, (G.neighborFinset u ∩ G.neighborFinset v).card
          = ∑ v ∈ Finset.univ.erase u, ∑ w ∈ G.neighborFinset u, if G.Adj v w then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro v _
            rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
            have : G.neighborFinset u ∩ G.neighborFinset v =
                (G.neighborFinset u).filter (fun w => G.Adj v w) := by
              ext w; simp [mem_neighborFinset]
            rw [this, Finset.sum_filter]
        _ = ∑ w ∈ G.neighborFinset u, ∑ v ∈ Finset.univ.erase u, if G.Adj v w then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ w ∈ G.neighborFinset u, q := by
            apply Finset.sum_congr rfl
            intro w hw
            have hwu : u ∈ G.neighborFinset w :=
              (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hw).symm
            have hfilt : (Finset.univ.erase u).filter (fun v => G.Adj v w) =
                (G.neighborFinset w).erase u := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
                mem_neighborFinset]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
            rw [← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul, mul_one,
              Finset.card_erase_of_mem hwu, card_neighborFinset_eq_degree, hreg w]
            omega
        _ = (q + 1) * q := by
            rw [Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree, hreg u]
        _ = q ^ 2 + q := by ring
    let Z := (Finset.univ.erase u).filter (fun v => (G.neighborFinset u ∩ G.neighborFinset v).card = 0)
    let O := (Finset.univ.erase u).filter (fun v => (G.neighborFinset u ∩ G.neighborFinset v).card = 1)
    have hZO_disj : Disjoint Z O := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [Z, O, Finset.mem_filter] at hv1 hv2; omega
    have hZO_union : Z ∪ O = Finset.univ.erase u := by
      ext v
      simp only [Z, O, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hvu
        have hle := hcn u v hvu.symm
        omega
    have hOcard : O.card = q ^ 2 + q := by
      have hsum' : ∑ v ∈ Finset.univ.erase u, (G.neighborFinset u ∩ G.neighborFinset v).card = O.card := by
        rw [← hZO_union, Finset.sum_union hZO_disj]
        have hZ0 : ∑ v ∈ Z, (G.neighborFinset u ∩ G.neighborFinset v).card = 0 :=
          Finset.sum_eq_zero fun v hv => (Finset.mem_filter.mp hv).2
        have hO1 : ∑ v ∈ O, (G.neighborFinset u ∩ G.neighborFinset v).card = O.card := by
          calc ∑ v ∈ O, (G.neighborFinset u ∩ G.neighborFinset v).card
              = ∑ _v ∈ O, 1 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
            _ = O.card := by simp
        omega
      omega
    have hZcard : Z.card = 1 := by
      have htot : (Finset.univ.erase u).card = q ^ 2 + q + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
        simp only [N]; omega
      rw [← hZO_union, Finset.card_union_of_disjoint hZO_disj] at htot
      omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hZcard
    refine ⟨v, ?_, ?_⟩
    · have hmem : v ∈ Z := by rw [hv]; exact Finset.mem_singleton_self v
      simp only [Z, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hmem
      exact hmem
    · intro w hw
      have hmem : w ∈ Z := by
        simp only [Z, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact hw
      rw [hv, Finset.mem_singleton] at hmem
      exact hmem
  choose π hπ_prop hπ_uniq using huniq
  refine ⟨π, fun v => (hπ_prop v).1, ?_, ?_⟩
  · intro v
    symm
    apply hπ_uniq (π v) v
    refine ⟨(hπ_prop v).1.symm, ?_⟩
    rw [Finset.inter_comm]
    exact (hπ_prop v).2
  · intro u v huv
    split_ifs with h
    · subst h; exact (hπ_prop u).2
    · have hle := hcn u v huv
      have hne0 : (G.neighborFinset u ∩ G.neighborFinset v).card ≠ 0 := fun h0 =>
        h (hπ_uniq u v ⟨huv.symm, h0⟩)
      omega

/-! ### Part 5: Idempotent trace lemma and spectral elimination of all `q ≥ 2, q ≠ 5` -/

private lemma trace_idempotent_eq_finrank {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q * Q = Q) :
    Q.trace = (Module.finrank ℝ (LinearMap.range (Matrix.toLin' Q)) : ℝ) := by
  let f : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) := Matrix.toLin' Q
  have hf : f.comp f = f := by
    rw [← Matrix.toLin'_mul, hQ]
  have hcompl : IsCompl (LinearMap.range f) (LinearMap.ker f) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [Submodule.eq_bot_iff]
      intro x hx
      rcases hx with ⟨⟨y, rfl⟩, hfx⟩
      have h1 : f (f y) = f y := LinearMap.congr_fun hf y
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hfx
      rw [← h1, hfx]
    · rw [Submodule.eq_top_iff']
      intro x
      rw [Submodule.mem_sup]
      refine ⟨f x, LinearMap.mem_range_self f x, x - f x, ?_, by abel⟩
      have hfx : f (f x) = f x := LinearMap.congr_fun hf x
      rw [LinearMap.mem_ker, map_sub, hfx, sub_self]
  let bR := Module.Basis.ofVectorSpace ℝ (LinearMap.range f)
  let bK := Module.Basis.ofVectorSpace ℝ (LinearMap.ker f)
  let b : Module.Basis (Module.Basis.ofVectorSpaceIndex ℝ (LinearMap.range f) ⊕
      Module.Basis.ofVectorSpaceIndex ℝ (LinearMap.ker f)) ℝ (Fin N → ℝ) :=
    (bR.prod bK).map (Submodule.prodEquivOfIsCompl _ _ hcompl)
  have htr1 : Q.trace = LinearMap.trace ℝ (Fin N → ℝ) f := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin N)) f]
    simp [f]
  rw [htr1, LinearMap.trace_eq_matrix_trace ℝ b f]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]
  have hRsum : ∑ i, LinearMap.toMatrix b b f (Sum.inl i) (Sum.inl i) =
      (Fintype.card (Module.Basis.ofVectorSpaceIndex ℝ (LinearMap.range f)) : ℝ) := by
    have hdiag : ∀ i, LinearMap.toMatrix b b f (Sum.inl i) (Sum.inl i) = 1 := by
      intro i
      rw [LinearMap.toMatrix_apply]
      have hfb : f (b (Sum.inl i)) = b (Sum.inl i) := by
        have hmem : b (Sum.inl i) ∈ LinearMap.range f := by
          have hb_eq : b (Sum.inl i) = (bR i : Fin N → ℝ) := by
            simp [b, Module.Basis.map_apply, Module.Basis.prod_apply]
          rw [hb_eq]
          exact (bR i).2
        rcases hmem with ⟨y, hy⟩
        rw [← hy]
        exact LinearMap.congr_fun hf y
      rw [hfb, b.repr_self, Finsupp.single_eq_same]
    simp [hdiag]
  have hKsum : ∑ j, LinearMap.toMatrix b b f (Sum.inr j) (Sum.inr j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [LinearMap.toMatrix_apply]
    have hfb : f (b (Sum.inr j)) = 0 := by
      have hmem : b (Sum.inr j) ∈ LinearMap.ker f := by
        have hb_eq : b (Sum.inr j) = (bK j : Fin N → ℝ) := by
          simp [b, Module.Basis.map_apply, Module.Basis.prod_apply]
        rw [hb_eq]
        exact (bK j).2
      exact LinearMap.mem_ker.mp hmem
    rw [hfb, map_zero, Finsupp.zero_apply]
  rw [hRsum, hKsum, add_zero]
  rw [Module.finrank_eq_card_basis bR]

private lemma sq_eigen_trace {N : ℕ} (M E : Matrix (Fin N) (Fin N) ℝ) {c : ℝ} (hc : 0 < c)
    (hE : E * E = E) (hME : M * E = M) (hEM : E * M = M) (hM2 : M * M = c • E) :
    ∃ a : ℤ, M.trace = (a : ℝ) * Real.sqrt c := by
  let s := Real.sqrt c
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hc
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s * s = c := Real.mul_self_sqrt (le_of_lt hc)
  let Qp : Matrix (Fin N) (Fin N) ℝ := ((1 / 2 : ℝ) • E) + ((1 / (2 * s)) • M)
  let Qm : Matrix (Fin N) (Fin N) ℝ := ((1 / 2 : ℝ) • E) - ((1 / (2 * s)) • M)
  have hQp : Qp * Qp = Qp := by
    simp only [Qp, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, hE, hME, hEM, hM2, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have : (1 / (2 * s)) * ((1 / (2 * s)) * c) = 1 / 4 := by
      rw [← hs_sq]; field_simp [hs_ne]; ring
    linarith [congrArg (fun x => x * E i j) this]
  have hQm : Qm * Qm = Qm := by
    simp only [Qm, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, hE, hME, hEM, hM2, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have : (1 / (2 * s)) * ((1 / (2 * s)) * c) = 1 / 4 := by
      rw [← hs_sq]; field_simp [hs_ne]; ring
    linarith [congrArg (fun x => x * E i j) this]
  let np : ℕ := Module.finrank ℝ (LinearMap.range (Matrix.toLin' Qp))
  let nm : ℕ := Module.finrank ℝ (LinearMap.range (Matrix.toLin' Qm))
  have htrp : Qp.trace = (np : ℝ) := trace_idempotent_eq_finrank Qp hQp
  have htrm : Qm.trace = (nm : ℝ) := trace_idempotent_eq_finrank Qm hQm
  refine ⟨(np : ℤ) - (nm : ℤ), ?_⟩
  have hdiff : Qp - Qm = (1 / s) • M := by
    ext i j
    simp only [Qp, Qm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hs_ne]; ring
  have htr_diff : (Qp - Qm).trace = (np : ℝ) - (nm : ℝ) := by
    rw [Matrix.trace_sub, htrp, htrm]
  rw [hdiff, Matrix.trace_smul, smul_eq_mul] at htr_diff
  push_cast
  calc M.trace = ((1 / s) * M.trace) * s := by field_simp [hs_ne]
    _ = ((np : ℝ) - (nm : ℝ)) * s := by rw [htr_diff]

private lemma spectral_arithmetic_forces_q5 {q : ℕ} (hq : 2 ≤ q) (a b : ℤ)
    (htr1 : ((q : ℝ) + 1) + (a : ℝ) * Real.sqrt ((q : ℝ) - 1) +
      (b : ℝ) * Real.sqrt ((q : ℝ) + 1) = 0)
    (htr3 : ((q : ℝ) ^ 2 + (q : ℝ) + 2) * (if Even q then (q : ℝ) else (q : ℝ) + 1) =
      ((q : ℝ) + 1) ^ 3 + ((q : ℝ) - 1) * ((a : ℝ) * Real.sqrt ((q : ℝ) - 1)) +
      ((q : ℝ) + 1) * ((b : ℝ) * Real.sqrt ((q : ℝ) + 1))) :
    q = 5 := by
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hqp1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hkey : ((q : ℝ) ^ 2 + (q : ℝ) + 2) * (if Even q then (q : ℝ) else (q : ℝ) + 1) =
      (q : ℝ) * ((q : ℝ) + 1) ^ 2 - 2 * (a : ℝ) * Real.sqrt ((q : ℝ) - 1) := by
    linear_combination htr3 + ((q : ℝ) + 1) * htr1
  by_cases hqeven : Even q
  · simp only [hqeven, ↓reduceIte] at hkey
    have h1 : 2 * (a : ℝ) * Real.sqrt ((q : ℝ) - 1) = (q : ℝ) * ((q : ℝ) - 1) := by linarith
    have h2 : (b : ℝ) * Real.sqrt ((q : ℝ) + 1) = -(((q : ℝ) ^ 2 + (q : ℝ) + 2) / 2) := by linarith
    have hsq1 : (4 * a ^ 2 : ℝ) = (q : ℝ) ^ 2 * ((q : ℝ) - 1) := by
      have h1sq : (2 * (a : ℝ) * Real.sqrt ((q : ℝ) - 1)) ^ 2 = ((q : ℝ) * ((q : ℝ) - 1)) ^ 2 :=
        congrArg (· ^ 2) h1
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hqm1_pos)] at h1sq
      nlinarith
    have hsq2 : (4 * b ^ 2 : ℝ) * ((q : ℝ) + 1) = ((q : ℝ) ^ 2 + (q : ℝ) + 2) ^ 2 := by
      have h2sq : ((b : ℝ) * Real.sqrt ((q : ℝ) + 1)) ^ 2 = (-(((q : ℝ) ^ 2 + (q : ℝ) + 2) / 2)) ^ 2 :=
        congrArg (· ^ 2) h2
      rw [mul_pow, Real.sq_sqrt (le_of_lt hqp1_pos)] at h2sq
      linarith
    have hsq1_nat : (2 * a.natAbs) ^ 2 = q ^ 2 * (q - 1) := by
      have hz : (4 * a ^ 2 : ℤ) = (q : ℤ) ^ 2 * ((q : ℤ) - 1) := by exact_mod_cast hsq1
      have hq1 : (1 : ℕ) ≤ q := by omega
      zify [hq1]
      rw [mul_pow, sq_abs]
      linarith
    have hsq2_nat : (2 * b.natAbs) ^ 2 * (q + 1) = (q ^ 2 + q + 2) ^ 2 := by
      have hz : (4 * b ^ 2 : ℤ) * ((q : ℤ) + 1) = ((q : ℤ) ^ 2 + (q : ℤ) + 2) ^ 2 := by
        exact_mod_cast hsq2
      zify
      rw [mul_pow, sq_abs]
      linarith
    have hsq_of_mul : ∀ {m k n : ℕ}, 0 < m → m ^ 2 * k = n ^ 2 → ∃ r : ℕ, r ^ 2 = k := by
      intro m k n hm hmk
      have hdiv : m ∣ n := by
        have h1 : m ^ 2 ∣ n ^ 2 := ⟨k, hmk.symm⟩
        exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp h1
      rcases hdiv with ⟨r, rfl⟩
      refine ⟨r, ?_⟩
      have hm2 : 0 < m ^ 2 := by positivity
      have : m ^ 2 * k = m ^ 2 * r ^ 2 := by rw [hmk]; ring
      exact (Nat.eq_of_mul_eq_mul_left hm2 this).symm
    obtain ⟨r, hr⟩ := hsq_of_mul (by omega : 0 < q) hsq1_nat.symm
    have hb_pos : 0 < 2 * b.natAbs := by
      by_contra h0
      have h0' : 2 * b.natAbs = 0 := by omega
      rw [h0'] at hsq2_nat
      simp at hsq2_nat
      have : 0 < (q ^ 2 + q + 2) ^ 2 := by positivity
      omega
    obtain ⟨s, hs⟩ := hsq_of_mul hb_pos hsq2_nat
    have hdiff : s ^ 2 = r ^ 2 + 2 := by omega
    have hsr : r < s := by
      by_contra hle
      have h1 : s ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (not_lt.mp hle) 2
      omega
    have hge : (r + 1) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hsr 2
    rcases r with _ | r'
    · simp at hdiff
      have : s ≤ 1 ∨ 2 ≤ s := by omega
      rcases this with h | h
      · have : s ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left h 2; omega
      · have : 2 ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left h 2; omega
    · nlinarith
  · simp only [hqeven, ↓reduceIte] at hkey
    have h1 : (a : ℝ) * Real.sqrt ((q : ℝ) - 1) = -((q : ℝ) + 1) := by linarith
    have hsq1 : (a : ℝ) ^ 2 * ((q : ℝ) - 1) = ((q : ℝ) + 1) ^ 2 := by
      have h1sq := congrArg (· ^ 2) h1
      rw [mul_pow, Real.sq_sqrt (le_of_lt hqm1_pos)] at h1sq
      linarith
    have hsq1_nat : a.natAbs ^ 2 * (q - 1) = (q + 1) ^ 2 := by
      have hz : (a ^ 2 : ℤ) * ((q : ℤ) - 1) = ((q : ℤ) + 1) ^ 2 := by exact_mod_cast hsq1
      have hq1 : (1 : ℕ) ≤ q := by omega
      zify [hq1]
      rw [sq_abs]
      exact hz
    have hdvd : (q - 1) ∣ 4 := by
      have h1 : (q - 1) ∣ (q + 1) ^ 2 := ⟨a.natAbs ^ 2, by rw [mul_comm]; exact hsq1_nat.symm⟩
      have h2 : (q + 1) ^ 2 = (q - 1) * (q - 1 + 4) + 4 := by
        cases q with
        | zero => omega
        | succ q' => simp; ring
      rw [h2] at h1
      exact (Nat.dvd_add_right ⟨q - 1 + 4, rfl⟩).mp h1
    have hle4 : q - 1 ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    have hqodd : Odd q := Nat.not_even_iff_odd.mp hqeven
    rcases hqodd with ⟨k, hk⟩
    have hq_cases : q = 3 ∨ q = 5 := by omega
    rcases hq_cases with rfl | rfl
    · norm_num at hsq1_nat
      have : a.natAbs ≤ 2 ∨ 3 ≤ a.natAbs := by omega
      rcases this with h | h
      · have : a.natAbs ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left h 2; omega
      · have : 3 ^ 2 ≤ a.natAbs ^ 2 := Nat.pow_le_pow_left h 2; omega
    · rfl

private lemma upper_bound_forces_q5 {q : ℕ} (hq : 2 ≤ q)
    (G : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel G.Adj]
    (_hcn : ∀ u v : Fin (q ^ 2 + q + 2), u ≠ v →
      (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1)
    (hreg : ∀ v : Fin (q ^ 2 + q + 2), G.degree v = q + 1)
    (htri : ∀ v, (∑ u ∈ G.neighborFinset v, (G.neighborFinset v ∩ G.neighborFinset u).card) =
      if Even q then q else q + 1)
    (π : Fin (q ^ 2 + q + 2) → Fin (q ^ 2 + q + 2))
    (hπ_ne : ∀ v, π v ≠ v)
    (hπ_inv : ∀ v, π (π v) = v)
    (hπ_cn : ∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card =
      if v = π u then 0 else 1) :
    q = 5 := by
  let N := q ^ 2 + q + 2
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  let A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun u v => if G.Adj u v then 1 else 0
  let P : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun u v => if v = π u then 1 else 0
  let J : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun _ _ => 1
  -- Key matrix identities
  have hAJ : A * J = ((q + 1 : ℕ) : ℝ) • J := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, A, J, Matrix.of_apply, mul_one]
    have hsum : (∑ w : Fin N, if G.Adj u w then (1 : ℝ) else 0) = (G.degree u : ℝ) := by
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum]
      rw [← Finset.sum_filter]
      have : Finset.univ.filter (fun w => G.Adj u w) = G.neighborFinset u := by
        ext w; simp [mem_neighborFinset]
      rw [this]; simp
    rw [hsum, hreg u]
  have hJA : J * A = ((q + 1 : ℕ) : ℝ) • J := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, A, J, Matrix.of_apply, one_mul]
    have hsum : (∑ w : Fin N, if G.Adj w v then (1 : ℝ) else 0) = (G.degree v : ℝ) := by
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum]
      rw [← Finset.sum_filter]
      have : Finset.univ.filter (fun w => G.Adj w v) = G.neighborFinset v := by
        ext w; simp [mem_neighborFinset, SimpleGraph.adj_comm]
      rw [this]; simp
    rw [hsum, hreg v, mul_one]
  have hJJ : J * J = (N : ℝ) • J := by
    ext u v
    simp [Matrix.mul_apply, J]
  have hPP : P * P = 1 := by
    ext u v
    simp only [Matrix.mul_apply, P, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (π u)]
    · simp only [↓reduceIte, one_mul, hπ_inv u]
      by_cases h : u = v <;> simp [h, eq_comm]
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPJ : P * J = J := by
    ext u v
    simp only [Matrix.mul_apply, P, J, Matrix.of_apply, mul_one]
    rw [Finset.sum_eq_single (π u)]
    · simp
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hJP : J * P = J := by
    ext u v
    simp only [Matrix.mul_apply, P, J, Matrix.of_apply, one_mul]
    rw [Finset.sum_eq_single (π v)]
    · simp [hπ_inv]
    · intro w _ hw
      have : v ≠ π w := fun h => hw (by rw [h, hπ_inv])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hA2 : A * A = (q : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) + J - P := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, A, J, P, Matrix.of_apply]
    have hcn_sum : (∑ w : Fin N, (if G.Adj u w then (1 : ℝ) else 0) * (if G.Adj w v then 1 else 0)) =
        ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) := by
      have hterm : ∀ w : Fin N,
          (if G.Adj u w then (1 : ℝ) else 0) * (if G.Adj w v then 1 else 0) =
          if w ∈ G.neighborFinset u ∩ G.neighborFinset v then 1 else 0 := by
        intro w
        simp only [Finset.mem_inter, mem_neighborFinset]
        by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v w
        · simp [h1, h2, h2.symm]
        · have : ¬ G.Adj w v := fun h => h2 h.symm
          simp [h1, h2, this]
        · simp [h1, h2]
        · simp [h1, h2]
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp
    rw [hcn_sum]
    by_cases huv : u = v
    · subst huv
      have hself : G.neighborFinset u ∩ G.neighborFinset u = G.neighborFinset u := Finset.inter_self _
      rw [hself, card_neighborFinset_eq_degree, hreg u]
      have hne : u ≠ π u := (hπ_ne u).symm
      simp [hne]
    · rw [hπ_cn u v huv]
      simp only [huv, ↓reduceIte, mul_zero, zero_add]
      by_cases h : v = π u <;> simp [h]
  have hAP : A * P = P * A := by
    have h1 : A * (A * A) = (A * A) * A := (Matrix.mul_assoc A A A).symm
    rw [hA2] at h1
    simp only [mul_sub, sub_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, hAJ, hJA] at h1
    -- q • A + (q+1) • J - A * P = q • A + (q+1) • J - P * A
    ext u v
    have h1uv := congrFun (congrFun h1 u) v
    simp only [Matrix.sub_apply, Matrix.add_apply] at h1uv
    linarith
  -- Define spectral projections E0, Ep, Em
  let E0 : Matrix (Fin N) (Fin N) ℝ := (1 / (N : ℝ)) • J
  let Ep : Matrix (Fin N) (Fin N) ℝ := (1 / 2 : ℝ) • ((1 : Matrix (Fin N) (Fin N) ℝ) + P) - E0
  let Em : Matrix (Fin N) (Fin N) ℝ := (1 / 2 : ℝ) • ((1 : Matrix (Fin N) (Fin N) ℝ) - P)
  have hE0_sq : E0 * E0 = E0 := by
    simp only [E0, Matrix.smul_mul, Matrix.mul_smul, hJJ, smul_smul]
    congr 1; field_simp [hNne]
  have hEp_sq : Ep * Ep = Ep := by
    simp only [Ep, E0, sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, hPP, hPJ, hJP, hJJ, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hNne]; ring
  have hEm_sq : Em * Em = Em := by
    simp only [Em, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, hPP]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hAE0 : A * E0 = ((q + 1 : ℕ) : ℝ) • E0 := by
    simp only [E0, Matrix.mul_smul, hAJ, smul_smul, mul_comm]
  have hE0A : E0 * A = ((q + 1 : ℕ) : ℝ) • E0 := by
    simp only [E0, Matrix.smul_mul, hJA, smul_smul, mul_comm]
  have hAEp : A * Ep = Ep * A := by
    simp only [Ep, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul,
      Matrix.mul_one, Matrix.one_mul, hAP, hAE0, hE0A]
  have hAEm : A * Em = Em * A := by
    simp only [Em, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul,
      Matrix.mul_one, Matrix.one_mul, hAP]
  let Mp := Ep * A
  let Mm := Em * A
  have hMp_Ep : Mp * Ep = Mp := by
    calc Mp * Ep = (Ep * A) * Ep := rfl
      _ = Ep * (A * Ep) := Matrix.mul_assoc _ _ _
      _ = Ep * (Ep * A) := by rw [hAEp]
      _ = (Ep * Ep) * A := (Matrix.mul_assoc _ _ _).symm
      _ = Mp := by rw [hEp_sq]
  have hEp_Mp : Ep * Mp = Mp := by
    simp only [Mp, ← Matrix.mul_assoc, hEp_sq]
  have hMm_Em : Mm * Em = Mm := by
    calc Mm * Em = (Em * A) * Em := rfl
      _ = Em * (A * Em) := Matrix.mul_assoc _ _ _
      _ = Em * (Em * A) := by rw [hAEm]
      _ = (Em * Em) * A := (Matrix.mul_assoc _ _ _).symm
      _ = Mm := by rw [hEm_sq]
  have hEm_Mm : Em * Mm = Mm := by
    simp only [Mm, ← Matrix.mul_assoc, hEm_sq]
  have hMp2 : Mp * Mp = ((q : ℝ) - 1) • Ep := by
    have h1 : Mp * Mp = Ep * (A * A) := by
      calc Mp * Mp = (Ep * A) * (Ep * A) := rfl
        _ = (Ep * Ep) * (A * A) := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A Ep, hAEp,
            Matrix.mul_assoc, ← Matrix.mul_assoc Ep Ep]
        _ = Ep * (A * A) := by rw [hEp_sq]
    rw [h1, hA2]
    simp only [Ep, E0, mul_sub, mul_add, sub_mul, add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, hPP, hPJ, hJP, hJJ, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hNne]; ring
  have hMm2 : Mm * Mm = ((q : ℝ) + 1) • Em := by
    have h1 : Mm * Mm = Em * (A * A) := by
      calc Mm * Mm = (Em * A) * (Em * A) := rfl
        _ = (Em * Em) * (A * A) := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A Em, hAEm,
            Matrix.mul_assoc, ← Matrix.mul_assoc Em Em]
        _ = Em * (A * A) := by rw [hEm_sq]
    rw [h1, hA2]
    simp only [Em, mul_sub, mul_add, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, hPP, hPJ]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hqp1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  obtain ⟨a, ha⟩ := sq_eigen_trace Mp Ep hqm1_pos hEp_sq hMp_Ep hEp_Mp hMp2
  obtain ⟨b, hb⟩ := sq_eigen_trace Mm Em hqp1_pos hEm_sq hMm_Em hEm_Mm hMm2
  -- Partition of identity: E0 + Ep + Em = 1
  have hpart : E0 + Ep + Em = 1 := by
    ext i j
    simp only [E0, Ep, Em, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hE0_tr : E0.trace = 1 := by
    simp only [E0, Matrix.trace_smul, smul_eq_mul]
    have hJtr : J.trace = (N : ℝ) := by simp [Matrix.trace, J]
    rw [hJtr]; field_simp [hNne]
  -- Compute tr(A) = 0
  have hAtr : A.trace = 0 := by
    simp [Matrix.trace, A]
  have hA_decomp : A = ((q + 1 : ℕ) : ℝ) • E0 + Mp + Mm := by
    calc A = 1 * A := (Matrix.one_mul A).symm
      _ = (E0 + Ep + Em) * A := by rw [hpart]
      _ = E0 * A + Ep * A + Em * A := by simp [add_mul]
      _ = ((q + 1 : ℕ) : ℝ) • E0 + Mp + Mm := by rw [hE0A]
  have htr1 : ((q : ℝ) + 1) + (a : ℝ) * Real.sqrt ((q : ℝ) - 1) +
      (b : ℝ) * Real.sqrt ((q : ℝ) + 1) = 0 := by
    have h := congrArg Matrix.trace hA_decomp
    rw [hAtr, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      hE0_tr, mul_one, ha, hb] at h
    push_cast at h
    linarith
  -- Compute tr(A^3) via decomposition
  have hA3_decomp : A * A * A =
      (((q : ℝ) + 1) ^ 3) • E0 + ((q : ℝ) - 1) • Mp + ((q : ℝ) + 1) • Mm := by
    have hE0_3 : E0 * (A * A * A) = (((q : ℝ) + 1) ^ 3) • E0 := by
      have h1 : E0 * A = ((q : ℝ) + 1) • E0 := by simpa using hE0A
      calc E0 * (A * A * A) = ((E0 * A) * A) * A := by simp [Matrix.mul_assoc]
        _ = ((((q : ℝ) + 1) • E0) * A) * A := by rw [h1]
        _ = (((q : ℝ) + 1) • (E0 * A)) * A := by rw [Matrix.smul_mul]
        _ = ((((q : ℝ) + 1) * ((q : ℝ) + 1)) • E0) * A := by rw [h1, smul_smul]
        _ = (((q : ℝ) + 1) ^ 3) • E0 := by rw [Matrix.smul_mul, h1, smul_smul]; congr 1; ring
    have hEp_3 : Ep * (A * A * A) = ((q : ℝ) - 1) • Mp := by
      have h1 : Ep * (A * A) = Mp * Mp := by
        calc Ep * (A * A) = (Ep * Ep) * (A * A) := by rw [hEp_sq]
          _ = Ep * (Ep * A) * A := by simp only [Matrix.mul_assoc]
          _ = Ep * (A * Ep) * A := by rw [hAEp]
          _ = (Ep * A) * (Ep * A) := by simp only [Matrix.mul_assoc]
      calc Ep * (A * A * A) = (Ep * (A * A)) * A := by simp [Matrix.mul_assoc]
        _ = (Mp * Mp) * A := by rw [h1]
        _ = (((q : ℝ) - 1) • Ep) * A := by rw [hMp2]
        _ = ((q : ℝ) - 1) • Mp := by rw [Matrix.smul_mul]
    have hEm_3 : Em * (A * A * A) = ((q : ℝ) + 1) • Mm := by
      have h1 : Em * (A * A) = Mm * Mm := by
        calc Em * (A * A) = (Em * Em) * (A * A) := by rw [hEm_sq]
          _ = Em * (Em * A) * A := by simp only [Matrix.mul_assoc]
          _ = Em * (A * Em) * A := by rw [hAEm]
          _ = (Em * A) * (Em * A) := by simp only [Matrix.mul_assoc]
      calc Em * (A * A * A) = (Em * (A * A)) * A := by simp [Matrix.mul_assoc]
        _ = (Mm * Mm) * A := by rw [h1]
        _ = (((q : ℝ) + 1) • Em) * A := by rw [hMm2]
        _ = ((q : ℝ) + 1) • Mm := by rw [Matrix.smul_mul]
    calc A * A * A = 1 * (A * A * A) := (Matrix.one_mul _).symm
      _ = (E0 + Ep + Em) * (A * A * A) := by rw [hpart]
      _ = E0 * (A * A * A) + Ep * (A * A * A) + Em * (A * A * A) := by simp [add_mul]
      _ = _ := by rw [hE0_3, hEp_3, hEm_3]
  -- Compute tr(A^3) combinatorially from htri
  have hA3_comb : (A * A * A).trace =
      (N : ℝ) * (if Even q then (q : ℝ) else (q : ℝ) + 1) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    have hdiag : ∀ v : Fin N, (A * A * A) v v =
        if Even q then (q : ℝ) else (q : ℝ) + 1 := by
      intro v
      have h1 : (A * A * A) v v =
          ((∑ u ∈ G.neighborFinset v, (G.neighborFinset v ∩ G.neighborFinset u).card : ℕ) : ℝ) := by
        simp only [Matrix.mul_apply, A, Matrix.of_apply]
        have hstep1 : ∀ u : Fin N,
            (∑ w : Fin N, (if G.Adj v w then (1 : ℝ) else 0) * (if G.Adj w u then 1 else 0)) *
              (if G.Adj u v then 1 else 0) =
            if u ∈ G.neighborFinset v then ((G.neighborFinset v ∩ G.neighborFinset u).card : ℝ) else 0 := by
          intro u
          by_cases huv : G.Adj u v
          · have hmem : u ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).mpr huv.symm
            simp only [huv, ↓reduceIte, mul_one, hmem]
            have hterm : ∀ w : Fin N,
                (if G.Adj v w then (1 : ℝ) else 0) * (if G.Adj w u then 1 else 0) =
                if w ∈ G.neighborFinset v ∩ G.neighborFinset u then 1 else 0 := by
              intro w
              simp only [Finset.mem_inter, mem_neighborFinset]
              by_cases h1 : G.Adj v w <;> by_cases h2 : G.Adj u w
              · simp [h1, h2, h2.symm]
              · have : ¬ G.Adj w u := fun h => h2 h.symm
                simp [h1, h2, this]
              · simp [h1, h2]
              · simp [h1, h2]
            simp_rw [hterm]
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            simp
          · have hmem : u ∉ G.neighborFinset v := fun h =>
              huv ((mem_neighborFinset _ _ _).mp h).symm
            simp [huv, hmem]
        simp_rw [hstep1]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_sum]
      rw [h1, htri v]
      split_ifs <;> push_cast <;> rfl
    simp_rw [hdiag]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htr3 : (N : ℝ) * (if Even q then (q : ℝ) else (q : ℝ) + 1) =
      ((q : ℝ) + 1) ^ 3 + ((q : ℝ) - 1) * ((a : ℝ) * Real.sqrt ((q : ℝ) - 1)) +
      ((q : ℝ) + 1) * ((b : ℝ) * Real.sqrt ((q : ℝ) + 1)) := by
    have h := congrArg Matrix.trace hA3_decomp
    rw [hA3_comb] at h
    rw [h, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul (r := ((q : ℝ) + 1) ^ 3),
      Matrix.trace_smul (r := (q : ℝ) - 1),
      Matrix.trace_smul (r := (q : ℝ) + 1),
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hE0_tr, mul_one, ha, hb]
  have hNcast : (N : ℝ) = (q : ℝ) ^ 2 + (q : ℝ) + 2 := by
    simp only [N]; push_cast; ring
  rw [hNcast] at htr3
  exact spectral_arithmetic_forces_q5 hq a b htr1 htr3

/-! ### Part 6: Ruling out `q = 5` (`N = 32`) via the `SRG(16, 6, 2, 2)` quotient and 9 four-cycles -/

private lemma q5_srg16_path5_closes {V16 : Type*} [Fintype V16] [DecidableEq V16]
    (H : SimpleGraph V16) [DecidableRel H.Adj]
    (hH_cn : ∀ x y : V16, x ≠ y → (H.neighborFinset x ∩ H.neighborFinset y).card = 2)
    (x a b c d e f : V16)
    (hNx : H.neighborFinset x = {a, b, c, d, e, f})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (h1 : H.Adj a b) (h2 : H.Adj b c) (h3 : H.Adj c d) (h4 : H.Adj d e) :
    H.Adj e f ∧ H.Adj f a := by
  have hmem : ∀ w ∈ ({a, b, c, d, e, f} : Finset V16), H.Adj x w := fun w hw =>
    (mem_neighborFinset _ _ _).mp (by rw [hNx]; exact hw)
  have hxf : H.Adj x f := hmem f (by simp)
  -- f has 2 neighbors in N_H(x); b, c, d already have 2 neighbors in N_H(x) (cannot be adjacent to f)
  have hnot_fb : ¬ H.Adj f b := by
    intro hfb
    have hsub : ({a, c, f} : Finset V16) ⊆ H.neighborFinset x ∩ H.neighborFinset b := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨by rw [hNx]; simp, (mem_neighborFinset _ _ _).mpr h1.symm⟩
      · exact Finset.mem_inter.mpr ⟨by rw [hNx]; simp, (mem_neighborFinset _ _ _).mpr h2⟩
      · exact Finset.mem_inter.mpr ⟨by rw [hNx]; simp, (mem_neighborFinset _ _ _).mpr hfb.symm⟩
    have h3' : 3 ≤ (H.neighborFinset x ∩ H.neighborFinset b).card := by
      have hc : ({a, c, f} : Finset V16).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hac, haf]), Finset.card_pair hcf]
      rw [← hc]; exact Finset.card_le_card hsub
    have := hH_cn x b (H.ne_of_adj (hmem b (by simp)))
    omega
  have hnot_fc : ¬ H.Adj f c := by
    intro hfc
    have hsub : ({b, d, f} : Finset V16) ⊆ H.neighborFinset x ∩ H.neighborFinset c := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨by rw [hNx]; simp, (mem_neighborFinset _ _ _).mpr h2.symm⟩
      · exact Finset.mem_inter.mpr ⟨by rw [hNx]; simp, (mem_neighborFinset _ _ _).mpr h3⟩
      · exact Finset.mem_inter.mpr ⟨by rw [hNx]; simp, (mem_neighborFinset _ _ _).mpr hfc.symm⟩
    have h3' : 3 ≤ (H.neighborFinset x ∩ H.neighborFinset c).card := by
      have hc : ({b, d, f} : Finset V16).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hbd, hbf]), Finset.card_pair hdf]
      rw [← hc]; exact Finset.card_le_card hsub
    have := hH_cn x c (H.ne_of_adj (hmem c (by simp)))
    omega
  have hnot_fd : ¬ H.Adj f d := by
    intro hfd
    have hsub : ({c, e, f} : Finset V16) ⊆ H.neighborFinset x ∩ H.neighborFinset d := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨by rw [hNx]; simp, (mem_neighborFinset _ _ _).mpr h3.symm⟩
      · exact Finset.mem_inter.mpr ⟨by rw [hNx]; simp, (mem_neighborFinset _ _ _).mpr h4⟩
      · exact Finset.mem_inter.mpr ⟨by rw [hNx]; simp, (mem_neighborFinset _ _ _).mpr hfd.symm⟩
    have h3' : 3 ≤ (H.neighborFinset x ∩ H.neighborFinset d).card := by
      have hc : ({c, e, f} : Finset V16).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hce, hcf]), Finset.card_pair hef]
      rw [← hc]; exact Finset.card_le_card hsub
    have := hH_cn x d (H.ne_of_adj (hmem d (by simp)))
    omega
  have hsub_f : H.neighborFinset x ∩ H.neighborFinset f ⊆ {a, e} := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hwx, hwf⟩
    rw [hNx] at hwx
    rw [mem_neighborFinset] at hwf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwx ⊢
    rcases hwx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hwf hnot_fb
    · exact absurd hwf hnot_fc
    · exact absurd hwf hnot_fd
    · exact Or.inr rfl
    · exact absurd hwf (H.loopless.irrefl w)
  have hfeq : H.neighborFinset x ∩ H.neighborFinset f = {a, e} :=
    Finset.eq_of_subset_of_card_le hsub_f
      (by rw [Finset.card_pair hae, hH_cn x f (H.ne_of_adj hxf)])
  have hfa : H.Adj f a := (mem_neighborFinset _ _ _).mp
    (Finset.mem_inter.mp (by rw [hfeq]; simp)).2
  have hfe : H.Adj f e := (mem_neighborFinset _ _ _).mp
    (Finset.mem_inter.mp (by rw [hfeq]; simp)).2
  exact ⟨hfe.symm, hfa⟩

private lemma q5_srg16_nine_cycles {V16 : Type*} [Fintype V16] [DecidableEq V16]
    (H : SimpleGraph V16) [DecidableRel H.Adj] (X u0 u1 u2 u3 u4 u5 : V16)
    (ε : V16 → V16 → ZMod 2)
    (hε_symm : ∀ x y : V16, ε x y = ε y x)
    (hC4_parity : ∀ a b c d : V16,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d a →
      ε a b + ε b c + ε c d + ε d a = 1)
    (hH_deg : ∀ x : V16, (H.neighborFinset x).card = 6)
    (hH_cn : ∀ x y : V16, x ≠ y → (H.neighborFinset x ∩ H.neighborFinset y).card = 2)
    (hH_no_tri_in_nbhd : ∀ x a b c : V16,
      H.Adj x a → H.Adj x b → H.Adj x c →
      H.Adj a b → H.Adj b c → H.Adj c a → False)
    (hNX_eq : H.neighborFinset X = {u5, u0, u1, u2, u3, u4})
    (hXu0 : H.Adj X u0) (hu1X : H.Adj X u1) (hu2X : H.Adj X u2)
    (hu3X : H.Adj X u3) (hu4X : H.Adj X u4) (hu5X : H.Adj X u5)
    (hu01 : H.Adj u0 u1) (hu12 : H.Adj u1 u2) (hu23 : H.Adj u2 u3)
    (hu34 : H.Adj u3 u4) (hu45_adj : H.Adj u4 u5) (hu05 : H.Adj u0 u5)
    (h01 : u0 ≠ u1) (h05 : u0 ≠ u5) (h12 : u1 ≠ u2)
    (hu15 : u1 ≠ u5) (hu20 : u2 ≠ u0) (hu25 : u2 ≠ u5)
    (hu30 : u3 ≠ u0) (hu31 : u3 ≠ u1) (hu32 : u3 ≠ u2) (hu35 : u3 ≠ u5)
    (hu45 : ¬ u4 = u5) (hu40 : ¬ u4 = u0) (hu41 : ¬ u4 = u1)
    (hu42 : ¬ u4 = u2) (hu43 : ¬ u4 = u3) :
    False := by
  have hH_path5_closes := q5_srg16_path5_closes H hH_cn
  -- Step 6: Define the 4 needed 2-hop vertices y2, y5, z0, z2 in R_H = V16 \ ({X} ∪ N_H(X))
  have hget_cn : ∀ a b : V16, a ≠ b → H.Adj X a → H.Adj X b →
      ∃ y : V16, y ≠ X ∧ H.Adj a y ∧ H.Adj b y := by
    intro a b hab hXa hXb
    have hX_in : X ∈ H.neighborFinset a ∩ H.neighborFinset b :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hXa.symm, (mem_neighborFinset _ _ _).mpr hXb.symm⟩
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hX_in, hH_cn a b hab]; norm_num :
      0 < ((H.neighborFinset a ∩ H.neighborFinset b).erase X).card)
    rcases Finset.mem_erase.mp hy with ⟨hyX, hyab⟩
    rcases Finset.mem_inter.mp hyab with ⟨hya, hyb⟩
    exact ⟨y, hyX, (mem_neighborFinset _ _ _).mp hya, (mem_neighborFinset _ _ _).mp hyb⟩
  -- For any y ≠ X, y ∈ N_H(X) is impossible if y is adjacent to non-consecutive or adjacent pair whose C_6 neighbors are accounted for
  -- Specifically: y5 = common neighbor of u5, u0 (≠ X); y2 = common neighbor of u2, u3 (≠ X);
  -- z0 = common neighbor of u0, u3 (≠ X); z2 = common neighbor of u2, u5 (≠ X).
  -- We also need y0 (u0, u1), y1 (u1, u2), y3 (u3, u4), y4 (u4, u5) to list N_H(u0), N_H(u2), N_H(u3), N_H(u5)!
  obtain ⟨y0, hy0X, hy0_u0, hy0_u1⟩ := hget_cn u0 u1 h01 hXu0 hu1X
  obtain ⟨y1, hy1X, hy1_u1, hy1_u2⟩ := hget_cn u1 u2 h12 hu1X hu2X
  obtain ⟨y2, hy2X, hy2_u2, hy2_u3⟩ := hget_cn u2 u3 hu32.symm hu2X hu3X
  obtain ⟨y3, hy3X, hy3_u3, hy3_u4⟩ := hget_cn u3 u4 (Ne.symm hu43) hu3X hu4X
  obtain ⟨y4, hy4X, hy4_u4, hy4_u5⟩ := hget_cn u4 u5 hu45 hu4X hu5X
  obtain ⟨y5, hy5X, hy5_u5, hy5_u0⟩ := hget_cn u5 u0 h05.symm hu5X hXu0
  obtain ⟨z0, hz0X, hz0_u0, hz0_u3⟩ := hget_cn u0 u3 hu30.symm hXu0 hu3X
  obtain ⟨z2, hz2X, hz2_u2, hz2_u5⟩ := hget_cn u2 u5 hu25 hu2X hu5X
  -- Show none of y0..y5, z0, z2 is in N_H(X)
  have hnot_in_NX_pair : ∀ y a b : V16, H.Adj X a → H.Adj X b → H.Adj a b →
      H.Adj a y → H.Adj b y → y ≠ X → ¬ H.Adj X y := fun y a b hXa hXb hab hay hby _ hXy =>
    hH_no_tri_in_nbhd X a b y hXa hXb hXy hab hby hay.symm
  have hy0_not : ¬ H.Adj X y0 := hnot_in_NX_pair y0 u0 u1 hXu0 hu1X hu01 hy0_u0 hy0_u1 hy0X
  have hy1_not : ¬ H.Adj X y1 := hnot_in_NX_pair y1 u1 u2 hu1X hu2X hu12 hy1_u1 hy1_u2 hy1X
  have hy2_not : ¬ H.Adj X y2 := hnot_in_NX_pair y2 u2 u3 hu2X hu3X hu23 hy2_u2 hy2_u3 hy2X
  have hy3_not : ¬ H.Adj X y3 := hnot_in_NX_pair y3 u3 u4 hu3X hu4X hu34 hy3_u3 hy3_u4 hy3X
  have hy4_not : ¬ H.Adj X y4 := hnot_in_NX_pair y4 u4 u5 hu4X hu5X hu45_adj hy4_u4 hy4_u5 hy4X
  have hy5_not : ¬ H.Adj X y5 := hnot_in_NX_pair y5 u5 u0 hu5X hXu0 hu05.symm hy5_u5 hy5_u0 hy5X
  -- Also z0 ∉ N_H(X) and z2 ∉ N_H(X): in C_6 = N_H(X), opposite vertices u0, u3 have NO common neighbor in N_H(X)
  have hno_opp_cn : ∀ a b c d e f z : V16,
      H.neighborFinset X = {a, b, c, d, e, f} →
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → a ≠ f →
      b ≠ c → b ≠ d → b ≠ e → b ≠ f →
      c ≠ d → c ≠ e → c ≠ f → d ≠ e → d ≠ f → e ≠ f →
      H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d e → H.Adj e f → H.Adj f a →
      H.Adj a z → H.Adj d z → ¬ H.Adj X z := by
    intro a b c d e f z hNx hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef
      h1 h2 h3 h4 h5 h6 haz hdz hXz
    have hz_in : z ∈ ({a, b, c, d, e, f} : Finset V16) := by rw [← hNx, mem_neighborFinset]; exact hXz
    have hm : ∀ w ∈ ({a, b, c, d, e, f} : Finset V16), H.Adj X w := fun w hw =>
      (mem_neighborFinset _ _ _).mp (by rw [hNx]; exact hw)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
    rcases hz_in with rfl | rfl | rfl | rfl | rfl | rfl
    · exact H.loopless.irrefl z haz
    · -- z ~ d and z ~ c, c ~ d => triangle z-c-d in N_H(X)
      exact hH_no_tri_in_nbhd X z c d (hm z (by simp)) (hm c (by simp)) (hm d (by simp)) h2 h3 hdz
    · exact hH_no_tri_in_nbhd X a b z (hm a (by simp)) (hm b (by simp)) (hm z (by simp)) h1 h2 haz.symm
    · exact H.loopless.irrefl z hdz
    · exact hH_no_tri_in_nbhd X z f a (hm z (by simp)) (hm f (by simp)) (hm a (by simp)) h5 h6 haz
    · exact hH_no_tri_in_nbhd X d e z (hm d (by simp)) (hm e (by simp)) (hm z (by simp)) h4 h5 hdz.symm
  have hz0_not : ¬ H.Adj X z0 :=
    hno_opp_cn u0 u1 u2 u3 u4 u5 z0
      (by rw [hNX_eq]; ext w; simp; tauto)
      h01 hu20.symm hu30.symm (Ne.symm hu40) h05
      h12 hu31.symm (Ne.symm hu41) hu15
      hu32.symm (Ne.symm hu42) hu25 (Ne.symm hu43) hu35 hu45
      hu01 hu12 hu23 hu34 hu45_adj hu05.symm hz0_u0 hz0_u3
  have hz2_not : ¬ H.Adj X z2 :=
    hno_opp_cn u2 u3 u4 u5 u0 u1 z2
      (by rw [hNX_eq]; ext w; simp; tauto)
      hu32.symm (Ne.symm hu42) hu25 hu20 h12.symm
      (Ne.symm hu43) hu35 hu30 hu31
      hu45 hu40 hu41 h05.symm hu15.symm h01
      hu23 hu34 hu45_adj hu05.symm hu01 hu12 hz2_u2 hz2_u5
  -- Key uniqueness for 2-hop vertices: each y ∉ {X} ∪ N_H(X) has EXACTLY 2 neighbors in N_H(X)!
  have h2hop_eq : ∀ y a b : V16, y ≠ X → ¬ H.Adj X y →
      a ≠ b → H.Adj X a → H.Adj X b → H.Adj a y → H.Adj b y →
      H.neighborFinset X ∩ H.neighborFinset y = {a, b} := by
    intro y a b hyX _ hab hXa hXb hay hby
    apply Finset.eq_of_subset_of_card_le
    · rw [Finset.subset_iff]; intro w hw
      have hsub : ({a, b} : Finset V16) ⊆ H.neighborFinset X ∩ H.neighborFinset y := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hXa, (mem_neighborFinset _ _ _).mpr hay.symm⟩
        · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hXb, (mem_neighborFinset _ _ _).mpr hby.symm⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab, hH_cn X y hyX.symm])
      rw [heq]; exact hw
    · rw [hH_cn X y hyX.symm, Finset.card_pair hab]
  have hy0_nb := h2hop_eq y0 u0 u1 hy0X hy0_not h01 hXu0 hu1X hy0_u0 hy0_u1
  have hy1_nb := h2hop_eq y1 u1 u2 hy1X hy1_not h12 hu1X hu2X hy1_u1 hy1_u2
  have hy2_nb := h2hop_eq y2 u2 u3 hy2X hy2_not hu32.symm hu2X hu3X hy2_u2 hy2_u3
  have hy3_nb := h2hop_eq y3 u3 u4 hy3X hy3_not (Ne.symm hu43) hu3X hu4X hy3_u3 hy3_u4
  have hy4_nb := h2hop_eq y4 u4 u5 hy4X hy4_not hu45 hu4X hu5X hy4_u4 hy4_u5
  have hy5_nb := h2hop_eq y5 u5 u0 hy5X hy5_not h05.symm hu5X hXu0 hy5_u5 hy5_u0
  have hz0_nb := h2hop_eq z0 u0 u3 hz0X hz0_not hu30.symm hXu0 hu3X hz0_u0 hz0_u3
  have hz2_nb := h2hop_eq z2 u2 u5 hz2X hz2_not hu25 hu2X hu5X hz2_u2 hz2_u5
  -- Helper: two 2-hop vertices with different neighbor pairs in N_H(X) are distinct
  have h2hop_ne : ∀ {p q a b c d : V16},
      H.neighborFinset X ∩ H.neighborFinset p = {a, b} →
      H.neighborFinset X ∩ H.neighborFinset q = {c, d} →
      ({a, b} : Finset V16) ≠ {c, d} → p ≠ q := fun hp hq hne h => hne (by rw [← hp, ← hq, h])
  have hpair_ne : ∀ {a b c d : V16}, a ≠ c → a ≠ d → ({a, b} : Finset V16) ≠ {c, d} := by
    intro a b c d hac had heq
    have hmem : a ∈ ({c, d} : Finset V16) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl <;> contradiction
  -- Distinctness among {y0..y5, z0, z2}
  have hy5_y0 : y5 ≠ y0 := h2hop_ne hy5_nb hy0_nb (hpair_ne h05.symm hu15.symm)
  have hy5_z0 : y5 ≠ z0 := h2hop_ne hy5_nb hz0_nb (hpair_ne h05.symm hu35.symm)
  have hy0_z0 : y0 ≠ z0 := h2hop_ne hy0_nb hz0_nb (fun heq => by
    have : u1 ∈ ({u0, u3} : Finset V16) := by rw [← heq]; simp
    simp [h01.symm, hu31.symm] at this)
  have hy1_y2 : y1 ≠ y2 := h2hop_ne hy1_nb hy2_nb (hpair_ne h12 hu31.symm)
  have hy1_z2 : y1 ≠ z2 := h2hop_ne hy1_nb hz2_nb (hpair_ne h12 hu15)
  have hy2_z2 : y2 ≠ z2 := h2hop_ne hy2_nb hz2_nb (fun heq => by
    have : u3 ∈ ({u2, u5} : Finset V16) := by rw [← heq]; simp
    simp [hu32, hu35] at this)
  have hy2_y3 : y2 ≠ y3 := h2hop_ne hy2_nb hy3_nb (hpair_ne hu32.symm (Ne.symm hu42))
  have hy2_z0 : y2 ≠ z0 := h2hop_ne hy2_nb hz0_nb (hpair_ne hu20 hu32.symm)
  have hy3_z0 : y3 ≠ z0 := h2hop_ne hy3_nb hz0_nb (fun heq => by
    have : u4 ∈ ({u0, u3} : Finset V16) := by rw [← heq]; simp
    simp [hu40, hu43] at this)
  have hy4_y5 : y4 ≠ y5 := h2hop_ne hy4_nb hy5_nb (hpair_ne hu45 hu40)
  have hy4_z2 : y4 ≠ z2 := h2hop_ne hy4_nb hz2_nb (hpair_ne hu42 hu45)
  have hy5_z2 : y5 ≠ z2 := h2hop_ne hy5_nb hz2_nb (fun heq => by
    have : u0 ∈ ({u2, u5} : Finset V16) := by rw [← heq]; simp
    simp [hu20.symm, h05] at this)
  have hy2_y5 : y2 ≠ y5 := h2hop_ne hy2_nb hy5_nb (hpair_ne hu25 hu20)
  have hz0_z2 : z0 ≠ z2 := h2hop_ne hz0_nb hz2_nb (hpair_ne hu20.symm h05)
  -- Helper: given a 6-element subset of H.neighborFinset u, it equals H.neighborFinset u
  have hnb_eq6 : ∀ u a b c d e f : V16,
      H.Adj u a → H.Adj u b → H.Adj u c → H.Adj u d → H.Adj u e → H.Adj u f →
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → a ≠ f →
      b ≠ c → b ≠ d → b ≠ e → b ≠ f →
      c ≠ d → c ≠ e → c ≠ f → d ≠ e → d ≠ f → e ≠ f →
      H.neighborFinset u = {a, b, c, d, e, f} := by
    intro u a b c d e f ha hb hc hd he hf hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (mem_neighborFinset _ _ _).mpr ‹_›
    · rw [hH_deg u,
          Finset.card_insert_of_notMem (by simp [hab, hac, had, hae, haf]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe, hbf]),
          Finset.card_insert_of_notMem (by simp [hcd, hce, hcf]),
          Finset.card_insert_of_notMem (by simp [hde, hdf]),
          Finset.card_pair hef]
  -- Step 7: Apply hH_path5_closes at u0, u2, u3, u5 to get z0 ~ y5, z0 ~ y2, z2 ~ y5, z2 ~ y2!
  -- At u0: path y5 - u5 - X - u1 - y0, 6th neighbor z0 => z0 ~ y5 (and z0 ~ y0)
  have hNu0 : H.neighborFinset u0 = {y5, u5, X, u1, y0, z0} :=
    hnb_eq6 u0 y5 u5 X u1 y0 z0
      hy5_u0 hu05 hXu0.symm hu01 hy0_u0 hz0_u0
      (fun h => hy5_not (h ▸ hu5X)) hy5X (fun h => hy5_not (h ▸ hu1X)) hy5_y0 hy5_z0
      (H.ne_of_adj hu5X).symm hu15.symm (fun h => hy0_not (h ▸ hu5X)) (fun h => hz0_not (h ▸ hu5X))
      (H.ne_of_adj hu1X) hy0X.symm hz0X.symm
      (fun h => hy0_not (h ▸ hu1X)) (fun h => hz0_not (h ▸ hu1X)) hy0_z0
  have ⟨_, hz0_y5⟩ := hH_path5_closes u0 y5 u5 X u1 y0 z0 hNu0
    (fun h => hy5_not (h ▸ hu5X)) hy5X (fun h => hy5_not (h ▸ hu1X)) hy5_y0 hy5_z0
    (H.ne_of_adj hu5X).symm hu15.symm (fun h => hy0_not (h ▸ hu5X)) (fun h => hz0_not (h ▸ hu5X))
    (H.ne_of_adj hu1X) hy0X.symm hz0X.symm
    (fun h => hy0_not (h ▸ hu1X)) (fun h => hz0_not (h ▸ hu1X)) hy0_z0
    hy5_u5.symm hu5X.symm hu1X hy0_u1
  -- At u2: path y1 - u1 - X - u3 - y2, 6th neighbor z2 => y2 ~ z2
  have hNu2 : H.neighborFinset u2 = {y1, u1, X, u3, y2, z2} :=
    hnb_eq6 u2 y1 u1 X u3 y2 z2
      hy1_u2 hu12.symm hu2X.symm hu23 hy2_u2 hz2_u2
      (fun h => hy1_not (h ▸ hu1X)) hy1X (fun h => hy1_not (h ▸ hu3X)) hy1_y2 hy1_z2
      (H.ne_of_adj hu1X).symm hu31.symm (fun h => hy2_not (h ▸ hu1X)) (fun h => hz2_not (h ▸ hu1X))
      (H.ne_of_adj hu3X) hy2X.symm hz2X.symm
      (fun h => hy2_not (h ▸ hu3X)) (fun h => hz2_not (h ▸ hu3X)) hy2_z2
  have ⟨hy2_z2_adj, _⟩ := hH_path5_closes u2 y1 u1 X u3 y2 z2 hNu2
    (fun h => hy1_not (h ▸ hu1X)) hy1X (fun h => hy1_not (h ▸ hu3X)) hy1_y2 hy1_z2
    (H.ne_of_adj hu1X).symm hu31.symm (fun h => hy2_not (h ▸ hu1X)) (fun h => hz2_not (h ▸ hu1X))
    (H.ne_of_adj hu3X) hy2X.symm hz2X.symm
    (fun h => hy2_not (h ▸ hu3X)) (fun h => hz2_not (h ▸ hu3X)) hy2_z2
    hy1_u1.symm hu1X.symm hu3X hy2_u3
  -- At u3: path y2 - u2 - X - u4 - y3, 6th neighbor z0 => z0 ~ y2
  have hNu3 : H.neighborFinset u3 = {y2, u2, X, u4, y3, z0} :=
    hnb_eq6 u3 y2 u2 X u4 y3 z0
      hy2_u3 hu23.symm hu3X.symm hu34 hy3_u3 hz0_u3
      (fun h => hy2_not (h ▸ hu2X)) hy2X (fun h => hy2_not (h ▸ hu4X)) hy2_y3 hy2_z0
      (H.ne_of_adj hu2X).symm (Ne.symm hu42) (fun h => hy3_not (h ▸ hu2X)) (fun h => hz0_not (h ▸ hu2X))
      (H.ne_of_adj hu4X) hy3X.symm hz0X.symm
      (fun h => hy3_not (h ▸ hu4X)) (fun h => hz0_not (h ▸ hu4X)) hy3_z0
  have ⟨_, hz0_y2⟩ := hH_path5_closes u3 y2 u2 X u4 y3 z0 hNu3
    (fun h => hy2_not (h ▸ hu2X)) hy2X (fun h => hy2_not (h ▸ hu4X)) hy2_y3 hy2_z0
    (H.ne_of_adj hu2X).symm (Ne.symm hu42) (fun h => hy3_not (h ▸ hu2X)) (fun h => hz0_not (h ▸ hu2X))
    (H.ne_of_adj hu4X) hy3X.symm hz0X.symm
    (fun h => hy3_not (h ▸ hu4X)) (fun h => hz0_not (h ▸ hu4X)) hy3_z0
    hy2_u2.symm hu2X.symm hu4X hy3_u4
  -- At u5: path y4 - u4 - X - u0 - y5, 6th neighbor z2 => y5 ~ z2
  have hNu5 : H.neighborFinset u5 = {y4, u4, X, u0, y5, z2} :=
    hnb_eq6 u5 y4 u4 X u0 y5 z2
      hy4_u5 hu45_adj.symm hu5X.symm hu05.symm hy5_u5 hz2_u5
      (fun h => hy4_not (h ▸ hu4X)) hy4X (fun h => hy4_not (h ▸ hXu0)) hy4_y5 hy4_z2
      (H.ne_of_adj hu4X).symm hu40 (fun h => hy5_not (h ▸ hu4X)) (fun h => hz2_not (h ▸ hu4X))
      (H.ne_of_adj hXu0) hy5X.symm hz2X.symm
      (fun h => hy5_not (h ▸ hXu0)) (fun h => hz2_not (h ▸ hXu0)) hy5_z2
  have ⟨hy5_z2_adj, _⟩ := hH_path5_closes u5 y4 u4 X u0 y5 z2 hNu5
    (fun h => hy4_not (h ▸ hu4X)) hy4X (fun h => hy4_not (h ▸ hXu0)) hy4_y5 hy4_z2
    (H.ne_of_adj hu4X).symm hu40 (fun h => hy5_not (h ▸ hu4X)) (fun h => hz2_not (h ▸ hu4X))
    (H.ne_of_adj hXu0) hy5X.symm hz2X.symm
    (fun h => hy5_not (h ▸ hXu0)) (fun h => hz2_not (h ▸ hXu0)) hy5_z2
    hy4_u4.symm hu4X.symm hXu0 hy5_u0
  -- Step 8: Sum the 9 C_4 parity equations in ZMod 2!
  have hc1 : ε X u2 + ε u2 z2 + ε z2 u5 + ε u5 X = 1 :=
    hC4_parity X u2 z2 u5
      (H.ne_of_adj hu2X) hz2X.symm (H.ne_of_adj hu5X)
      (H.ne_of_adj hz2_u2) hu25 (H.ne_of_adj hz2_u5).symm
      hu2X hz2_u2 hz2_u5.symm hu5X.symm
  have hc2 : ε X u5 + ε u5 y5 + ε y5 u0 + ε u0 X = 1 :=
    hC4_parity X u5 y5 u0
      (H.ne_of_adj hu5X) hy5X.symm (H.ne_of_adj hXu0)
      (H.ne_of_adj hy5_u5) h05.symm (H.ne_of_adj hy5_u0).symm
      hu5X hy5_u5 hy5_u0.symm hXu0.symm
  have hc3 : ε X u0 + ε u0 z0 + ε z0 u3 + ε u3 X = 1 :=
    hC4_parity X u0 z0 u3
      (H.ne_of_adj hXu0) hz0X.symm (H.ne_of_adj hu3X)
      (H.ne_of_adj hz0_u0) hu30.symm (H.ne_of_adj hz0_u3).symm
      hXu0 hz0_u0 hz0_u3.symm hu3X.symm
  have hc4 : ε X u2 + ε u2 y2 + ε y2 u3 + ε u3 X = 1 :=
    hC4_parity X u2 y2 u3
      (H.ne_of_adj hu2X) hy2X.symm (H.ne_of_adj hu3X)
      (H.ne_of_adj hy2_u2) hu32.symm (H.ne_of_adj hy2_u3).symm
      hu2X hy2_u2 hy2_u3.symm hu3X.symm
  have hc5 : ε u2 u3 + ε u3 z0 + ε z0 y2 + ε y2 u2 = 1 :=
    hC4_parity u2 u3 z0 y2
      hu32.symm (fun h => hz0_not (h ▸ hu2X)) (fun h => hy2_not (h ▸ hu2X))
      (H.ne_of_adj hz0_u3) (H.ne_of_adj hy2_u3) hy2_z0.symm
      hu23 hz0_u3 hz0_y2 hy2_u2.symm
  have hc6 : ε z2 u5 + ε u5 u0 + ε u0 y5 + ε y5 z2 = 1 :=
    hC4_parity z2 u5 u0 y5
      (H.ne_of_adj hz2_u5).symm (fun h => hz2_not (h ▸ hXu0)) hy5_z2.symm
      h05.symm (H.ne_of_adj hy5_u5) (H.ne_of_adj hy5_u0)
      hz2_u5.symm hu05.symm hy5_u0 hy5_z2_adj
  have hc7 : ε z2 y5 + ε y5 z0 + ε z0 y2 + ε y2 z2 = 1 :=
    hC4_parity z2 y5 z0 y2
      hy5_z2.symm hz0_z2.symm hy2_z2.symm
      hy5_z0 hy2_y5.symm hy2_z0.symm
      hy5_z2_adj.symm hz0_y5.symm hz0_y2 hy2_z2_adj
  have hc8 : ε z2 u2 + ε u2 u3 + ε u3 y2 + ε y2 z2 = 1 :=
    hC4_parity z2 u2 u3 y2
      (H.ne_of_adj hz2_u2).symm (fun h => hz2_not (h ▸ hu3X)) hy2_z2.symm
      hu32.symm (H.ne_of_adj hy2_u2) (H.ne_of_adj hy2_u3)
      hz2_u2.symm hu23 hy2_u3 hy2_z2_adj
  have hc9 : ε u5 u0 + ε u0 z0 + ε z0 y5 + ε y5 u5 = 1 :=
    hC4_parity u5 u0 z0 y5
      h05.symm (fun h => hz0_not (h ▸ hu5X)) (H.ne_of_adj hy5_u5)
      (H.ne_of_adj hz0_u0) (H.ne_of_adj hy5_u0) hy5_z0.symm
      hu05.symm hz0_u0 hz0_y5 hy5_u5.symm
  -- Rewrite symmetric pairs using hε_symm and add all 9 equations in ZMod 2
  rw [hε_symm u5 X] at hc1
  rw [hε_symm y5 u0, hε_symm u0 X] at hc2
  rw [hε_symm z0 u3] at hc3
  rw [hε_symm y2 u3] at hc4
  rw [hε_symm y2 u2] at hc5
  rw [hε_symm y5 z2] at hc6
  rw [hε_symm y5 z0] at hc7
  rw [hε_symm z2 u2] at hc8
  rw [hε_symm y5 u5] at hc9
  have hsum : (ε X u2 + ε u2 z2 + ε z2 u5 + ε X u5) +
      (ε X u5 + ε u5 y5 + ε u0 y5 + ε X u0) +
      (ε X u0 + ε u0 z0 + ε u3 z0 + ε u3 X) +
      (ε X u2 + ε u2 y2 + ε u3 y2 + ε u3 X) +
      (ε u2 u3 + ε u3 z0 + ε z0 y2 + ε u2 y2) +
      (ε z2 u5 + ε u5 u0 + ε u0 y5 + ε z2 y5) +
      (ε z2 y5 + ε z0 y5 + ε z0 y2 + ε y2 z2) +
      (ε u2 z2 + ε u2 u3 + ε u3 y2 + ε y2 z2) +
      (ε u5 u0 + ε u0 z0 + ε z0 y5 + ε u5 y5) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by
    rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9]
  have h0eq1 : (0 : ZMod 2) = 1 := by
    have hlhs : (ε X u2 + ε u2 z2 + ε z2 u5 + ε X u5) +
        (ε X u5 + ε u5 y5 + ε u0 y5 + ε X u0) +
        (ε X u0 + ε u0 z0 + ε u3 z0 + ε u3 X) +
        (ε X u2 + ε u2 y2 + ε u3 y2 + ε u3 X) +
        (ε u2 u3 + ε u3 z0 + ε z0 y2 + ε u2 y2) +
        (ε z2 u5 + ε u5 u0 + ε u0 y5 + ε z2 y5) +
        (ε z2 y5 + ε z0 y5 + ε z0 y2 + ε y2 z2) +
        (ε u2 z2 + ε u2 u3 + ε u3 y2 + ε y2 z2) +
        (ε u5 u0 + ε u0 z0 + ε z0 y5 + ε u5 y5) = 0 := by
      have h2 : (2 : ZMod 2) = 0 := by decide
      calc _ = 2 * (ε X u2 + ε u2 z2 + ε z2 u5 + ε X u5 + ε u5 y5 + ε u0 y5 + ε X u0 +
          ε u0 z0 + ε u3 z0 + ε u3 X + ε u2 y2 + ε u3 y2 + ε u2 u3 + ε z0 y2 + ε u5 u0 +
          ε z2 y5 + ε z0 y5 + ε y2 z2) := by ring
        _ = 0 := by rw [h2, zero_mul]
    have hrhs : (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ZMod 2) = 1 := by decide
    rw [hlhs, hrhs] at hsum
    exact hsum
  exact zero_ne_one h0eq1

private lemma q5_srg16_parity_contradiction {V16 : Type*} [Fintype V16] [DecidableEq V16]
    (H : SimpleGraph V16) [DecidableRel H.Adj] (X : V16)
    (ε : V16 → V16 → ZMod 2)
    (hε_symm : ∀ x y : V16, ε x y = ε y x)
    (hC4_parity : ∀ a b c d : V16,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d a →
      ε a b + ε b c + ε c d + ε d a = 1)
    (hH_deg : ∀ x : V16, (H.neighborFinset x).card = 6)
    (hH_cn : ∀ x y : V16, x ≠ y → (H.neighborFinset x ∩ H.neighborFinset y).card = 2)
    (hH_no_tri_in_nbhd : ∀ x a b c : V16,
      H.Adj x a → H.Adj x b → H.Adj x c →
      H.Adj a b → H.Adj b c → H.Adj c a → False) :
    False := by
  have hH_path5_closes := q5_srg16_path5_closes H hH_cn
  -- Step 5: Build the C_6 neighborhood u0 - u1 - u2 - u3 - u4 - u5 - u0 of X
  have hXdeg := hH_deg X
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset X).card)
  have hXu0 : H.Adj X u0 := (mem_neighborFinset _ _ _).mp hu0
  have hu0_cn := hH_cn X u0 (H.ne_of_adj hXu0)
  obtain ⟨u1, hu1_m, u5, hu5_m, hu15⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.neighborFinset X ∩ H.neighborFinset u0).card)
  rcases Finset.mem_inter.mp hu1_m with ⟨hu1X, hu01⟩
  rcases Finset.mem_inter.mp hu5_m with ⟨hu5X, hu05⟩
  rw [mem_neighborFinset] at hu1X hu01 hu5X hu05
  -- u1 has 2 neighbors in N_H(X): u0 and a new vertex u2
  have hu1_cn := hH_cn X u1 (H.ne_of_adj hu1X)
  have hu0_in_u1 : u0 ∈ H.neighborFinset X ∩ H.neighborFinset u1 :=
    Finset.mem_inter.mpr ⟨hu0, (mem_neighborFinset _ _ _).mpr hu01.symm⟩
  obtain ⟨u2, hu2_m⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hu0_in_u1, hu1_cn]; norm_num :
    0 < ((H.neighborFinset X ∩ H.neighborFinset u1).erase u0).card)
  rcases Finset.mem_erase.mp hu2_m with ⟨hu20, hu2_in⟩
  rcases Finset.mem_inter.mp hu2_in with ⟨hu2X, hu12⟩
  rw [mem_neighborFinset] at hu2X hu12
  have hu25 : u2 ≠ u5 := fun h => hH_no_tri_in_nbhd X u0 u1 u5 hXu0 hu1X hu5X hu01 (h ▸ hu12) hu05.symm
  -- u2 has 2 neighbors in N_H(X): u1 and a new vertex u3
  have hu2_cn := hH_cn X u2 (H.ne_of_adj hu2X)
  have hu1_in_u2 : u1 ∈ H.neighborFinset X ∩ H.neighborFinset u2 :=
    Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hu1X, (mem_neighborFinset _ _ _).mpr hu12.symm⟩
  obtain ⟨u3, hu3_m⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hu1_in_u2, hu2_cn]; norm_num :
    0 < ((H.neighborFinset X ∩ H.neighborFinset u2).erase u1).card)
  rcases Finset.mem_erase.mp hu3_m with ⟨hu31, hu3_in⟩
  rcases Finset.mem_inter.mp hu3_in with ⟨hu3X, hu23⟩
  rw [mem_neighborFinset] at hu3X hu23
  have hu30 : u3 ≠ u0 := fun h => hH_no_tri_in_nbhd X u0 u1 u2 hXu0 hu1X hu2X hu01 hu12 (h ▸ hu23)
  have hu32 : u3 ≠ u2 := (H.ne_of_adj hu23).symm
  have hu35 : u3 ≠ u5 := by
    intro hu35_eq
    replace hu23 : H.Adj u2 u5 := hu35_eq ▸ hu23
    -- If u3 = u5, then u0 - u1 - u2 - u5 - u0 is a 4-cycle in N_H(X), leaving 2 vertices in N_H(X)
    -- which would have to have degree 2 in N_H(X) inside just 2 vertices — impossible!
    have h4sub : ({u0, u1, u2, u5} : Finset V16) ⊆ H.neighborFinset X := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> exact (mem_neighborFinset _ _ _).mpr ‹_›
    have h4card : ({u0, u1, u2, u5} : Finset V16).card = 4 := by
      have h01 : u0 ≠ u1 := H.ne_of_adj hu01
      have h05 : u0 ≠ u5 := H.ne_of_adj hu05
      have h12 : u1 ≠ u2 := H.ne_of_adj hu12
      rw [Finset.card_insert_of_notMem (by simp [h01, hu20.symm, h05]),
          Finset.card_insert_of_notMem (by simp [h12, hu15]),
          Finset.card_pair hu25]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset h4sub, hXdeg, h4card]; norm_num :
      0 < (H.neighborFinset X \ {u0, u1, u2, u5}).card)
    rcases Finset.mem_sdiff.mp hw with ⟨hwX, hw4⟩
    have hw_not_in4 : ∀ t ∈ ({u0, u1, u2, u5} : Finset V16), ¬ H.Adj w t := by
      intro t ht hwt
      -- Each of u0, u1, u2, u5 already has 2 neighbors in {u0, u1, u2, u5} ⊆ N_H(X)
      have h01 : u0 ≠ u1 := H.ne_of_adj hu01
      have h05 : u0 ≠ u5 := H.ne_of_adj hu05
      have h12 : u1 ≠ u2 := H.ne_of_adj hu12
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw4
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · have hs : ({u1, u5, w} : Finset V16) ⊆ H.neighborFinset X ∩ H.neighborFinset t := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hu1X, (mem_neighborFinset _ _ _).mpr hu01⟩
          · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hu5X, (mem_neighborFinset _ _ _).mpr hu05⟩
          · exact Finset.mem_inter.mpr ⟨hwX, (mem_neighborFinset _ _ _).mpr hwt.symm⟩
        have hc := Finset.card_le_card hs
        rw [Finset.card_insert_of_notMem (by simp [hu15, Ne.symm hw4.2.1]),
            Finset.card_pair (Ne.symm hw4.2.2.2), hu0_cn] at hc; omega
      · have hs : ({u0, u2, w} : Finset V16) ⊆ H.neighborFinset X ∩ H.neighborFinset t := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hu0, (mem_neighborFinset _ _ _).mpr hu01.symm⟩
          · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hu2X, (mem_neighborFinset _ _ _).mpr hu12⟩
          · exact Finset.mem_inter.mpr ⟨hwX, (mem_neighborFinset _ _ _).mpr hwt.symm⟩
        have hc := Finset.card_le_card hs
        rw [Finset.card_insert_of_notMem (by simp [hu20.symm, Ne.symm hw4.1]),
            Finset.card_pair (Ne.symm hw4.2.2.1), hu1_cn] at hc; omega
      · have hs : ({u1, u5, w} : Finset V16) ⊆ H.neighborFinset X ∩ H.neighborFinset t := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hu1X, (mem_neighborFinset _ _ _).mpr hu12.symm⟩
          · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hu5X, (mem_neighborFinset _ _ _).mpr hu23⟩
          · exact Finset.mem_inter.mpr ⟨hwX, (mem_neighborFinset _ _ _).mpr hwt.symm⟩
        have hc := Finset.card_le_card hs
        rw [Finset.card_insert_of_notMem (by simp [hu15, Ne.symm hw4.2.1]),
            Finset.card_pair (Ne.symm hw4.2.2.2), hu2_cn] at hc; omega
      · have hs : ({u0, u2, w} : Finset V16) ⊆ H.neighborFinset X ∩ H.neighborFinset t := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hu0, (mem_neighborFinset _ _ _).mpr hu05.symm⟩
          · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hu2X, (mem_neighborFinset _ _ _).mpr hu23.symm⟩
          · exact Finset.mem_inter.mpr ⟨hwX, (mem_neighborFinset _ _ _).mpr hwt.symm⟩
        have hc := Finset.card_le_card hs
        rw [Finset.card_insert_of_notMem (by simp [hu20.symm, Ne.symm hw4.1]),
            Finset.card_pair (Ne.symm hw4.2.2.1), hH_cn X t (H.ne_of_adj hu5X)] at hc; omega
    have hsubw : H.neighborFinset X ∩ H.neighborFinset w ⊆ (H.neighborFinset X \ {u0, u1, u2, u5}).erase w := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzX, hzw⟩
      rw [mem_neighborFinset] at hzw
      refine Finset.mem_erase.mpr ⟨(H.ne_of_adj hzw).symm, Finset.mem_sdiff.mpr ⟨hzX, ?_⟩⟩
      intro hz4; exact hw_not_in4 z hz4 hzw
    have hc := Finset.card_le_card hsubw
    rw [hH_cn X w (H.ne_of_adj ((mem_neighborFinset _ _ _).mp hwX)),
        Finset.card_erase_of_mem hw, Finset.card_sdiff_of_subset h4sub, hXdeg, h4card] at hc
    omega
  -- Now there is a 6th vertex u4 in N_H(X) \ {u5, u0, u1, u2, u3}
  have h01 : u0 ≠ u1 := H.ne_of_adj hu01
  have h05 : u0 ≠ u5 := H.ne_of_adj hu05
  have h12 : u1 ≠ u2 := H.ne_of_adj hu12
  have h5sub : ({u5, u0, u1, u2, u3} : Finset V16) ⊆ H.neighborFinset X := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact (mem_neighborFinset _ _ _).mpr ‹_›
  have h5card : ({u5, u0, u1, u2, u3} : Finset V16).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [h05.symm, hu15.symm, hu25.symm, hu35.symm]),
        Finset.card_insert_of_notMem (by simp [h01, hu20.symm, hu30.symm]),
        Finset.card_insert_of_notMem (by simp [h12, hu31.symm]),
        Finset.card_pair hu32.symm]
  obtain ⟨u4, hu4_m⟩ := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset h5sub, hXdeg, h5card]; norm_num :
    0 < (H.neighborFinset X \ {u5, u0, u1, u2, u3}).card)
  rcases Finset.mem_sdiff.mp hu4_m with ⟨hu4X_m, hu4_not5⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu4_not5
  rcases hu4_not5 with ⟨hu45, hu40, hu41, hu42, hu43⟩
  have hNX_eq : H.neighborFinset X = {u5, u0, u1, u2, u3, u4} := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      by_cases hw5 : w ∈ ({u5, u0, u1, u2, u3} : Finset V16)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw5 ⊢
        rcases hw5 with rfl | rfl | rfl | rfl | rfl <;> simp
      · have h1 : (H.neighborFinset X \ {u5, u0, u1, u2, u3}).card = 1 := by
          rw [Finset.card_sdiff_of_subset h5sub, hXdeg, h5card]
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
        have hwu : w = u4 := by
          have hw' : w ∈ H.neighborFinset X \ {u5, u0, u1, u2, u3} := Finset.mem_sdiff.mpr ⟨hw, hw5⟩
          rw [hz, Finset.mem_singleton] at hw' hu4_m
          rw [hw', hu4_m]
        subst hwu; simp
    · have hc6 : ({u5, u0, u1, u2, u3, u4} : Finset V16).card = 6 := by
        rw [Finset.card_insert_of_notMem (by simp [h05.symm, hu15.symm, hu25.symm, hu35.symm, Ne.symm hu45]),
            Finset.card_insert_of_notMem (by simp [h01, hu20.symm, hu30.symm, Ne.symm hu40]),
            Finset.card_insert_of_notMem (by simp [h12, hu31.symm, Ne.symm hu41]),
            Finset.card_insert_of_notMem (by simp [hu32.symm, Ne.symm hu42]),
            Finset.card_pair (Ne.symm hu43)]
      rw [hXdeg, hc6]
  have ⟨hu34, hu45_adj⟩ := hH_path5_closes X u5 u0 u1 u2 u3 u4 hNX_eq
    h05.symm hu15.symm hu25.symm hu35.symm (Ne.symm hu45)
    h01 hu20.symm hu30.symm (Ne.symm hu40)
    h12 hu31.symm (Ne.symm hu41) hu32.symm (Ne.symm hu42) (Ne.symm hu43)
    hu05.symm hu01 hu12 hu23
  exact q5_srg16_nine_cycles H X u0 u1 u2 u3 u4 u5 ε hε_symm hC4_parity hH_deg hH_cn
    hH_no_tri_in_nbhd hNX_eq hXu0 hu1X hu2X hu3X ((mem_neighborFinset _ _ _).mp hu4X_m) hu5X
    hu01 hu12 hu23 hu34 hu45_adj hu05 h01 h05 h12 hu15 hu20 hu25 hu30 hu31 hu32 hu35
    hu45 hu40 hu41 hu42 hu43

private lemma upper_bound_q5_false
    (G : SimpleGraph (Fin 32)) [DecidableRel G.Adj]
    (hcn : ∀ u v : Fin 32, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1)
    (hreg : ∀ v : Fin 32, G.degree v = 6)
    (htri : ∀ v : Fin 32,
      (∑ u ∈ G.neighborFinset v, (G.neighborFinset v ∩ G.neighborFinset u).card) = 6)
    (π : Fin 32 → Fin 32)
    (hπ_ne : ∀ v, π v ≠ v)
    (hπ_inv : ∀ v, π (π v) = v)
    (hπ_cn : ∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card =
      if v = π u then 0 else 1) :
    False := by
  -- Step 1: No vertex is adjacent to its antipode π v, and π is an automorphism of G
  have hnot_adj_π : ∀ v : Fin 32, ¬ G.Adj v (π v) := by
    intro v hadj
    -- Every u ∈ N(v) must have (N(v) ∩ N(u)).card = 1 since sum = 6 and each ≤ 1
    have hmem : π v ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).mpr hadj
    have hsum := htri v
    have hle : ∀ u ∈ G.neighborFinset v, (G.neighborFinset v ∩ G.neighborFinset u).card ≤ 1 :=
      fun u hu => hcn v u (G.ne_of_adj ((mem_neighborFinset _ _ _).mp hu))
    have hzero : (G.neighborFinset v ∩ G.neighborFinset (π v)).card = 0 := by
      rw [hπ_cn v (π v) (hπ_ne v).symm]; simp
    have hsum_le : ∑ u ∈ G.neighborFinset v, (G.neighborFinset v ∩ G.neighborFinset u).card ≤ 5 := by
      rw [← Finset.add_sum_erase _ _ hmem, hzero, zero_add]
      calc ∑ u ∈ (G.neighborFinset v).erase (π v), (G.neighborFinset v ∩ G.neighborFinset u).card
          ≤ ∑ _u ∈ (G.neighborFinset v).erase (π v), 1 :=
            Finset.sum_le_sum fun u hu => hle u (Finset.mem_of_mem_erase hu)
        _ = 5 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hmem,
              card_neighborFinset_eq_degree, hreg v]
    omega
  -- π preserves adjacency: since A P = P A (or directly via common neighbors!)
  -- Direct combinatorial proof: for u ~ v, in N(u) every vertex has 1 neighbor in N(u),
  -- Wait: simpler! Use A*P = P*A on Fin 32 matrices? Even simpler:
  -- u ~ v => u and π v have 0? No: A^2 = 5I + J - P commutes with A, so AP = PA directly!
  have hπ_adj : ∀ u v : Fin 32, G.Adj u v ↔ G.Adj (π u) (π v) := by
    let A : Matrix (Fin 32) (Fin 32) ℝ := Matrix.of fun u v => if G.Adj u v then 1 else 0
    let P : Matrix (Fin 32) (Fin 32) ℝ := Matrix.of fun u v => if v = π u then 1 else 0
    let J : Matrix (Fin 32) (Fin 32) ℝ := Matrix.of fun _ _ => 1
    have hAJ : A * J = (6 : ℝ) • J := by
      ext u v
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, A, J, Matrix.of_apply, mul_one]
      have : (∑ w : Fin 32, if G.Adj u w then (1 : ℝ) else 0) = (G.degree u : ℝ) := by
        rw [← card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
        have hf : Finset.univ.filter (fun w => G.Adj u w) = G.neighborFinset u := by
          ext w; simp [mem_neighborFinset]
        rw [hf]; simp
      rw [this, hreg u]; norm_num
    have hJA : J * A = (6 : ℝ) • J := by
      ext u v
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, A, J, Matrix.of_apply, one_mul]
      have : (∑ w : Fin 32, if G.Adj w v then (1 : ℝ) else 0) = (G.degree v : ℝ) := by
        rw [← card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
        have hf : Finset.univ.filter (fun w => G.Adj w v) = G.neighborFinset v := by
          ext w; simp [mem_neighborFinset, SimpleGraph.adj_comm]
        rw [hf]; simp
      rw [this, hreg v]; norm_num
    have hA2 : A * A = (5 : ℝ) • (1 : Matrix (Fin 32) (Fin 32) ℝ) + J - P := by
      ext u v
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, A, J, P, Matrix.of_apply]
      have hcn_sum : (∑ w : Fin 32, (if G.Adj u w then (1 : ℝ) else 0) * (if G.Adj w v then 1 else 0)) =
          ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) := by
        have hterm : ∀ w : Fin 32,
            (if G.Adj u w then (1 : ℝ) else 0) * (if G.Adj w v then 1 else 0) =
            if w ∈ G.neighborFinset u ∩ G.neighborFinset v then 1 else 0 := by
          intro w; simp only [Finset.mem_inter, mem_neighborFinset]
          by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v w
          · simp [h1, h2, h2.symm]
          · have : ¬ G.Adj w v := fun h => h2 h.symm
            simp [h1, h2, this]
          · simp [h1, h2]
          · simp [h1, h2]
        simp_rw [hterm]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
      rw [hcn_sum]
      by_cases huv : u = v
      · subst huv
        rw [Finset.inter_self, card_neighborFinset_eq_degree, hreg u]
        have hne : u ≠ π u := (hπ_ne u).symm
        simp [hne]; norm_num
      · rw [hπ_cn u v huv]
        simp only [huv, ↓reduceIte, mul_zero, zero_add]
        by_cases h : v = π u <;> simp [h]
    have hAP : A * P = P * A := by
      have h1 : A * (A * A) = (A * A) * A := (Matrix.mul_assoc A A A).symm
      rw [hA2] at h1
      simp only [mul_sub, sub_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, hAJ, hJA] at h1
      ext u v
      have h1uv := congrFun (congrFun h1 u) v
      simp only [Matrix.sub_apply, Matrix.add_apply] at h1uv
      linarith
    intro u v
    have h1 := congrFun (congrFun hAP u) (π v)
    simp only [Matrix.mul_apply, A, P, Matrix.of_apply] at h1
    rw [Finset.sum_eq_single v] at h1
    · rw [Finset.sum_eq_single (π u)] at h1
      · simp only [↓reduceIte, mul_one, one_mul] at h1
        by_cases h1' : G.Adj u v <;> by_cases h2' : G.Adj (π u) (π v) <;> simp_all
      · intro w _ hw; simp [hw]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro w _ hw
      have : π v ≠ π w := fun h => hw (by rw [← hπ_inv v, ← hπ_inv w, h])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Also: no vertex u can be adjacent to both v and π v
  have hnot_both : ∀ u v : Fin 32, ¬ (G.Adj u v ∧ G.Adj u (π v)) := by
    rintro u v ⟨h1, h2⟩
    have hmem : u ∈ G.neighborFinset v ∩ G.neighborFinset (π v) := by
      simp [mem_neighborFinset, h1.symm, h2.symm]
    have h0 : (G.neighborFinset v ∩ G.neighborFinset (π v)).card = 0 := by
      rw [hπ_cn v (π v) (hπ_ne v).symm]; simp
    rw [Finset.card_eq_zero] at h0
    rw [h0] at hmem; exact Finset.notMem_empty u hmem
  -- Step 2: Quotient graph H on V16 := {u : Fin 32 // u < π u}
  let V16 := {u : Fin 32 // u < π u}
  let proj : Fin 32 → V16 := fun u =>
    if h : u < π u then ⟨u, h⟩
    else ⟨π u, by
      have hne : u ≠ π u := (hπ_ne u).symm
      rw [hπ_inv u]
      exact lt_of_le_of_ne (not_lt.mp h) hne.symm⟩
  have hproj_eq : ∀ u : Fin 32, (proj u).1 = u ∨ (proj u).1 = π u := by
    intro u; dsimp [proj]; split_ifs <;> simp
  have hproj_π : ∀ u : Fin 32, proj (π u) = proj u := by
    intro u
    ext
    simp only [proj]
    split_ifs with h1 h2 h2
    · rw [hπ_inv u] at h1; exact absurd h1 (not_lt.mpr (le_of_lt h2))
    · rfl
    · simp [hπ_inv u]
    · rw [hπ_inv u] at h1; exact absurd (lt_of_le_of_ne (not_lt.mp h2) (hπ_ne u)) h1
  have hproj_sub : ∀ x : V16, proj x.1 = x := by
    intro x; ext; dsimp [proj]; simp [x.2]
  have hproj_eq_iff : ∀ u v : Fin 32, proj u = proj v ↔ u = v ∨ u = π v := by
    intro u v
    constructor
    · intro h
      have h1 := congrArg Subtype.val h
      rcases hproj_eq u with hu | hu <;> rcases hproj_eq v with hv | hv
      · exact Or.inl (by rw [← hu, ← hv, h1])
      · exact Or.inr (by rw [← hu, ← hv, h1])
      · exact Or.inr (by rw [← hπ_inv u, ← hu, h1, hv])
      · exact Or.inl (by rw [← hπ_inv u, ← hπ_inv v, ← hu, ← hv, h1])
    · rintro (rfl | rfl)
      · rfl
      · exact hproj_π v
  let H : SimpleGraph V16 := {
    Adj := fun x y => G.Adj x.1 y.1 ∨ G.Adj x.1 (π y.1)
    symm := ⟨by
      rintro x y (h | h)
      · exact Or.inl h.symm
      · have h' := (hπ_adj _ _).mp h.symm
        rw [hπ_inv] at h'
        exact Or.inr h'⟩
    loopless := ⟨by
      rintro x (h | h)
      · exact G.loopless.irrefl x.1 h
      · exact hnot_adj_π x.1 h⟩
  }
  let : DecidableRel H.Adj := fun x y => inferInstanceAs (Decidable (G.Adj x.1 y.1 ∨ G.Adj x.1 (π y.1)))
  -- Edge parity ε : V16 → V16 → ZMod 2
  let ε : V16 → V16 → ZMod 2 := fun x y => if G.Adj x.1 y.1 then 0 else 1
  have hε_symm : ∀ x y : V16, ε x y = ε y x := by
    intro x y; simp [ε, SimpleGraph.adj_comm]
  -- Lift property: if H.Adj x y, then for any u with proj u = x, there is a lift of y adjacent to u
  -- More directly: for a 4-cycle a - b - c - d - a in H (with 4 distinct vertices), ε ab + ε bc + ε cd + ε da = 1!
  have hC4_parity : ∀ a b c d : V16,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d a →
      ε a b + ε b c + ε c d + ε d a = 1 := by
    intro a b c d hab hac had hbc hbd hcd h1 h2 h3 h4
    by_contra hne1
    have hz2_cases : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
    have hsum0 : ε a b + ε b c + ε c d + ε d a = 0 := by
      rcases hz2_cases (ε a b + ε b c + ε c d + ε d a) with h | h
      · exact h
      · exact absurd h hne1
    -- Lift path a -> b -> c -> d -> a starting at a.1 in G
    let flip : ZMod 2 → Fin 32 → Fin 32 := fun s u => if s = 0 then u else π u
    have hflip_step : ∀ (x y : V16) (s : ZMod 2), H.Adj x y →
        G.Adj (flip s x.1) (flip (s + ε x y) y.1) := by
      intro x y s hxy
      rcases hxy with hadj | hadjπ
      · have hε0 : ε x y = 0 := by simp [ε, hadj]
        rw [hε0, add_zero]
        rcases hz2_cases s with rfl | rfl
        · simpa [flip] using hadj
        · simpa [flip] using (hπ_adj _ _).mp hadj
      · have hnot : ¬ G.Adj x.1 y.1 := fun h => hnot_both x.1 y.1 ⟨h, hadjπ⟩
        have hε1 : ε x y = 1 := by simp [ε, hnot]
        rw [hε1]
        rcases hz2_cases s with rfl | rfl
        · simpa [flip] using hadjπ
        · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          rw [h11]
          have h' := (hπ_adj _ _).mp hadjπ
          rw [hπ_inv] at h'
          simpa [flip] using h'
    let v0 := flip 0 a.1
    let v1 := flip (0 + ε a b) b.1
    let v2 := flip (0 + ε a b + ε b c) c.1
    let v3 := flip (0 + ε a b + ε b c + ε c d) d.1
    have he1 : G.Adj v0 v1 := hflip_step a b 0 h1
    have he2 : G.Adj v1 v2 := hflip_step b c (0 + ε a b) h2
    have he3 : G.Adj v2 v3 := hflip_step c d (0 + ε a b + ε b c) h3
    have he4 : G.Adj v3 v0 := by
      have h := hflip_step d a (0 + ε a b + ε b c + ε c d) h4
      have hs : 0 + ε a b + ε b c + ε c d + ε d a = 0 := by rw [zero_add]; exact hsum0
      rw [hs] at h; exact h
    have hproj_flip : ∀ s (x : V16), proj (flip s x.1) = x := by
      intro s x
      rcases hz2_cases s with rfl | rfl
      · simpa [flip] using hproj_sub x
      · simp only [flip, one_ne_zero, ↓reduceIte, hproj_π, hproj_sub]
    have hv02 : v0 ≠ v2 := fun h => hac (by
      have h1 := congrArg proj h
      rw [hproj_flip 0 a, hproj_flip _ c] at h1
      exact h1)
    have hv13 : v1 ≠ v3 := fun h => hbd (by
      have h1 := congrArg proj h
      rw [hproj_flip _ b, hproj_flip _ d] at h1
      exact h1)
    have hsub : ({v1, v3} : Finset (Fin 32)) ⊆ G.neighborFinset v0 ∩ G.neighborFinset v2 := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [Finset.mem_inter, mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact ⟨he1, he2.symm⟩
      · exact ⟨he4.symm, he3⟩
    have h2' : 2 ≤ (G.neighborFinset v0 ∩ G.neighborFinset v2).card := by
      calc 2 = ({v1, v3} : Finset (Fin 32)).card := (Finset.card_pair hv13).symm
        _ ≤ _ := Finset.card_le_card hsub
    have := hcn v0 v2 hv02
    omega
  -- Step 3: H is 6-regular and every pair x ≠ y in H has exactly 2 common neighbors
  have hH_deg : ∀ x : V16, (H.neighborFinset x).card = 6 := by
    intro x
    have himg : (G.neighborFinset x.1).image proj = H.neighborFinset x := by
      ext y
      simp only [Finset.mem_image, mem_neighborFinset, H]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases hproj_eq w with h | h
        · exact Or.inl (by rw [h]; exact hw)
        · exact Or.inr (by rw [h, hπ_inv]; exact hw)
      · rintro (h | h)
        · exact ⟨y.1, h, hproj_sub y⟩
        · exact ⟨π y.1, h, by rw [hproj_π, hproj_sub]⟩
    rw [← himg, Finset.card_image_of_injOn]
    · rw [card_neighborFinset_eq_degree, hreg x.1]
    · intro w₁ hw₁ w₂ hw₂ hpeq
      simp only [Finset.mem_coe, mem_neighborFinset] at hw₁ hw₂
      rcases (hproj_eq_iff w₁ w₂).mp hpeq with rfl | rfl
      · rfl
      · exact absurd ⟨hw₂, hw₁⟩ (hnot_both x.1 w₂)
  have hH_cn : ∀ x y : V16, x ≠ y → (H.neighborFinset x ∩ H.neighborFinset y).card = 2 := by
    intro x y hxy
    have hxy1 : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    have hxyπ : x.1 ≠ π y.1 := fun h => by
      have : proj x.1 = proj (π y.1) := congrArg proj h
      rw [hproj_sub, hproj_π, hproj_sub] at this
      exact hxy this
    have hcn1 : (G.neighborFinset x.1 ∩ G.neighborFinset y.1).card = 1 := by
      rw [hπ_cn x.1 y.1 hxy1]
      have : y.1 ≠ π x.1 := fun h => hxyπ (by rw [h, hπ_inv])
      simp [this]
    have hcn2 : (G.neighborFinset x.1 ∩ G.neighborFinset (π y.1)).card = 1 := by
      rw [hπ_cn x.1 (π y.1) hxyπ]
      have : π y.1 ≠ π x.1 := fun h => hxy1 (by rw [← hπ_inv x.1, ← hπ_inv y.1, h])
      simp [this]
    obtain ⟨w₁, hw₁⟩ := Finset.card_eq_one.mp hcn1
    obtain ⟨w₂, hw₂⟩ := Finset.card_eq_one.mp hcn2
    have hw₁m : G.Adj x.1 w₁ ∧ G.Adj y.1 w₁ := by
      have h : w₁ ∈ G.neighborFinset x.1 ∩ G.neighborFinset y.1 := by rw [hw₁]; simp
      simpa [mem_neighborFinset] using h
    have hw₂m : G.Adj x.1 w₂ ∧ G.Adj (π y.1) w₂ := by
      have h : w₂ ∈ G.neighborFinset x.1 ∩ G.neighborFinset (π y.1) := by rw [hw₂]; simp
      simpa [mem_neighborFinset] using h
    have hproj_ne : proj w₁ ≠ proj w₂ := by
      intro h
      rcases (hproj_eq_iff w₁ w₂).mp h with rfl | rfl
      · exact hnot_both w₁ y.1 ⟨hw₁m.2.symm, hw₂m.2.symm⟩
      · exact hnot_both x.1 w₂ ⟨hw₂m.1, hw₁m.1⟩
    have hset : H.neighborFinset x ∩ H.neighborFinset y = {proj w₁, proj w₂} := by
      ext z
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzx, hzy⟩
        -- Lift z to a neighbor w of x.1 in G
        have hlift : ∃ w, proj w = z ∧ G.Adj x.1 w := by
          rcases hzx with h | h
          · exact ⟨z.1, hproj_sub z, h⟩
          · exact ⟨π z.1, by rw [hproj_π, hproj_sub], h⟩
        obtain ⟨w, rfl, hxw⟩ := hlift
        have hyw : G.Adj y.1 w ∨ G.Adj (π y.1) w := by
          rcases hzy with h | h
          · rcases hproj_eq w with hw | hw
            · left; rw [← hw]; exact h
            · right; have := (hπ_adj _ _).mp h; rw [hw, hπ_inv] at this; exact this
          · rcases hproj_eq w with hw | hw
            · right; have := (hπ_adj _ _).mp h; rw [hπ_inv, hw] at this; exact this
            · left; rw [hw, hπ_inv] at h; exact h
        rcases hyw with h | h
        · left
          have hm : w ∈ G.neighborFinset x.1 ∩ G.neighborFinset y.1 := by
            simp [mem_neighborFinset, hxw, h]
          rw [hw₁, Finset.mem_singleton] at hm; rw [hm]
        · right
          have hm : w ∈ G.neighborFinset x.1 ∩ G.neighborFinset (π y.1) := by
            simp [mem_neighborFinset, hxw, h]
          rw [hw₂, Finset.mem_singleton] at hm; rw [hm]
      · rintro (rfl | rfl)
        · refine ⟨?_, ?_⟩
          · rcases hproj_eq w₁ with h | h
            · exact Or.inl (by rw [h]; exact hw₁m.1)
            · exact Or.inr (by rw [h, hπ_inv]; exact hw₁m.1)
          · rcases hproj_eq w₁ with h | h
            · exact Or.inl (by rw [h]; exact hw₁m.2)
            · exact Or.inr (by rw [h, hπ_inv]; exact hw₁m.2)
        · refine ⟨?_, ?_⟩
          · rcases hproj_eq w₂ with h | h
            · exact Or.inl (by rw [h]; exact hw₂m.1)
            · exact Or.inr (by rw [h, hπ_inv]; exact hw₂m.1)
          · rcases hproj_eq w₂ with h | h
            · exact Or.inr (by rw [h]; exact (hπ_adj _ _).mpr (by rw [hπ_inv]; exact hw₂m.2))
            · exact Or.inl (by rw [h]; exact (hπ_adj _ _).mpr (by rw [hπ_inv]; exact hw₂m.2))
    rw [hset, Finset.card_pair hproj_ne]
  -- Step 4: Every neighborhood N_H(x) is a 6-cycle (no triangles in N_H(x))
  have hH_no_tri_in_nbhd : ∀ x a b c : V16,
      H.Adj x a → H.Adj x b → H.Adj x c →
      H.Adj a b → H.Adj b c → H.Adj c a → False := by
    intro x a b c hxa hxb hxc hab hbc hca
    -- In N_H(x), a, b, c form a K_3; since every vertex in N_H(x) has degree 2 in N_H(x),
    -- {a, b, c} is a connected component of N_H(x).
    -- On the other hand, lifting x.1's neighbors in G gives a perfect matching on N_H(x)
    -- (every w ∈ N_G(x.1) has a unique neighbor w' ∈ N_G(x.1), so proj w ~ proj w' in N_H(x)
    -- and proj w ≠ proj w'). A 3-element component {a, b, c} cannot be partitioned into pairs!
    have hcomp_closed : ∀ u ∈ ({a, b, c} : Finset V16), ∀ v ∈ H.neighborFinset x,
        H.Adj u v → v ∈ ({a, b, c} : Finset V16) := by
      intro u hu v hv huv
      have hxu : H.Adj x u := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      have hxu_ne : x ≠ u := H.ne_of_adj hxu
      have h2 := hH_cn x u hxu_ne
      -- The two other elements of {a, b, c} are already in N_H(x) ∩ N_H(u)
      have hab_ne : a ≠ b := H.ne_of_adj hab
      have hbc_ne : b ≠ c := H.ne_of_adj hbc
      have hca_ne : c ≠ a := H.ne_of_adj hca
      have hv_mem : v ∈ H.neighborFinset x ∩ H.neighborFinset u :=
        Finset.mem_inter.mpr ⟨hv, (mem_neighborFinset _ _ _).mpr huv⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl
      · have hsub : ({b, c} : Finset V16) ⊆ H.neighborFinset x ∩ H.neighborFinset u := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hxb, (mem_neighborFinset _ _ _).mpr hab⟩
          · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hxc, (mem_neighborFinset _ _ _).mpr hca.symm⟩
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h2, Finset.card_pair hbc_ne])
        rw [← heq] at hv_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
        rcases hv_mem with rfl | rfl <;> simp
      · have hsub : ({a, c} : Finset V16) ⊆ H.neighborFinset x ∩ H.neighborFinset u := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hxa, (mem_neighborFinset _ _ _).mpr hab.symm⟩
          · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hxc, (mem_neighborFinset _ _ _).mpr hbc⟩
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h2, Finset.card_pair hca_ne.symm])
        rw [← heq] at hv_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
        rcases hv_mem with rfl | rfl <;> simp
      · have hsub : ({a, b} : Finset V16) ⊆ H.neighborFinset x ∩ H.neighborFinset u := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hxa, (mem_neighborFinset _ _ _).mpr hca⟩
          · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hxb, (mem_neighborFinset _ _ _).mpr hbc.symm⟩
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h2, Finset.card_pair hab_ne])
        rw [← heq] at hv_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
        rcases hv_mem with rfl | rfl <;> simp
    -- Lift {a, b, c} to the 3 corresponding vertices in N_G(x.1)
    let T := (G.neighborFinset x.1).filter (fun w => proj w ∈ ({a, b, c} : Finset V16))
    have hTcard : T.card = 3 := by
      have himg : T.image proj = ({a, b, c} : Finset V16) := by
        ext z
        simp only [Finset.mem_image, T, Finset.mem_filter, mem_neighborFinset]
        constructor
        · rintro ⟨w, ⟨_, hz⟩, rfl⟩; exact hz
        · intro hz
          have hxz : H.Adj x z := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          rcases hxz with h | h
          · exact ⟨z.1, ⟨h, by rw [hproj_sub]; exact hz⟩, hproj_sub z⟩
          · exact ⟨π z.1, ⟨h, by rw [hproj_π, hproj_sub]; exact hz⟩, by rw [hproj_π, hproj_sub]⟩
      have hinj : Set.InjOn proj (T : Set (Fin 32)) := by
        intro w₁ hw₁ w₂ hw₂ hpeq
        have h1 := (mem_neighborFinset _ _ _).mp (Finset.mem_filter.mp hw₁).1
        have h2 := (mem_neighborFinset _ _ _).mp (Finset.mem_filter.mp hw₂).1
        rcases (hproj_eq_iff w₁ w₂).mp hpeq with rfl | rfl
        · rfl
        · exact absurd ⟨h2, h1⟩ (hnot_both x.1 w₂)
      rw [← Finset.card_image_of_injOn hinj, himg]
      have hab_ne : a ≠ b := H.ne_of_adj hab
      have hbc_ne : b ≠ c := H.ne_of_adj hbc
      have hca_ne : c ≠ a := H.ne_of_adj hca
      rw [Finset.card_insert_of_notMem (by simp [hab_ne, hca_ne.symm]), Finset.card_pair hbc_ne]
    -- Every w ∈ T has exactly 1 neighbor in N_G(x.1), and that neighbor is also in T!
    have hmatch : ∀ w ∈ T, (T ∩ G.neighborFinset w).card = 1 := by
      intro w hw
      have hwx : w ∈ G.neighborFinset x.1 := (Finset.mem_filter.mp hw).1
      have hw_card : (G.neighborFinset x.1 ∩ G.neighborFinset w).card = 1 := by
        have hne : x.1 ≠ w := G.ne_of_adj ((mem_neighborFinset _ _ _).mp hwx)
        rw [hπ_cn x.1 w hne]
        have hneπ : w ≠ π x.1 := fun h => hnot_adj_π x.1 (h ▸ (mem_neighborFinset _ _ _).mp hwx)
        simp [hneπ]
      have heq : T ∩ G.neighborFinset w = G.neighborFinset x.1 ∩ G.neighborFinset w := by
        ext w'
        simp only [Finset.mem_inter, T, Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨h1, ?_⟩, h2⟩
          have hadjH : H.Adj (proj w) (proj w') := by
            have hww' : G.Adj w w' := (mem_neighborFinset _ _ _).mp h2
            rcases hproj_eq w with h | h <;> rcases hproj_eq w' with h' | h'
            · exact Or.inl (by rw [h, h']; exact hww')
            · exact Or.inr (by rw [h, h', hπ_inv]; exact hww')
            · exact Or.inr (by rw [h, h']; exact (hπ_adj _ _).mp hww')
            · exact Or.inl (by rw [h, h']; exact (hπ_adj _ _).mp hww')
          have hmem_nb : proj w' ∈ H.neighborFinset x := by
            rw [mem_neighborFinset]
            have hxw' : G.Adj x.1 w' := (mem_neighborFinset _ _ _).mp h1
            rcases hproj_eq w' with h' | h'
            · exact Or.inl (by rw [h']; exact hxw')
            · exact Or.inr (by rw [h', hπ_inv]; exact hxw')
          exact hcomp_closed (proj w) (Finset.mem_filter.mp hw).2 (proj w') hmem_nb hadjH
      rw [heq, hw_card]
    -- Sum of degrees inside T is 3, which is odd — contradiction with handshaking!
    have hsum3 : ∑ w ∈ T, (T ∩ G.neighborFinset w).card = 3 := by
      calc ∑ w ∈ T, (T ∩ G.neighborFinset w).card = ∑ _w ∈ T, 1 := Finset.sum_congr rfl hmatch
        _ = 3 := by simp [hTcard]
    have hsum_even : Even (∑ w ∈ T, (T ∩ G.neighborFinset w).card) := by
      let P := (T ×ˢ T).filter (fun p : Fin 32 × Fin 32 => G.Adj p.1 p.2)
      have hP : ∑ w ∈ T, (T ∩ G.neighborFinset w).card = P.card := by
        rw [Finset.card_filter, Finset.sum_product]
        apply Finset.sum_congr rfl; intro w _
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        have : T ∩ G.neighborFinset w = T.filter (fun w' => G.Adj w w') := by
          ext w'; simp [mem_neighborFinset]
        rw [this, Finset.sum_filter]
      rw [hP]
      let P₁ := P.filter (fun p => p.1 < p.2)
      let P₂ := P.filter (fun p => p.2 < p.1)
      have hdisj : Disjoint P₁ P₂ := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hunion : P₁ ∪ P₂ = P := by
        ext p; simp only [P₁, P₂, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hp
          rcases lt_or_gt_of_ne (G.ne_of_adj (Finset.mem_filter.mp hp).2) with h | h
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr ⟨hp, h⟩
      have heq : P₁.card = P₂.card := by
        apply Finset.card_bij (fun p _ => (p.2, p.1))
        · intro p hp
          simp only [P₁, P₂, P, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
        · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro p hp; refine ⟨(p.2, p.1), ?_, by simp⟩
          simp only [P₁, P₂, P, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj, heq]
      exact ⟨P₂.card, rfl⟩
    rw [hsum3] at hsum_even
    rcases hsum_even with ⟨k, hk⟩; omega
  exact q5_srg16_parity_contradiction H (proj 0) ε hε_symm hC4_parity hH_deg hH_cn hH_no_tri_in_nbhd

private lemma upper_bound_all (q : ℕ) (hq : 1 ≤ q) (G : SimpleGraph (Fin (q ^ 2 + q + 2))) :
    (SimpleGraph.cycleGraph 4).IsContained G ∨
      (completeBipartiteGraph (Fin 1) (Fin (q ^ 2 + 1))).IsContained Gᶜ := by
  classical
  by_cases hC4 : (SimpleGraph.cycleGraph 4).IsContained G
  · exact Or.inl hC4
  · right
    by_cases hex : ∃ v : Fin (q ^ 2 + q + 2), G.degree v ≤ q
    · obtain ⟨v, hv⟩ := hex
      exact star_contained_of_degree_le G v (by omega)
    · push Not at hex
      exfalso
      rcases eq_or_lt_of_le hq with rfl | hq2
      · exact upper_bound_q1 G hC4 hex
      · have hcn := fun u v huv => commonNeighbors_le_one_of_c4_free G hC4 (u := u) (v := v) huv
        obtain ⟨hreg, htri⟩ := regular_and_triangles hq2 G hcn hex
        obtain ⟨π, hπ_ne, hπ_inv, hπ_cn⟩ := exists_involution hq2 G hcn hreg
        have hq5 := upper_bound_forces_q5 hq2 G hcn hreg htri π hπ_ne hπ_inv hπ_cn
        subst hq5
        have htri5 : ∀ v : Fin 32,
            (∑ u ∈ G.neighborFinset v, (G.neighborFinset v ∩ G.neighborFinset u).card) = 6 := by
          intro v; have := htri v; simp at this; exact this
        exact upper_bound_q5_false G hcn hreg htri5 π hπ_ne hπ_inv hπ_cn

end PrivateProof

/--
Parsons [Pa75, Theorem 1] proved that $R(C_4, S_{q^2 + 1}) = q^2 + q + 2$ when $q = 1$ or $q$ is
a prime power. The paper omits the details of the upper bound for $q = 5$.
-/
theorem erdos_552.variants.parsons_prime_power_sq_succ (q : ℕ) (hq : q = 1 ∨ IsPrimePow q) :
    SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (completeBipartiteGraph (Fin 1) (Fin (q ^ 2 + 1))) = q ^ 2 + q + 2 := by
  have hq1 : 1 ≤ q := by
    rcases hq with rfl | hpp
    · omega
    · exact hpp.one_lt.le
  exact graphRamsey_eq_of_bounds (upper_bound_all q hq1) (lower_bound_witness q hq)

end Erdos552
