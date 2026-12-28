module

public import Mathlib

@[expose] public section

open Filter Real
open scoped Topology Nat

namespace Erdos542

/-- A set `A ⊆ {1, …, n}` such that `lcm(a, b) > n` for all distinct `a, b ∈ A`. -/
def IsLcmFree (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ (A : Set ℕ).Pairwise fun a b ↦ n < Nat.lcm a b

/-- The integers `1 ≤ m ≤ n` which are not divisible by any element of `A`. -/
def uncovered (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun m ↦ ∀ a ∈ A, ¬ a ∣ m

/-! ### Part 1: Minimal `a * minFac a > n` construction -/

private def bigMinFac (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter fun a ↦ n < a * a.minFac

private def minLcmSet (n : ℕ) : Finset ℕ :=
  (bigMinFac n).filter fun a ↦ ∀ d ∈ bigMinFac n, d ∣ a → d = a

private lemma mem_bigMinFac {n a : ℕ} :
    a ∈ bigMinFac n ↔ 2 ≤ a ∧ a ≤ n ∧ n < a * a.minFac := by
  simp [bigMinFac, and_assoc]

private lemma mem_minLcmSet {n a : ℕ} :
    a ∈ minLcmSet n ↔ a ∈ bigMinFac n ∧ ∀ d ∈ bigMinFac n, d ∣ a → d = a := by
  simp [minLcmSet]

private lemma one_not_mem_minLcmSet (n : ℕ) : 1 ∉ minLcmSet n := by
  intro h
  have h2 := (mem_bigMinFac.mp (mem_minLcmSet.mp h).1).1
  omega

private lemma lcm_gt_of_minFac_le {n a b : ℕ} (ha : a ∈ minLcmSet n) (hb : b ∈ minLcmSet n)
    (hne : a ≠ b) (hmin : a.minFac ≤ b.minFac) : n < Nat.lcm a b := by
  have ha_big := (mem_minLcmSet.mp ha).1
  have hb_big := (mem_minLcmSet.mp hb).1
  have ha_pos : a ≠ 0 := by have := (mem_bigMinFac.mp ha_big).1; omega
  have hb_pos : b ≠ 0 := by have := (mem_bigMinFac.mp hb_big).1; omega
  have hndvd : ¬ b ∣ a := fun hba ↦ hne ((mem_minLcmSet.mp ha).2 b hb_big hba).symm
  have hnotle : ¬ b.factorization ≤ a.factorization := by
    intro hle
    exact hndvd ((Nat.factorization_le_iff_dvd hb_pos ha_pos).mp hle)
  rw [Finsupp.le_def] at hnotle
  push Not at hnotle
  obtain ⟨q, hq_lt⟩ := hnotle
  have hq_pos : 0 < b.factorization q := Nat.zero_lt_of_lt hq_lt
  have hq_mem : q ∈ b.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hq_pos)
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd_b : q ∣ b := Nat.dvd_of_mem_primeFactors hq_mem
  have hmin_le_q : b.minFac ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_b
  have haq_dvd_lcm : a * q ∣ Nat.lcm a b := by
    rw [← Nat.factorization_le_iff_dvd (mul_ne_zero ha_pos hq_prime.ne_zero)
      (Nat.lcm_ne_zero ha_pos hb_pos)]
    intro r
    rw [Nat.factorization_mul ha_pos hq_prime.ne_zero, Finsupp.add_apply,
      Nat.factorization_lcm ha_pos hb_pos, Finsupp.sup_apply]
    by_cases hr : r = q
    · subst hr
      rw [hq_prime.factorization_self]
      omega
    · rw [hq_prime.factorization, Finsupp.single_eq_of_ne hr, add_zero]
      exact le_sup_left
  have hlcm_pos : 0 < Nat.lcm a b := Nat.pos_of_ne_zero (Nat.lcm_ne_zero ha_pos hb_pos)
  have hle_lcm : a * q ≤ Nat.lcm a b := Nat.le_of_dvd hlcm_pos haq_dvd_lcm
  have h1 : n < a * a.minFac := (mem_bigMinFac.mp ha_big).2.2
  have h2 : a * a.minFac ≤ a * q := Nat.mul_le_mul_left a (hmin.trans hmin_le_q)
  omega

private lemma minLcmSet_isLcmFree (n : ℕ) : IsLcmFree n (minLcmSet n) := by
  refine ⟨?_, ?_⟩
  · intro a ha
    have ⟨h2, hle, _⟩ := mem_bigMinFac.mp (mem_minLcmSet.mp ha).1
    exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
  · intro a ha b hb hne
    rcases le_total a.minFac b.minFac with hle | hle
    · exact lcm_gt_of_minFac_le ha hb hne hle
    · rw [Nat.lcm_comm]
      exact lcm_gt_of_minFac_le hb ha hne.symm hle

/-! ### Part 2: Double-exponential bound on `Ω(m)` for uncovered integers -/

private def bigOmega (m : ℕ) : ℕ := m.primeFactorsList.length

private lemma uncovered_divisor_bound {n m d : ℕ} (hm : m ∈ uncovered n (minLcmSet n))
    (hd : d ∣ m) (hd2 : 2 ≤ d) : d * d.minFac ≤ n := by
  by_contra hlt
  push Not at hlt
  have hm_le : m ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
  have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hd_le : d ≤ n := (Nat.le_of_dvd hm_pos hd).trans hm_le
  have hd_mem : d ∈ bigMinFac n := mem_bigMinFac.mpr ⟨hd2, hd_le, hlt⟩
  let S := (bigMinFac n).filter (· ∣ d)
  have hS_ne : S.Nonempty := ⟨d, Finset.mem_filter.mpr ⟨hd_mem, dvd_rfl⟩⟩
  obtain ⟨a, haS, ha_min⟩ := S.exists_min_image id hS_ne
  have ha_big : a ∈ bigMinFac n := (Finset.mem_filter.mp haS).1
  have ha_dvd_d : a ∣ d := (Finset.mem_filter.mp haS).2
  have ha_pos : 0 < a := by have := (mem_bigMinFac.mp ha_big).1; omega
  have ha_mem : a ∈ minLcmSet n := by
    rw [mem_minLcmSet]
    refine ⟨ha_big, fun x hx hxa ↦ ?_⟩
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hx, hxa.trans ha_dvd_d⟩
    have hle1 : a ≤ x := ha_min x hxS
    have hle2 : x ≤ a := Nat.le_of_dvd ha_pos hxa
    omega
  exact (Finset.mem_filter.mp hm).2 a ha_mem (ha_dvd_d.trans hd)

private lemma prime_dvd_list_prod {r : ℕ} (hr : r.Prime) :
    ∀ {l : List ℕ}, r ∣ l.prod → ∃ q ∈ l, r ∣ q
  | [], h => absurd (Nat.dvd_one.mp h) hr.ne_one
  | x :: xs, h => by
    rw [List.prod_cons] at h
    rcases hr.dvd_mul.mp h with hx | hxs
    · exact ⟨x, List.mem_cons_self, hx⟩
    · obtain ⟨q, hq, hd⟩ := prime_dvd_list_prod hr hxs
      exact ⟨q, List.mem_cons_of_mem x hq, hd⟩

private lemma minFac_prod_sorted_primes :
    ∀ (l : List ℕ), (∀ p ∈ l, p.Prime) → l.SortedLE → ∀ (p : ℕ) (t : List ℕ),
      l = p :: t → l.prod.minFac = p := by
  intro l hprime hsort p t hEq
  subst hEq
  have hp : p.Prime := hprime p (by simp)
  have hp_dvd : p ∣ (p :: t).prod := by simp
  have hle : (p :: t).prod.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hp_dvd
  have hprod_ne1 : (p :: t).prod ≠ 1 := by
    intro h1
    have := Nat.eq_one_of_mul_eq_one_right h1
    exact hp.ne_one this
  have hmf_prime : (p :: t).prod.minFac.Prime := Nat.minFac_prime hprod_ne1
  have hmf_dvd : (p :: t).prod.minFac ∣ (p :: t).prod := Nat.minFac_dvd _
  obtain ⟨q, hq_mem, hmf_dvd_q⟩ := prime_dvd_list_prod hmf_prime hmf_dvd
  have hq_prime : q.Prime := hprime q hq_mem
  have hmf_eq_q : (p :: t).prod.minFac = q :=
    (hq_prime.eq_one_or_self_of_dvd _ hmf_dvd_q).resolve_left hmf_prime.ne_one
  have hp_le_q : p ≤ q := by
    rcases List.mem_cons.mp hq_mem with rfl | hqt
    · exact le_rfl
    · exact (List.pairwise_cons.mp hsort.pairwise).1 q hqt
  omega

private lemma uncovered_double_exp {n m : ℕ} {T : ℝ} (hT : 1 ≤ T)
    (hm : m ∈ uncovered n (minLcmSet n)) (hmT : (n : ℝ) ≤ (m : ℝ) * T) :
    (n : ℝ) ≤ T ^ (2 ^ bigOmega m) := by
  have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hm_ne : m ≠ 0 := by omega
  set L := m.primeFactorsList
  have hL_prime : ∀ p ∈ L, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactorsList hp
  have hL_sort : L.SortedLE := Nat.primeFactorsList_sorted m
  have hL_prod : L.prod = m := Nat.prod_primeFactorsList hm_ne
  have hprefix : ∀ k ≤ L.length, ((L.take k).prod : ℝ) ≤ T ^ (2 ^ k - 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hk_lt : k < L.length := by omega
      have htake : L.take (k + 1) = L.take k ++ [L[k]] := List.take_succ_eq_append_getElem hk_lt
      have hdrop : L.drop k = L[k] :: L.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
      have hsplit : (L.take k).prod * (L.drop k).prod = m := by
        rw [← List.prod_append, List.take_append_drop, hL_prod]
      have hdrop_dvd : (L.drop k).prod ∣ m := ⟨(L.take k).prod, by linarith⟩
      have hdrop_prime : ∀ p ∈ L.drop k, p.Prime :=
        fun p hp ↦ hL_prime p (List.mem_of_mem_drop hp)
      have hdrop_sort : (L.drop k).SortedLE :=
        List.sortedLE_iff_pairwise.mpr (hL_sort.pairwise.sublist (List.drop_sublist k L))
      have hmf : (L.drop k).prod.minFac = L[k] :=
        minFac_prod_sorted_primes (L.drop k) hdrop_prime hdrop_sort L[k] (L.drop (k + 1)) hdrop
      have hpk_prime : L[k].Prime := hL_prime L[k] (List.getElem_mem hk_lt)
      have hdrop_ge2 : 2 ≤ (L.drop k).prod := by
        rw [hdrop, List.prod_cons]
        have hpos : 1 ≤ (L.drop (k + 1)).prod := by
          apply Nat.one_le_iff_ne_zero.mpr
          intro h0
          rw [hdrop, List.prod_cons, h0, mul_zero, mul_zero] at hsplit
          exact hm_ne hsplit.symm
        have := hpk_prime.two_le
        nlinarith
      have hbound := uncovered_divisor_bound hm hdrop_dvd hdrop_ge2
      rw [hmf] at hbound
      have hdrop_pos_r : (0 : ℝ) < ((L.drop k).prod : ℝ) := by exact_mod_cast (by omega : 0 < (L.drop k).prod)
      have hpk_le : (L[k] : ℝ) ≤ ((L.take k).prod : ℝ) * T := by
        have h1 : ((L.drop k).prod : ℝ) * (L[k] : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbound
        have h2 : (n : ℝ) ≤ ((L.take k).prod : ℝ) * ((L.drop k).prod : ℝ) * T := by
          have hcast : (m : ℝ) = ((L.take k).prod : ℝ) * ((L.drop k).prod : ℝ) := by exact_mod_cast hsplit.symm
          rw [hcast] at hmT
          exact hmT
        nlinarith
      have hih : ((L.take k).prod : ℝ) ≤ T ^ (2 ^ k - 1) := ih (by omega)
      have htake_prod : ((L.take (k + 1)).prod : ℝ) = ((L.take k).prod : ℝ) * (L[k] : ℝ) := by
        rw [htake, List.prod_append, List.prod_singleton]
        push_cast
        rfl
      rw [htake_prod]
      have hP_nonneg : (0 : ℝ) ≤ ((L.take k).prod : ℝ) := Nat.cast_nonneg _
      have hT_nonneg : (0 : ℝ) ≤ T := by linarith
      calc ((L.take k).prod : ℝ) * (L[k] : ℝ)
          ≤ ((L.take k).prod : ℝ) * (((L.take k).prod : ℝ) * T) :=
            mul_le_mul_of_nonneg_left hpk_le hP_nonneg
        _ = T * ((L.take k).prod : ℝ) ^ 2 := by ring
        _ ≤ T * (T ^ (2 ^ k - 1)) ^ 2 := by
            gcongr
        _ = T ^ (1 + 2 * (2 ^ k - 1)) := by
            rw [← pow_mul, ← pow_succ']
            ring_nf
        _ = T ^ (2 ^ (k + 1) - 1) := by
            congr 1
            have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            omega
  have hfull := hprefix L.length le_rfl
  rw [List.take_length, hL_prod] at hfull
  have hT_nonneg : (0 : ℝ) ≤ T := by linarith
  calc (n : ℝ) ≤ (m : ℝ) * T := hmT
    _ ≤ T ^ (2 ^ bigOmega m - 1) * T := by
        exact mul_le_mul_of_nonneg_right hfull hT_nonneg
    _ = T ^ (2 ^ bigOmega m) := by
        rw [← pow_succ]
        congr 1
        have : 1 ≤ 2 ^ bigOmega m := Nat.one_le_two_pow
        omega

/-! ### Part 3: Mertens' first and second upper bounds (completely elementary) -/

private lemma pow_div_dvd_factorial {p n : ℕ} (hp : p.Prime) : p ^ (n / p) ∣ n ! := by
  have hsub : (Finset.Icc 1 (n / p)).image (p * ·) ⊆ Finset.Icc 1 n := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk ⊢
    refine ⟨by have := hp.two_le; nlinarith, ?_⟩
    calc p * k ≤ p * (n / p) := Nat.mul_le_mul_left p hk.2
      _ ≤ n := Nat.mul_div_le n p
  have hprod_dvd : ∏ x ∈ (Finset.Icc 1 (n / p)).image (p * ·), x ∣ ∏ x ∈ Finset.Icc 1 n, x :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hIcc_fact : ∏ x ∈ Finset.Icc 1 n, x = n ! := by
    clear hsub hprod_dvd
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]
  rw [hIcc_fact] at hprod_dvd
  have hinj : Function.Injective (fun k : ℕ ↦ p * k) := fun a b h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h
  rw [Finset.prod_image (fun a _ b _ h ↦ hinj h), Finset.prod_mul_distrib,
    Finset.prod_const, Nat.card_Icc] at hprod_dvd
  simp only [Nat.add_sub_cancel] at hprod_dvd
  exact dvd_trans (dvd_mul_right _ _) hprod_dvd

private lemma log_factorial_le (n : ℕ) : Real.log (n ! : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hle : n ! ≤ n ^ n := Nat.factorial_le_pow n
    have h1 : (n ! : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast hle
    calc Real.log (n ! : ℝ) ≤ Real.log ((n : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast Nat.factorial_pos n) h1
      _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) n

private lemma sum_log_primes_le (n : ℕ) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) ≤ Real.log 4 * (n : ℝ) := by
  have hEq : (Finset.Icc 1 n).filter Nat.Prime = Nat.primesBelow (n + 1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨_, hle⟩, hp⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨hlt, hp⟩
      exact ⟨⟨hp.one_le, by omega⟩, hp⟩
  have htheta := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) (Nat.cast_nonneg n)
  have hth_eq : Chebyshev.theta (n : ℝ) = ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    congr 1
    ext p
    simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hle, hp⟩; exact ⟨⟨hp.one_le, hle⟩, hp⟩
    · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨hle, hp⟩
  linarith

private lemma mertens_first_upper (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log (n : ℝ) + Real.log 4 := by
  let P := (Finset.Icc 1 n).filter Nat.Prime
  have hfact_prod : (∏ p ∈ P, p ^ (n / p)) ∣ n ! := by
    have hgen : ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime) → (∏ p ∈ s, p ^ (n / p)) ∣ n ! := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha_pr : a.Prime := hs a (Finset.mem_insert_self a s)
        have hs_pr : ∀ p ∈ s, p.Prime := fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime (a ^ (n / a)) (∏ p ∈ s, p ^ (n / p)) := by
          apply Nat.Coprime.prod_right
          intro p hp
          have hp_pr := hs_pr p hp
          have hne : a ≠ p := fun h ↦ ha (h ▸ hp)
          exact (ha_pr.coprime_iff_not_dvd.mpr fun h ↦ hne ((hp_pr.eq_one_or_self_of_dvd a h).resolve_left ha_pr.ne_one)).pow _ _
        exact hcop.mul_dvd_of_dvd_of_dvd (pow_div_dvd_factorial ha_pr) (ih hs_pr)
    exact hgen P (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  have hle_nat : ∏ p ∈ P, p ^ (n / p) ≤ n ! := Nat.le_of_dvd (Nat.factorial_pos n) hfact_prod
  have hprod_pos : (0 : ℝ) < (∏ p ∈ P, (p : ℝ) ^ (n / p)) := by
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos) _
  have hlog_prod : ∑ p ∈ P, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    have h1 : Real.log (∏ p ∈ P, (p : ℝ) ^ (n / p)) ≤ Real.log (n ! : ℝ) := by
      apply Real.log_le_log hprod_pos
      exact_mod_cast hle_nat
    rw [Real.log_prod (fun p hp ↦ pow_ne_zero _ (by exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero))] at h1
    simp only [Real.log_pow] at h1
    exact h1.trans (log_factorial_le n)
  have hfloor : ∀ p ∈ P, ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) ≤
      ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    intro p hp
    have hp_prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    have hdiv : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hlt : n < (n / p + 1) * p := by
        have := Nat.lt_div_mul_add (a := n) hp_prime.pos
        linarith
      have hlt' : (n : ℝ) < (((n / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hlt
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      linarith
    exact mul_le_mul_of_nonneg_right hdiv hlog_nonneg
  have hsum_lower : (n : ℝ) * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) -
      (∑ p ∈ P, Real.log (p : ℝ)) ≤ ∑ p ∈ P, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    have := Finset.sum_le_sum hfloor
    have hrw : ∑ p ∈ P, ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) =
        (n : ℝ) * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) - ∑ p ∈ P, Real.log (p : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    linarith
  have htheta := sum_log_primes_le n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  nlinarith

private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have h1 : (4 : ℝ) ≤ Real.exp 2 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := by nlinarith
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h1
    _ = 2 := Real.log_exp 2

private lemma sum_inv_prime_le (n : ℕ) (hn : 3 ≤ n) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (n : ℝ)) + 10 := by
  let a : ℕ → ℝ := fun k ↦ if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0
  let M : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc 1 k, a j
  have hM_eq : ∀ k, M k = ∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    intro k
    simp [M, a, Finset.sum_filter]
  have hM_bound : ∀ k, 1 ≤ k → M k ≤ Real.log (k : ℝ) + 2 := by
    intro k hk
    rw [hM_eq]
    linarith [mertens_first_upper k hk, log_four_le_two]
  have hsum_eq : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ k ∈ Finset.Icc 2 n, a k / Real.log (k : ℝ) := by
    have hfilt : (Finset.Icc 1 n).filter Nat.Prime = (Finset.Icc 2 n).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨⟨hp.two_le, hle⟩, hp⟩
      · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨⟨hp.one_le, hle⟩, hp⟩
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    by_cases hkp : k.Prime
    · simp only [a, hkp, ↓reduceIte]
      have hlog_ne : Real.log (k : ℝ) ≠ 0 := by
        apply ne_of_gt
        exact Real.log_pos (by exact_mod_cast hkp.one_lt)
      field_simp [hlog_ne]
    · simp [a, hkp]
  -- Discrete summation by parts on k ∈ [2, n]
  have habp : ∀ N, 2 ≤ N → ∑ k ∈ Finset.Icc 2 N, a k / Real.log (k : ℝ) =
      M N / Real.log (N : ℝ) +
        ∑ k ∈ Finset.Ico 2 N, M k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    intro N hN
    induction N with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hN with h2 | hgt
      · have hm : m = 1 := by omega
        subst hm
        simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]
        have hM2 : M 2 = a 2 := by
          simp only [M, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
          simp [a]
        rw [hM2]
      · have hm2 : 2 ≤ m := by omega
        rw [Finset.sum_Icc_succ_top (by omega), ih hm2, Finset.sum_Ico_succ_top hm2]
        have hM_step : M (m + 1) = M m + a (m + 1) := by
          simp only [M, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        rw [hM_step]
        ring
  rw [hsum_eq, habp n (by omega)]
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1 : M n / Real.log (n : ℝ) ≤ 1 + 2 / Real.log (n : ℝ) := by
    have hMn := hM_bound n (by omega)
    rw [div_le_iff₀ hlogn_pos]
    have : (1 + 2 / Real.log (n : ℝ)) * Real.log (n : ℝ) = Real.log (n : ℝ) + 2 := by
      field_simp [ne_of_gt hlogn_pos]
    linarith
  have h2 : ∑ k ∈ Finset.Ico 2 n, M k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      ∑ k ∈ Finset.Ico 2 n, (Real.log (k : ℝ) + 2) *
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hlk1 : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast (by omega : k ≤ k + 1))
    have hdiff : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hlk hlk1
    exact mul_le_mul_of_nonneg_right (hM_bound k (by omega)) hdiff
  -- Split off k = 2 and telescope k ∈ [3, n)
  have hsplit : ∑ k ∈ Finset.Ico 2 n, (Real.log (k : ℝ) + 2) *
      (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
      (∑ k ∈ Finset.Ico 2 n, Real.log (k : ℝ) *
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) +
      2 * (∑ k ∈ Finset.Ico 2 n, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have htele2 : ∑ k ∈ Finset.Ico 2 n, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
      1 / Real.log (2 : ℝ) - 1 / Real.log (n : ℝ) := by
    have hsub := Finset.sum_Ico_sub (fun k : ℕ ↦ -(1 / Real.log (k : ℝ))) (by omega : 2 ≤ n)
    have hsimp : ∑ k ∈ Finset.Ico 2 n, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Ico 2 n, (-(1 / Real.log ((k + 1 : ℕ) : ℝ)) - -(1 / Real.log (k : ℝ))) := by
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsimp, hsub]
    push_cast; ring
  have hlog3_gt1 : 1 < Real.log (3 : ℝ) := by
    have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) h3
  have hterm_log : ∀ k ∈ Finset.Ico 3 n,
      Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hlk : 0 < Real.log (k : ℝ) := by
      have : Real.log 3 ≤ Real.log (k : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hk.1)
      linarith
    have hlk1 : 0 < Real.log ((k + 1 : ℕ) : ℝ) := by
      have : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast (by omega : k ≤ k + 1))
      linarith
    have hratio_pos : 0 < Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := div_pos hlk hlk1
    have hstep : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
        1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
      field_simp [ne_of_gt hlk, ne_of_gt hlk1]
    rw [hstep, ← Real.log_div (ne_of_gt hlk1) (ne_of_gt hlk)]
    have hexp := Real.log_le_sub_one_of_pos hratio_pos
    rw [Real.log_div (ne_of_gt hlk) (ne_of_gt hlk1)] at hexp
    have hdiv_inv : Real.log (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ)) =
        Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) :=
      Real.log_div (ne_of_gt hlk1) (ne_of_gt hlk)
    linarith
  have hsum1 : ∑ k ∈ Finset.Ico 2 n, Real.log (k : ℝ) *
      (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      1 + (Real.log (Real.log (n : ℝ)) - Real.log (Real.log (3 : ℝ))) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < n)]
    have hk2 : Real.log (2 : ℝ) * (1 / Real.log (2 : ℝ) - 1 / Real.log ((2 + 1 : ℕ) : ℝ)) ≤ 1 := by
      have h3pos : 0 < Real.log ((2 + 1 : ℕ) : ℝ) := by norm_num; linarith
      have : Real.log (2 : ℝ) * (1 / Real.log (2 : ℝ) - 1 / Real.log ((2 + 1 : ℕ) : ℝ)) =
          1 - Real.log (2 : ℝ) / Real.log ((2 + 1 : ℕ) : ℝ) := by
        field_simp [ne_of_gt hlog2_pos, ne_of_gt h3pos]
      rw [this]
      have : 0 ≤ Real.log (2 : ℝ) / Real.log ((2 + 1 : ℕ) : ℝ) := div_nonneg (le_of_lt hlog2_pos) (le_of_lt h3pos)
      linarith
    have hrest : ∑ k ∈ Finset.Ico 3 n, Real.log (k : ℝ) *
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        Real.log (Real.log (n : ℝ)) - Real.log (Real.log (3 : ℝ)) := by
      calc ∑ k ∈ Finset.Ico 3 n, Real.log (k : ℝ) *
            (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))
          ≤ ∑ k ∈ Finset.Ico 3 n, (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) :=
            Finset.sum_le_sum hterm_log
        _ = Real.log (Real.log (n : ℝ)) - Real.log (Real.log (3 : ℝ)) := by
            simpa using Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (Real.log (k : ℝ))) hn
    linarith
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    linarith
  have hinv_log2 : 2 / Real.log 2 ≤ 4 := by
    rw [div_le_iff₀ hlog2_pos]
    linarith
  have hll3_nonneg : 0 ≤ Real.log (Real.log 3) := Real.log_nonneg (le_of_lt hlog3_gt1)
  have h2div : 2 * (1 / Real.log (2 : ℝ)) = 2 / Real.log (2 : ℝ) := by ring
  have h2divn : 2 * (1 / Real.log (n : ℝ)) = 2 / Real.log (n : ℝ) := by ring
  linarith

/-! ### Part 4: Euler product bound on `∑_{d ≤ n} (3/2)^{Ω(d)} / d` -/

private lemma bigOmega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  simp only [bigOmega]
  have := Nat.perm_primeFactorsList_mul ha hb
  rw [this.length_eq, List.length_append]

private lemma bigOmega_prime_pow {p k : ℕ} (hp : p.Prime) : bigOmega (p ^ k) = k := by
  induction k with
  | zero => simp [bigOmega]
  | succ k ih =>
    rw [pow_succ, bigOmega_mul (pow_ne_zero k hp.ne_zero) hp.ne_zero, ih]
    simp [bigOmega, Nat.primeFactorsList_prime hp]

private lemma bigOmega_eq_sum_factorization {d : ℕ} (hd : d ≠ 0) :
    bigOmega d = ∑ p ∈ d.primeFactors, d.factorization p := by
  have hprod : d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
    rw [← Nat.support_factorization]
    exact (Nat.prod_factorization_pow_eq_self hd).symm
  have hgen : ∀ (s : Finset ℕ) (f : ℕ → ℕ), (∀ p ∈ s, p.Prime) →
      bigOmega (∏ p ∈ s, p ^ f p) = ∑ p ∈ s, f p := by
    intro s f hpr
    classical
    induction s using Finset.induction_on with
    | empty => simp [bigOmega]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a s)
      have hs_pr : ∀ p ∈ s, p.Prime := fun p hp ↦ hpr p (Finset.mem_insert_of_mem hp)
      have hprod_ne : (∏ p ∈ s, p ^ f p) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hs_pr p hp).ne_zero
      rw [bigOmega_mul (pow_ne_zero _ ha_pr.ne_zero) hprod_ne, bigOmega_prime_pow ha_pr, ih hs_pr]
  conv_lhs => rw [hprod]
  exact hgen d.primeFactors d.factorization (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih hfs hfgs) (Finset.prod_nonneg hfs) (hfa.trans hfga)

private lemma sum_div_pow_bigOmega_le_euler (n : ℕ) (_hn : 1 ≤ n) :
    ∑ d ∈ Finset.Icc 1 n, ((3 / 2 : ℝ) ^ bigOmega d) / (d : ℝ) ≤
      ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 - (3 / 2 : ℝ) / (p : ℝ))⁻¹ := by
  let P := (Finset.Icc 1 n).filter Nat.Prime
  have hgeom : ∀ p ∈ P, ∑ k ∈ Finset.range (n + 1), ((3 / 2 : ℝ) / (p : ℝ)) ^ k ≤
      (1 - (3 / 2 : ℝ) / (p : ℝ))⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have hr_nonneg : 0 ≤ (3 / 2 : ℝ) / (p : ℝ) := by positivity
    have hr_lt1 : (3 / 2 : ℝ) / (p : ℝ) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    rw [geom_sum_eq (ne_of_lt hr_lt1), inv_eq_one_div]
    have hden_pos : 0 < 1 - (3 / 2 : ℝ) / (p : ℝ) := by linarith
    have hnum_le : 1 - ((3 / 2 : ℝ) / (p : ℝ)) ^ (n + 1) ≤ 1 := by
      have : 0 ≤ ((3 / 2 : ℝ) / (p : ℝ)) ^ (n + 1) := pow_nonneg hr_nonneg _
      linarith
    have hEq : (((3 / 2 : ℝ) / (p : ℝ)) ^ (n + 1) - 1) / ((3 / 2 : ℝ) / (p : ℝ) - 1) =
        (1 - ((3 / 2 : ℝ) / (p : ℝ)) ^ (n + 1)) / (1 - (3 / 2 : ℝ) / (p : ℝ)) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [hEq]
    exact div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
  have hprod_le : ∏ p ∈ P, (∑ k ∈ Finset.range (n + 1), ((3 / 2 : ℝ) / (p : ℝ)) ^ k) ≤
      ∏ p ∈ P, (1 - (3 / 2 : ℝ) / (p : ℝ))⁻¹ := by
    apply prod_le_prod_of_nonneg
    · intro p _
      exact Finset.sum_nonneg fun k _ ↦ by positivity
    · exact hgeom
  -- Expand the finite product and inject Icc 1 n via factorization
  have hprod_expand : ∏ p ∈ P, (∑ k ∈ Finset.range (n + 1), ((3 / 2 : ℝ) / (p : ℝ)) ^ k) =
      ∑ f ∈ Fintype.piFinset (fun _ : P ↦ Finset.range (n + 1)),
        ∏ p : P, ((3 / 2 : ℝ) / (p.1 : ℝ)) ^ (f p) := by
    rw [← Finset.prod_coe_sort P (fun p ↦ ∑ k ∈ Finset.range (n + 1), ((3 / 2 : ℝ) / (p : ℝ)) ^ k)]
    exact Finset.prod_univ_sum (t := fun _ : P ↦ Finset.range (n + 1))
      (f := fun (p : P) (k : ℕ) ↦ ((3 / 2 : ℝ) / (p.1 : ℝ)) ^ k)
  rw [hprod_expand] at hprod_le
  -- Map each d ∈ Icc 1 n to f_d : P → ℕ given by p ↦ d.factorization p
  let enc : ℕ → (∀ _ : P, ℕ) := fun d p ↦ d.factorization p.1
  have henc_mem : ∀ d ∈ Finset.Icc 1 n, enc d ∈ Fintype.piFinset (fun _ : P ↦ Finset.range (n + 1)) := by
    intro d hd
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_range]
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hd_le : d ≤ n := (Finset.mem_Icc.mp hd).2
    have hp2 : 2 ≤ p.1 := (Finset.mem_filter.mp p.2).2.two_le
    have hpow_le : 2 ^ d.factorization p.1 ≤ d := by
      calc 2 ^ d.factorization p.1 ≤ p.1 ^ d.factorization p.1 := Nat.pow_le_pow_left hp2 _
        _ ≤ d := Nat.le_of_dvd hd_pos (Nat.ordProj_dvd d p.1)
    have hlt_pow : d.factorization p.1 < 2 ^ d.factorization p.1 := Nat.lt_two_pow_self
    dsimp only [enc]
    omega
  have henc_inj : Set.InjOn enc (Finset.Icc 1 n : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ hEq
    have h1_ne : d₁ ≠ 0 := by have := (Finset.mem_Icc.mp hd₁).1; omega
    have h2_ne : d₂ ≠ 0 := by have := (Finset.mem_Icc.mp hd₂).1; omega
    have h1_le : d₁ ≤ n := (Finset.mem_Icc.mp hd₁).2
    have h2_le : d₂ ≤ n := (Finset.mem_Icc.mp hd₂).2
    apply Nat.eq_of_factorization_eq h1_ne h2_ne
    intro q
    by_cases hqP : q ∈ P
    · exact congrFun hEq ⟨q, hqP⟩
    · have hq1 : d₁.factorization q = 0 := by
        by_contra hne
        have hqp : q ∈ d₁.primeFactors := Finsupp.mem_support_iff.mpr hne
        have hq_le : q ≤ n := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hqp)).trans h1_le
        have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqp
        exact hqP (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.one_le, hq_le⟩, hq_pr⟩)
      have hq2 : d₂.factorization q = 0 := by
        by_contra hne
        have hqp : q ∈ d₂.primeFactors := Finsupp.mem_support_iff.mpr hne
        have hq_le : q ≤ n := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hqp)).trans h2_le
        have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqp
        exact hqP (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.one_le, hq_le⟩, hq_pr⟩)
      rw [hq1, hq2]
  have hterm_eq : ∀ d ∈ Finset.Icc 1 n,
      ((3 / 2 : ℝ) ^ bigOmega d) / (d : ℝ) =
        ∏ p : P, ((3 / 2 : ℝ) / (p.1 : ℝ)) ^ (enc d p) := by
    intro d hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hd_ne : d ≠ 0 := by omega
    have hd_le : d ≤ n := (Finset.mem_Icc.mp hd).2
    have hpf_sub : d.primeFactors ⊆ P := by
      intro q hq
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      have hq_le := (Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_primeFactors hq)).trans hd_le
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.one_le, hq_le⟩, hq_pr⟩
    have hprod_d : (d : ℝ) = ∏ p ∈ P, (p : ℝ) ^ (d.factorization p) := by
      have hnat : d = ∏ p ∈ P, p ^ (d.factorization p) := by
        rw [← Finset.prod_subset hpf_sub]
        · rw [← Nat.support_factorization]
          exact (Nat.prod_factorization_pow_eq_self hd_ne).symm
        · intro q _ hq
          have : d.factorization q = 0 := by
            rw [← Finsupp.notMem_support_iff]
            exact hq
          simp [this]
      exact_mod_cast hnat
    have hsum_om : bigOmega d = ∑ p ∈ P, d.factorization p := by
      rw [bigOmega_eq_sum_factorization hd_ne]
      rw [← Finset.sum_subset hpf_sub]
      intro q _ hq
      rw [← Finsupp.notMem_support_iff]
      exact hq
    rw [hsum_om, hprod_d]
    have hpow_sum : (3 / 2 : ℝ) ^ (∑ p ∈ P, d.factorization p) =
        ∏ p ∈ P, (3 / 2 : ℝ) ^ (d.factorization p) := by
      rw [Finset.prod_pow_eq_pow_sum]
    rw [hpow_sum, ← Finset.prod_div_distrib, ← Finset.prod_attach P]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp only [enc, div_pow]
  have hsum_le : ∑ d ∈ Finset.Icc 1 n, ((3 / 2 : ℝ) ^ bigOmega d) / (d : ℝ) ≤
      ∑ f ∈ Fintype.piFinset (fun _ : P ↦ Finset.range (n + 1)),
        ∏ p : P, ((3 / 2 : ℝ) / (p.1 : ℝ)) ^ (f p) := by
    calc ∑ d ∈ Finset.Icc 1 n, ((3 / 2 : ℝ) ^ bigOmega d) / (d : ℝ)
        = ∑ d ∈ Finset.Icc 1 n, ∏ p : P, ((3 / 2 : ℝ) / (p.1 : ℝ)) ^ (enc d p) :=
          Finset.sum_congr rfl hterm_eq
      _ = ∑ f ∈ (Finset.Icc 1 n).image enc, ∏ p : P, ((3 / 2 : ℝ) / (p.1 : ℝ)) ^ (f p) := by
          rw [Finset.sum_image (fun a ha b hb h ↦ henc_inj ha hb h)]
      _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : P ↦ Finset.range (n + 1)),
            ∏ p : P, ((3 / 2 : ℝ) / (p.1 : ℝ)) ^ (f p) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro f hf
            rcases Finset.mem_image.mp hf with ⟨d, hd, rfl⟩
            exact henc_mem d hd
          · intro f _ _
            exact Finset.prod_nonneg fun p _ ↦ by positivity
  exact hsum_le.trans hprod_le

private lemma euler_prod_le (n : ℕ) (hn : 3 ≤ n) :
    ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 - (3 / 2 : ℝ) / (p : ℝ))⁻¹ ≤
      Real.exp 20 * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) := by
  let P := (Finset.Icc 1 n).filter Nat.Prime
  have h2_mem : 2 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two⟩
  have hsplit : ∏ p ∈ P, (1 - (3 / 2 : ℝ) / (p : ℝ))⁻¹ =
      (1 - (3 / 2 : ℝ) / 2)⁻¹ * ∏ p ∈ P.erase 2, (1 - (3 / 2 : ℝ) / (p : ℝ))⁻¹ := by
    rw [← Finset.mul_prod_erase P _ h2_mem]
    norm_num
  rw [hsplit]
  have h2_val : (1 - (3 / 2 : ℝ) / 2)⁻¹ = 4 := by norm_num
  rw [h2_val]
  -- For p ≥ 3, let t = (3/2)/p ≤ 1/2. Then (1 - t)⁻¹ ≤ exp(t + 2 * t^2).
  have hterm : ∀ p ∈ P.erase 2, (1 - (3 / 2 : ℝ) / (p : ℝ))⁻¹ ≤
      Real.exp ((3 / 2 : ℝ) / (p : ℝ) + 2 * ((3 / 2 : ℝ) / (p : ℝ)) ^ 2) := by
    intro p hp
    have hp_prime := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
    have hp_ne2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
    set t := (3 / 2 : ℝ) / (p : ℝ)
    have ht0 : 0 ≤ t := by positivity
    have ht_half : t ≤ 1 / 2 := by
      have hp3' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      rw [show t = (3 / 2 : ℝ) / (p : ℝ) from rfl, div_le_iff₀ (by linarith)]
      linarith
    have h1mt : 0 < 1 - t := by linarith
    rw [inv_le_iff_one_le_mul₀' h1mt]
    have hexp_ge : 1 + (t + 2 * t ^ 2) ≤ Real.exp (t + 2 * t ^ 2) := by
      linarith [Real.add_one_le_exp (t + 2 * t ^ 2)]
    have hpoly : 1 ≤ (1 - t) * (1 + (t + 2 * t ^ 2)) := by
      have : (1 - t) * (1 + (t + 2 * t ^ 2)) = 1 + t ^ 2 * (1 - 2 * t) := by ring
      nlinarith
    calc (1 : ℝ) ≤ (1 - t) * (1 + (t + 2 * t ^ 2)) := hpoly
      _ ≤ (1 - t) * Real.exp (t + 2 * t ^ 2) := mul_le_mul_of_nonneg_left hexp_ge (le_of_lt h1mt)
  have hprod_exp : ∏ p ∈ P.erase 2, (1 - (3 / 2 : ℝ) / (p : ℝ))⁻¹ ≤
      Real.exp (∑ p ∈ P.erase 2, ((3 / 2 : ℝ) / (p : ℝ) + 2 * ((3 / 2 : ℝ) / (p : ℝ)) ^ 2)) := by
    rw [Real.exp_sum]
    apply prod_le_prod_of_nonneg
    · intro p hp
      have hp_prime := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have : 0 < 1 - (3 / 2 : ℝ) / (p : ℝ) := by
        rw [sub_pos, div_lt_one (by linarith)]; linarith
      exact le_of_lt (inv_pos.mpr this)
    · exact hterm
  have hsum_sq : ∑ p ∈ P.erase 2, 2 * ((3 / 2 : ℝ) / (p : ℝ)) ^ 2 ≤ 3 := by
    have hsub : P.erase 2 ⊆ Finset.Icc 3 n := by
      intro p hp
      have hne := Finset.ne_of_mem_erase hp
      have hmem := Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)
      have h2 := hmem.2.two_le
      exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hmem.1).2⟩
    have h1 : ∑ p ∈ P.erase 2, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ ∑ k ∈ Finset.Icc 3 n, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
      calc ∑ p ∈ P.erase 2, (1 : ℝ) / ((p : ℝ) ^ 2)
          ≤ ∑ k ∈ Finset.Icc 3 n, (1 : ℝ) / ((k : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
        _ ≤ ∑ k ∈ Finset.Icc 3 n, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
            apply Finset.sum_le_sum
            intro k hk
            have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    have htele : ∑ k ∈ Finset.Icc 3 n, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 / 2 - 1 / (n : ℝ) := by
      have hterm_eq : ∀ k ∈ Finset.Icc 3 n,
          (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
        intro k hk
        have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        field_simp [show (k : ℝ) ≠ 0 by linarith, show (k : ℝ) - 1 ≠ 0 by linarith]
        ring
      rw [Finset.sum_congr rfl hterm_eq]
      have hIcc : Finset.Icc 3 n = Finset.Ico 3 (n + 1) := rfl
      rw [hIcc]
      have := Finset.sum_Ico_sub (fun k : ℕ ↦ -(1 : ℝ) / ((k : ℝ) - 1)) (by omega : 3 ≤ n + 1)
      have hsimp : ∑ k ∈ Finset.Ico 3 (n + 1), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
          ∑ k ∈ Finset.Ico 3 (n + 1), (-(1 : ℝ) / (((k + 1 : ℕ) : ℝ) - 1) - -(1 : ℝ) / ((k : ℝ) - 1)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast; ring
      rw [hsimp, this]
      push_cast; ring
    have hsq_eq : ∑ p ∈ P.erase 2, 2 * ((3 / 2 : ℝ) / (p : ℝ)) ^ 2 =
        (9 / 2 : ℝ) * ∑ p ∈ P.erase 2, (1 : ℝ) / ((p : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsq_eq]
    have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    nlinarith
  have hsum_inv : ∑ p ∈ P.erase 2, (3 / 2 : ℝ) / (p : ℝ) ≤ (3 / 2 : ℝ) * (Real.log (Real.log (n : ℝ)) + 10) := by
    have hle1 : ∑ p ∈ P.erase 2, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ P, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 2 P) (fun _ _ _ ↦ by positivity)
    have hle2 := sum_inv_prime_le n hn
    have hrew : ∑ p ∈ P.erase 2, (3 / 2 : ℝ) / (p : ℝ) = (3 / 2 : ℝ) * ∑ p ∈ P.erase 2, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hrew]
    linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := by nlinarith
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  calc 4 * ∏ p ∈ P.erase 2, (1 - (3 / 2 : ℝ) / (p : ℝ))⁻¹
      ≤ Real.exp 2 * Real.exp (∑ p ∈ P.erase 2, ((3 / 2 : ℝ) / (p : ℝ) + 2 * ((3 / 2 : ℝ) / (p : ℝ)) ^ 2)) := by
        apply mul_le_mul h4_le hprod_exp
        · exact Finset.prod_nonneg fun p hp ↦ by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2.two_le
            have : 0 < 1 - (3 / 2 : ℝ) / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
            exact le_of_lt (inv_pos.mpr this)
        · exact le_of_lt (Real.exp_pos 2)
    _ = Real.exp (2 + ∑ p ∈ P.erase 2, ((3 / 2 : ℝ) / (p : ℝ) + 2 * ((3 / 2 : ℝ) / (p : ℝ)) ^ 2)) := by
        rw [← Real.exp_add]
    _ ≤ Real.exp (20 + (3 / 2 : ℝ) * Real.log (Real.log (n : ℝ))) := by
        apply Real.exp_le_exp.mpr
        rw [Finset.sum_add_distrib]
        linarith
    _ = Real.exp 20 * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) := by
        rw [Real.exp_add, Real.rpow_def_of_pos hlogn_pos, mul_comm (3 / 2 : ℝ)]

/-! ### Part 5: Halberstam–Richert bound on `∑_{m ≤ n} (3/2)^{Ω(m)}` -/

private lemma sum_prime_powers_weighted_le (x : ℕ) (hx : 1 ≤ x) :
    ∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime,
      ∑ k ∈ Finset.Icc 1 (Nat.log p x), (3 / 2 : ℝ) ^ k * Real.log (p : ℝ) ≤ 15 * (x : ℝ) := by
  let P := (Finset.Icc 1 x).filter Nat.Prime
  -- Bound each prime p separately:
  -- k = 1: (3/2) * log p, sum ≤ (3/2) * log 4 * x ≤ 3 * x
  -- k = 2 (when p^2 ≤ x): (9/4) * log p, sum ≤ (9/4) * log 4 * √x ≤ 5 * x
  -- k ≥ 3: for p = 2, sum ≤ 3 * x; for p ≥ 3, sum ≤ (27/4) * x / p^2, total ≤ 4 * x.
  have h1 : ∀ p ∈ P,
      ∑ k ∈ Finset.Icc 1 (Nat.log p x), (3 / 2 : ℝ) ^ k * Real.log (p : ℝ) ≤
        (3 / 2 : ℝ) * Real.log (p : ℝ) +
        (if p ^ 2 ≤ x then (9 / 4 : ℝ) * Real.log (p : ℝ) else 0) +
        (if p = 2 then 3 * (x : ℝ) else (27 / 4 : ℝ) * (x : ℝ) / ((p : ℝ) ^ 2)) := by
    intro p hp
    have hp_prime := (Finset.mem_filter.mp hp).2
    have hp_le : p ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hlog_pos : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    set L := Nat.log p x
    have hL1 : 1 ≤ L := Nat.le_log_of_pow_le hp_prime.one_lt (by simpa using hp_le)
    have hge3 : ∑ k ∈ Finset.Icc 3 L, (3 / 2 : ℝ) ^ k * Real.log (p : ℝ) ≤
        if p = 2 then 3 * (x : ℝ) else (27 / 4 : ℝ) * (x : ℝ) / ((p : ℝ) ^ 2) := by
      by_cases hp2 : p = 2
      · subst hp2
        simp only [↓reduceIte]
        have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by
          have : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
          linarith
        have hsum_le : ∑ k ∈ Finset.Icc 3 L, (3 / 2 : ℝ) ^ k ≤ 3 * (3 / 2 : ℝ) ^ L := by
          have hsub : Finset.Icc 3 L ⊆ Finset.range (L + 1) := by
            intro k hk; rw [Finset.mem_range]; rw [Finset.mem_Icc] at hk; omega
          calc ∑ k ∈ Finset.Icc 3 L, (3 / 2 : ℝ) ^ k
              ≤ ∑ k ∈ Finset.range (L + 1), (3 / 2 : ℝ) ^ k :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
            _ = ((3 / 2 : ℝ) ^ (L + 1) - 1) / ((3 / 2 : ℝ) - 1) :=
                geom_sum_eq (by norm_num : (3 / 2 : ℝ) ≠ 1) (L + 1)
            _ ≤ 3 * (3 / 2 : ℝ) ^ L := by
                have hden : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
                rw [hden, pow_succ]
                linarith
        have hpow_le : (3 / 2 : ℝ) ^ L ≤ (x : ℝ) := by
          have h2L : (2 : ℕ) ^ L ≤ x := Nat.pow_log_le_self 2 (by omega)
          calc (3 / 2 : ℝ) ^ L ≤ (2 : ℝ) ^ L := by gcongr; norm_num
            _ ≤ (x : ℝ) := by exact_mod_cast h2L
        calc ∑ k ∈ Finset.Icc 3 L, (3 / 2 : ℝ) ^ k * Real.log (2 : ℝ)
            = (∑ k ∈ Finset.Icc 3 L, (3 / 2 : ℝ) ^ k) * Real.log (2 : ℝ) := by rw [Finset.sum_mul]
          _ ≤ (3 * (3 / 2 : ℝ) ^ L) * 1 := by
              apply mul_le_mul hsum_le hlog2_le1 (by positivity) (by positivity)
          _ ≤ 3 * (x : ℝ) := by linarith
      · simp only [hp2, ↓reduceIte]
        have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
        have hp3_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hterm : ∀ k ∈ Finset.Icc 3 L,
            (3 / 2 : ℝ) ^ k * Real.log (p : ℝ) ≤
              (x : ℝ) * (p : ℝ) * ((3 / 2 : ℝ) / (p : ℝ)) ^ k := by
          intro k hk
          rw [Finset.mem_Icc] at hk
          have hpk_le : (p : ℝ) ^ k ≤ (x : ℝ) := by
            have h1 : p ^ k ≤ p ^ L := Nat.pow_le_pow_right hp_prime.pos hk.2
            have h2 : p ^ L ≤ x := Nat.pow_log_le_self p (by omega)
            exact_mod_cast h1.trans h2
          have hlog_le : Real.log (p : ℝ) ≤ (p : ℝ) := by
            linarith [Real.log_le_sub_one_of_pos hp_pos]
          calc (3 / 2 : ℝ) ^ k * Real.log (p : ℝ)
              ≤ (3 / 2 : ℝ) ^ k * (p : ℝ) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
            _ = (p : ℝ) ^ k * (p : ℝ) * ((3 / 2 : ℝ) / (p : ℝ)) ^ k := by
                have hdiv : ((3 / 2 : ℝ) / (p : ℝ)) ^ k = (3 / 2 : ℝ) ^ k / (p : ℝ) ^ k := div_pow _ _ _
                rw [hdiv]
                have hpk_ne : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hp_pos)
                field_simp [hpk_ne]
            _ ≤ (x : ℝ) * (p : ℝ) * ((3 / 2 : ℝ) / (p : ℝ)) ^ k := by
                gcongr
        have hr_le : (3 / 2 : ℝ) / (p : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hp_pos]; linarith
        have hgeom3 : ∑ k ∈ Finset.Icc 3 L, ((3 / 2 : ℝ) / (p : ℝ)) ^ k ≤
            2 * ((3 / 2 : ℝ) / (p : ℝ)) ^ 3 := by
          rcases lt_or_ge L 3 with hL3 | hL3
          · have : Finset.Icc 3 L = ∅ := Finset.Icc_eq_empty (by omega)
            rw [this, Finset.sum_empty]; positivity
          · set r := (3 / 2 : ℝ) / (p : ℝ)
            have hr0 : 0 ≤ r := by positivity
            have hr_lt1 : r < 1 := by linarith
            have hshift : ∑ k ∈ Finset.Icc 3 L, r ^ k =
                r ^ 3 * ∑ j ∈ Finset.range (L - 2), r ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun k _ ↦ k - 3) ?_ ?_ ?_ ?_
              · intro k hk; rw [Finset.mem_range]; rw [Finset.mem_Icc] at hk; omega
              · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
              · intro j hj; rw [Finset.mem_range] at hj
                exact ⟨j + 3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro k hk; rw [Finset.mem_Icc] at hk
                rw [← pow_add, show 3 + (k - 3) = k by omega]
            rw [hshift, geom_sum_eq (ne_of_lt hr_lt1)]
            have h1 : (r ^ (L - 2) - 1) / (r - 1) = (1 - r ^ (L - 2)) / (1 - r) := by
              rw [← neg_div_neg_eq]; ring_nf
            rw [h1]
            have h2 : (1 - r ^ (L - 2)) / (1 - r) ≤ 2 := by
              rw [div_le_iff₀ (by linarith)]
              have : 0 ≤ r ^ (L - 2) := pow_nonneg hr0 _
              linarith
            calc r ^ 3 * ((1 - r ^ (L - 2)) / (1 - r)) ≤ r ^ 3 * 2 :=
                  mul_le_mul_of_nonneg_left h2 (pow_nonneg hr0 3)
              _ = 2 * r ^ 3 := by ring
        calc ∑ k ∈ Finset.Icc 3 L, (3 / 2 : ℝ) ^ k * Real.log (p : ℝ)
            ≤ ∑ k ∈ Finset.Icc 3 L, (x : ℝ) * (p : ℝ) * ((3 / 2 : ℝ) / (p : ℝ)) ^ k :=
              Finset.sum_le_sum hterm
          _ = (x : ℝ) * (p : ℝ) * ∑ k ∈ Finset.Icc 3 L, ((3 / 2 : ℝ) / (p : ℝ)) ^ k := by
              rw [← Finset.mul_sum]
          _ ≤ (x : ℝ) * (p : ℝ) * (2 * ((3 / 2 : ℝ) / (p : ℝ)) ^ 3) := by
              apply mul_le_mul_of_nonneg_left hgeom3 (by positivity)
          _ = (27 / 4 : ℝ) * (x : ℝ) / ((p : ℝ) ^ 2) := by
              rw [div_pow]; field_simp [ne_of_gt hp_pos]; ring
    -- Split Icc 1 L into k = 1, k = 2 (if L ≥ 2), and Icc 3 L
    by_cases hL2 : 2 ≤ L
    · have hp2_le : p ^ 2 ≤ x :=
        (Nat.pow_le_pow_right hp_prime.pos hL2).trans (Nat.pow_log_le_self p (by omega))
      simp only [hp2_le, ↓reduceIte]
      have hsplit : Finset.Icc 1 L = insert 1 (insert 2 (Finset.Icc 3 L)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      norm_num
      linarith
    · have hL_eq1 : L = 1 := by omega
      rw [hL_eq1]
      simp only [Finset.Icc_self, Finset.sum_singleton, pow_one]
      have hnonneg1 : 0 ≤ if p ^ 2 ≤ x then (9 / 4 : ℝ) * Real.log (p : ℝ) else 0 := by
        split_ifs <;> positivity
      have hnonneg2 : 0 ≤ if p = 2 then 3 * (x : ℝ) else (27 / 4 : ℝ) * (x : ℝ) / ((p : ℝ) ^ 2) := by
        split_ifs <;> positivity
      linarith
  have hsum := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  -- Bound the 3 sums:
  have hs1 : ∑ p ∈ P, (3 / 2 : ℝ) * Real.log (p : ℝ) ≤ 3 * (x : ℝ) := by
    rw [← Finset.mul_sum]
    have := sum_log_primes_le x
    have := log_four_le_two
    nlinarith
  have hs2 : ∑ p ∈ P, (if p ^ 2 ≤ x then (9 / 4 : ℝ) * Real.log (p : ℝ) else 0) ≤ 5 * (x : ℝ) := by
    calc ∑ p ∈ P, (if p ^ 2 ≤ x then (9 / 4 : ℝ) * Real.log (p : ℝ) else 0)
        ≤ ∑ p ∈ P, (9 / 4 : ℝ) * Real.log (p : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
          split_ifs <;> linarith
      _ = (9 / 4 : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (9 / 4 : ℝ) * (Real.log 4 * (x : ℝ)) := by
          apply mul_le_mul_of_nonneg_left (sum_log_primes_le x) (by norm_num)
      _ ≤ 5 * (x : ℝ) := by
          have := log_four_le_two
          have : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
          nlinarith
  have hs3 : ∑ p ∈ P, (if p = 2 then 3 * (x : ℝ) else (27 / 4 : ℝ) * (x : ℝ) / ((p : ℝ) ^ 2)) ≤
      7 * (x : ℝ) := by
    have hsplit3 : ∑ p ∈ P, (if p = 2 then 3 * (x : ℝ) else (27 / 4 : ℝ) * (x : ℝ) / ((p : ℝ) ^ 2)) ≤
        3 * (x : ℝ) + ∑ p ∈ P.erase 2, (27 / 4 : ℝ) * (x : ℝ) / ((p : ℝ) ^ 2) := by
      by_cases h2 : 2 ∈ P
      · rw [← Finset.add_sum_erase P _ h2]
        simp only [↓reduceIte]
        have hEq : ∑ p ∈ P.erase 2, (if p = 2 then 3 * (x : ℝ) else (27 / 4 : ℝ) * (x : ℝ) / ((p : ℝ) ^ 2)) =
            ∑ p ∈ P.erase 2, (27 / 4 : ℝ) * (x : ℝ) / ((p : ℝ) ^ 2) := by
          refine Finset.sum_congr rfl fun p hp ↦ by simp [Finset.ne_of_mem_erase hp]
        rw [hEq]
      · have hEq : P.erase 2 = P := Finset.erase_eq_of_notMem h2
        rw [hEq]
        have hEq2 : ∑ p ∈ P, (if p = 2 then 3 * (x : ℝ) else (27 / 4 : ℝ) * (x : ℝ) / ((p : ℝ) ^ 2)) =
            ∑ p ∈ P, (27 / 4 : ℝ) * (x : ℝ) / ((p : ℝ) ^ 2) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hne : p ≠ 2 := fun h ↦ h2 (h ▸ hp)
          simp [hne]
        rw [hEq2]
        have : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
        linarith
    have hinv_sq : ∑ p ∈ P.erase 2, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / 2 := by
      rcases lt_or_ge x 3 with hx3 | hx3
      · have hemp : P.erase 2 = ∅ := by
          ext p
          simp only [Finset.mem_erase, Finset.notMem_empty, iff_false]
          rintro ⟨hne, hpP⟩
          have hmem := Finset.mem_filter.mp hpP
          have hle := (Finset.mem_Icc.mp hmem.1).2
          have := hmem.2.two_le; omega
        rw [hemp, Finset.sum_empty]; norm_num
      · have hsub : P.erase 2 ⊆ Finset.Icc 3 x := by
          intro p hp
          have hne := Finset.ne_of_mem_erase hp
          have hmem := Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)
          have h2 := hmem.2.two_le
          exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hmem.1).2⟩
        calc ∑ p ∈ P.erase 2, (1 : ℝ) / ((p : ℝ) ^ 2)
            ≤ ∑ k ∈ Finset.Icc 3 x, (1 : ℝ) / ((k : ℝ) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
          _ ≤ ∑ k ∈ Finset.Icc 3 x, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
              apply Finset.sum_le_sum
              intro k hk
              have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
              exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
          _ = 1 / 2 - 1 / (x : ℝ) := by
              have hterm_eq : ∀ k ∈ Finset.Icc 3 x,
                  (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
                intro k hk
                have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
                field_simp [show (k : ℝ) ≠ 0 by linarith, show (k : ℝ) - 1 ≠ 0 by linarith]
                ring
              rw [Finset.sum_congr rfl hterm_eq]
              have hIcc : Finset.Icc 3 x = Finset.Ico 3 (x + 1) := rfl
              rw [hIcc]
              have := Finset.sum_Ico_sub (fun k : ℕ ↦ -(1 : ℝ) / ((k : ℝ) - 1)) (by omega : 3 ≤ x + 1)
              have hsimp : ∑ k ∈ Finset.Ico 3 (x + 1), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
                  ∑ k ∈ Finset.Ico 3 (x + 1), (-(1 : ℝ) / (((k + 1 : ℕ) : ℝ) - 1) - -(1 : ℝ) / ((k : ℝ) - 1)) := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                push_cast; ring
              rw [hsimp, this]
              push_cast; ring
          _ ≤ 1 / 2 := by
              have : (0 : ℝ) ≤ 1 / (x : ℝ) := by positivity
              linarith
    have hrw : ∑ p ∈ P.erase 2, (27 / 4 : ℝ) * (x : ℝ) / ((p : ℝ) ^ 2) =
        (27 / 4 : ℝ) * (x : ℝ) * ∑ p ∈ P.erase 2, (1 : ℝ) / ((p : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hrw] at hsplit3
    have : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
    nlinarith
  linarith

private lemma sum_pow_bigOmega_mul_log_le (n : ℕ) (_hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, (3 / 2 : ℝ) ^ bigOmega m * Real.log (m : ℝ) ≤
      15 * (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, (3 / 2 : ℝ) ^ bigOmega d / (d : ℝ) := by
  -- For each m ≥ 1, log m = ∑_{p^k ∣ m, k ≥ 1} log p,
  -- Wait: ∑_{p ∈ m.primeFactors} ∑_{k=1}^{v_p(m)} log p = log m.
  have hlog_decomp : ∀ m ∈ Finset.Icc 1 n,
      Real.log (m : ℝ) = ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        ∑ k ∈ Finset.Icc 1 (Nat.log p n), if p ^ k ∣ m then Real.log (p : ℝ) else 0 := by
    intro m hm
    have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
    have hm_ne : m ≠ 0 := by omega
    have hm_le : m ≤ n := (Finset.mem_Icc.mp hm).2
    have hprod : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ (m.factorization p) := by
      have hnat : m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
        rw [← Nat.support_factorization]
        exact (Nat.prod_factorization_pow_eq_self hm_ne).symm
      exact_mod_cast hnat
    rw [hprod, Real.log_prod (fun p hp ↦ pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))]
    simp only [Real.log_pow]
    have hpf_sub : m.primeFactors ⊆ (Finset.Icc 1 n).filter Nat.Prime := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hp)).trans hm_le⟩, hpr⟩
    rw [← Finset.sum_subset hpf_sub]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hinner : ∑ k ∈ Finset.Icc 1 (Nat.log p n), (if p ^ k ∣ m then Real.log (p : ℝ) else 0) =
          ((Finset.Icc 1 (Nat.log p n)).filter (fun k ↦ p ^ k ∣ m)).card * Real.log (p : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [hinner]
      congr 1
      have hfilt_eq : (Finset.Icc 1 (Nat.log p n)).filter (fun k ↦ p ^ k ∣ m) =
          Finset.Icc 1 (m.factorization p) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hk1, _⟩, hdvd⟩
          exact ⟨hk1, (hpr.pow_dvd_iff_le_factorization hm_ne).mp hdvd⟩
        · rintro ⟨hk1, hkle⟩
          have hpk_le : p ^ k ≤ n :=
            (Nat.le_of_dvd hm_pos ((hpr.pow_dvd_iff_le_factorization hm_ne).mpr hkle)).trans hm_le
          exact ⟨⟨hk1, Nat.le_log_of_pow_le hpr.one_lt hpk_le⟩,
            (hpr.pow_dvd_iff_le_factorization hm_ne).mpr hkle⟩
      rw [hfilt_eq, Nat.card_Icc]
      simp
    · intro p hpP hp
      have hpr := (Finset.mem_filter.mp hpP).2
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hndvd : ¬ p ^ k ∣ m := by
        intro hdvd
        have hpdvd : p ∣ m := (dvd_pow_self p (by omega)).trans hdvd
        exact hp (Nat.mem_primeFactors.mpr ⟨hpr, hpdvd, hm_ne⟩)
      simp [hndvd]
  let P := (Finset.Icc 1 n).filter Nat.Prime
  have hlhs : ∑ m ∈ Finset.Icc 1 n, (3 / 2 : ℝ) ^ bigOmega m * Real.log (m : ℝ) =
      ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 (Nat.log p n),
        ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ p ^ k ∣ m),
          (3 / 2 : ℝ) ^ bigOmega m * Real.log (p : ℝ) := by
    calc ∑ m ∈ Finset.Icc 1 n, (3 / 2 : ℝ) ^ bigOmega m * Real.log (m : ℝ)
        = ∑ m ∈ Finset.Icc 1 n, ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 (Nat.log p n),
            if p ^ k ∣ m then (3 / 2 : ℝ) ^ bigOmega m * Real.log (p : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [hlog_decomp m hm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ p ∈ P, ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 (Nat.log p n),
            if p ^ k ∣ m then (3 / 2 : ℝ) ^ bigOmega m * Real.log (p : ℝ) else 0 := Finset.sum_comm
      _ = ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 (Nat.log p n), ∑ m ∈ Finset.Icc 1 n,
            if p ^ k ∣ m then (3 / 2 : ℝ) ^ bigOmega m * Real.log (p : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_filter]
  rw [hlhs]
  -- Reindex m = p^k * d with d ∈ Icc 1 (n / p^k)
  have hinner_eq : ∀ p ∈ P, ∀ k ∈ Finset.Icc 1 (Nat.log p n),
      ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ p ^ k ∣ m),
        (3 / 2 : ℝ) ^ bigOmega m * Real.log (p : ℝ) =
      ∑ d ∈ Finset.Icc 1 (n / p ^ k),
        (3 / 2 : ℝ) ^ bigOmega d * ((3 / 2 : ℝ) ^ k * Real.log (p : ℝ)) := by
    intro p hp k _
    have hpr := (Finset.mem_filter.mp hp).2
    have hpk_pos : 0 < p ^ k := pow_pos hpr.pos k
    refine Finset.sum_bij (fun m _ ↦ m / p ^ k) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_Icc]
      refine ⟨?_, Nat.div_le_div_right hm.1.2⟩
      obtain ⟨d, hd⟩ := hm.2
      have hd_pos : 0 < d := by
        by_contra h0; push Not at h0
        have : d = 0 := by omega
        rw [this, mul_zero] at hd; omega
      rw [hd, Nat.mul_div_cancel_left d hpk_pos]
      exact hd_pos
    · intro m₁ hm₁ m₂ hm₂ hEq
      have h1 := (Finset.mem_filter.mp hm₁).2
      have h2 := (Finset.mem_filter.mp hm₂).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hEq]
    · intro d hd
      rw [Finset.mem_Icc] at hd
      refine ⟨p ^ k * d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, dvd_mul_right _ _⟩,
        Nat.mul_div_cancel_left d hpk_pos⟩
      calc p ^ k * d ≤ p ^ k * (n / p ^ k) := Nat.mul_le_mul_left _ hd.2
        _ ≤ n := Nat.mul_div_le n (p ^ k)
    · intro m hm
      have hdvd := (Finset.mem_filter.mp hm).2
      have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hd_ne : m / p ^ k ≠ 0 := by
        obtain ⟨d, hd⟩ := hdvd
        rw [hd, Nat.mul_div_cancel_left d hpk_pos]
        intro h0; rw [h0, mul_zero] at hd; omega
      have hm_eq : m = p ^ k * (m / p ^ k) := (Nat.mul_div_cancel' hdvd).symm
      conv_lhs => rw [hm_eq]
      rw [bigOmega_mul (ne_of_gt hpk_pos) hd_ne, bigOmega_prime_pow hpr, pow_add]
      ring
  have hswap : ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 (Nat.log p n),
        ∑ d ∈ Finset.Icc 1 (n / p ^ k),
          (3 / 2 : ℝ) ^ bigOmega d * ((3 / 2 : ℝ) ^ k * Real.log (p : ℝ)) ≤
      ∑ d ∈ Finset.Icc 1 n, (3 / 2 : ℝ) ^ bigOmega d *
        (∑ p ∈ (Finset.Icc 1 (n / d)).filter Nat.Prime,
          ∑ k ∈ Finset.Icc 1 (Nat.log p (n / d)), (3 / 2 : ℝ) ^ k * Real.log (p : ℝ)) := by
    -- Express both sides as sums over (d, p, k) with d * p^k ≤ n
    have hstep1 : ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 (Nat.log p n),
        ∑ d ∈ Finset.Icc 1 (n / p ^ k),
          (3 / 2 : ℝ) ^ bigOmega d * ((3 / 2 : ℝ) ^ k * Real.log (p : ℝ)) =
        ∑ d ∈ Finset.Icc 1 n, (3 / 2 : ℝ) ^ bigOmega d *
          (∑ p ∈ P, ∑ k ∈ Finset.Icc 1 (Nat.log p n),
            if d * p ^ k ≤ n then (3 / 2 : ℝ) ^ k * Real.log (p : ℝ) else 0) := by
      have h1 : ∀ p ∈ P, ∀ k ∈ Finset.Icc 1 (Nat.log p n),
          ∑ d ∈ Finset.Icc 1 (n / p ^ k),
            (3 / 2 : ℝ) ^ bigOmega d * ((3 / 2 : ℝ) ^ k * Real.log (p : ℝ)) =
          ∑ d ∈ Finset.Icc 1 n, if d * p ^ k ≤ n then
            (3 / 2 : ℝ) ^ bigOmega d * ((3 / 2 : ℝ) ^ k * Real.log (p : ℝ)) else 0 := by
        intro p hp k _
        have hpr := (Finset.mem_filter.mp hp).2
        rw [← Finset.sum_filter]
        congr 1
        ext d
        simp only [Finset.mem_Icc, Finset.mem_filter]
        constructor
        · rintro ⟨hd1, hd2⟩
          have hmul : d * p ^ k ≤ n := by
            calc d * p ^ k ≤ (n / p ^ k) * p ^ k := Nat.mul_le_mul_right _ hd2
              _ ≤ n := Nat.div_mul_le_self n _
          exact ⟨⟨hd1, le_trans (Nat.le_mul_of_pos_right d (pow_pos hpr.pos k)) hmul⟩, hmul⟩
        · rintro ⟨⟨hd1, _⟩, hmul⟩
          exact ⟨hd1, (Nat.le_div_iff_mul_le (pow_pos hpr.pos k)).mpr hmul⟩
      calc ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 (Nat.log p n),
            ∑ d ∈ Finset.Icc 1 (n / p ^ k),
              (3 / 2 : ℝ) ^ bigOmega d * ((3 / 2 : ℝ) ^ k * Real.log (p : ℝ))
          = ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 (Nat.log p n), ∑ d ∈ Finset.Icc 1 n,
              if d * p ^ k ≤ n then (3 / 2 : ℝ) ^ bigOmega d * ((3 / 2 : ℝ) ^ k * Real.log (p : ℝ)) else 0 := by
            refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun k hk ↦ h1 p hp k hk
        _ = ∑ p ∈ P, ∑ d ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 (Nat.log p n),
              if d * p ^ k ≤ n then (3 / 2 : ℝ) ^ bigOmega d * ((3 / 2 : ℝ) ^ k * Real.log (p : ℝ)) else 0 := by
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
        _ = ∑ d ∈ Finset.Icc 1 n, ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 (Nat.log p n),
              if d * p ^ k ≤ n then (3 / 2 : ℝ) ^ bigOmega d * ((3 / 2 : ℝ) ^ k * Real.log (p : ℝ)) else 0 :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs <;> ring
    rw [hstep1]
    apply Finset.sum_le_sum
    intro d hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hsubP : (Finset.Icc 1 (n / d)).filter Nat.Prime ⊆ P := by
      intro p hp
      have hmem := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmem.1).1,
        (Finset.mem_Icc.mp hmem.1).2.trans (Nat.div_le_self n d)⟩, hmem.2⟩
    rw [← Finset.sum_subset hsubP]
    · apply Finset.sum_le_sum
      intro p hp
      have hpr := (Finset.mem_filter.mp hp).2
      have hsubK : Finset.Icc 1 (Nat.log p (n / d)) ⊆ Finset.Icc 1 (Nat.log p n) := by
        intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        exact ⟨hk.1, hk.2.trans (Nat.log_mono_right (Nat.div_le_self n d))⟩
      rw [← Finset.sum_subset hsubK]
      · apply Finset.sum_le_sum
        intro k _
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hpr.one_le))
      · intro k hk hnot
        rw [Finset.mem_Icc] at hk
        simp only [Finset.mem_Icc, not_and, not_le] at hnot
        have hgt : Nat.log p (n / d) < k := hnot hk.1
        have hnot_le : ¬ d * p ^ k ≤ n := by
          intro hle
          have hpk : p ^ k ≤ n / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)
          have := Nat.le_log_of_pow_le hpr.one_lt hpk
          omega
        simp [hnot_le]
    · intro p hp hnot
      have hpr := (Finset.mem_filter.mp hp).2
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hnot_le : ¬ d * p ^ k ≤ n := by
        intro hle
        have hpk : p ^ k ≤ n / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)
        have hp_le : p ≤ n / d := (Nat.le_self_pow (by omega) p).trans hpk
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hp_le⟩, hpr⟩)
      simp [hnot_le]
  calc ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 (Nat.log p n),
        ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ p ^ k ∣ m),
          (3 / 2 : ℝ) ^ bigOmega m * Real.log (p : ℝ)
      = ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 (Nat.log p n),
          ∑ d ∈ Finset.Icc 1 (n / p ^ k),
            (3 / 2 : ℝ) ^ bigOmega d * ((3 / 2 : ℝ) ^ k * Real.log (p : ℝ)) := by
        refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun k hk ↦ hinner_eq p hp k hk
    _ ≤ ∑ d ∈ Finset.Icc 1 n, (3 / 2 : ℝ) ^ bigOmega d *
          (∑ p ∈ (Finset.Icc 1 (n / d)).filter Nat.Prime,
            ∑ k ∈ Finset.Icc 1 (Nat.log p (n / d)), (3 / 2 : ℝ) ^ k * Real.log (p : ℝ)) := hswap
    _ ≤ ∑ d ∈ Finset.Icc 1 n, (3 / 2 : ℝ) ^ bigOmega d * (15 * ((n / d : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
        have hd_le : d ≤ n := (Finset.mem_Icc.mp hd).2
        have hnd : 1 ≤ n / d := Nat.div_pos hd_le hd_pos
        exact mul_le_mul_of_nonneg_left (sum_prime_powers_weighted_le (n / d) hnd) (by positivity)
    _ ≤ ∑ d ∈ Finset.Icc 1 n, (3 / 2 : ℝ) ^ bigOmega d * (15 * ((n : ℝ) / (d : ℝ))) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
        have hdiv : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ hd_pos]
          exact_mod_cast Nat.div_mul_le_self n d
        gcongr
    _ = 15 * (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, (3 / 2 : ℝ) ^ bigOmega d / (d : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ by ring

private lemma sum_pow_bigOmega_le (n : ℕ) (hn : 3 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, (3 / 2 : ℝ) ^ bigOmega m ≤
      (1 + 30 * Real.exp 20) * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hle : Real.exp 1 ≤ (n : ℝ) := by exact le_trans (le_of_lt h3) (by exact_mod_cast hn)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hle
  -- Split Icc 1 n into m * m < n and m * m ≥ n
  let S_small := (Finset.Icc 1 n).filter (fun m ↦ m * m < n)
  let S_large := (Finset.Icc 1 n).filter (fun m ↦ n ≤ m * m)
  have hsplit : ∑ m ∈ Finset.Icc 1 n, (3 / 2 : ℝ) ^ bigOmega m =
      (∑ m ∈ S_small, (3 / 2 : ℝ) ^ bigOmega m) + (∑ m ∈ S_large, (3 / 2 : ℝ) ^ bigOmega m) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun m ↦ m * m < n)]
    congr 2
    ext m
    simp [S_large, not_lt]
  rw [hsplit]
  -- Bound S_small: for each m ∈ S_small, (3/2)^Ω(m) ≤ 2^Ω(m) ≤ m, and |S_small| ≤ √n, so sum ≤ n
  have hsmall : ∑ m ∈ S_small, (3 / 2 : ℝ) ^ bigOmega m ≤ (n : ℝ) := by
    have hterm : ∀ m ∈ S_small, (3 / 2 : ℝ) ^ bigOmega m ≤ (m : ℝ) := by
      intro m hm
      have hm_ne : m ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; omega
      have h2om : 2 ^ bigOmega m ≤ m := by
        have hprod := Nat.prod_primeFactorsList hm_ne
        have hge2 : ∀ p ∈ m.primeFactorsList, 2 ≤ p := fun p hp ↦ (Nat.prime_of_mem_primeFactorsList hp).two_le
        conv_rhs => rw [← hprod]
        simp only [bigOmega]
        generalize m.primeFactorsList = l at hge2 ⊢
        induction l with
        | nil => simp
        | cons p t ih =>
          rw [List.length_cons, pow_succ', List.prod_cons]
          exact Nat.mul_le_mul (hge2 p (by simp)) (ih fun q hq ↦ hge2 q (by simp [hq]))
      calc (3 / 2 : ℝ) ^ bigOmega m ≤ (2 : ℝ) ^ bigOmega m := by gcongr; norm_num
        _ ≤ (m : ℝ) := by exact_mod_cast h2om
    have hcard_le : ∀ m ∈ S_small, m ≤ Nat.sqrt n := by
      intro m hm
      have hlt := (Finset.mem_filter.mp hm).2
      exact Nat.le_sqrt.mpr (le_of_lt hlt)
    calc ∑ m ∈ S_small, (3 / 2 : ℝ) ^ bigOmega m
        ≤ ∑ m ∈ S_small, (Nat.sqrt n : ℝ) := by
          apply Finset.sum_le_sum
          intro m hm
          exact (hterm m hm).trans (by exact_mod_cast hcard_le m hm)
      _ = (S_small.card : ℝ) * (Nat.sqrt n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) := by
          have hsub : S_small ⊆ Finset.Icc 1 (Nat.sqrt n) := by
            intro m hm
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1, hcard_le m hm⟩
          have hc : S_small.card ≤ Nat.sqrt n := by
            calc S_small.card ≤ (Finset.Icc 1 (Nat.sqrt n)).card := Finset.card_le_card hsub
              _ = Nat.sqrt n := by rw [Nat.card_Icc]; omega
          gcongr
      _ ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le n
  -- Bound S_large: for m ∈ S_large, log m ≥ (1/2) * log n
  have hlarge : ∑ m ∈ S_large, (3 / 2 : ℝ) ^ bigOmega m ≤
      30 * Real.exp 20 * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by
    have h1 : (1 / 2 : ℝ) * Real.log (n : ℝ) * ∑ m ∈ S_large, (3 / 2 : ℝ) ^ bigOmega m ≤
        ∑ m ∈ Finset.Icc 1 n, (3 / 2 : ℝ) ^ bigOmega m * Real.log (m : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ m ∈ S_large, (1 / 2 : ℝ) * Real.log (n : ℝ) * (3 / 2 : ℝ) ^ bigOmega m
          ≤ ∑ m ∈ S_large, (3 / 2 : ℝ) ^ bigOmega m * Real.log (m : ℝ) := by
            apply Finset.sum_le_sum
            intro m hm
            have hm_ge : n ≤ m * m := (Finset.mem_filter.mp hm).2
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
            have hlog_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (m : ℝ) := by
              have hle : (n : ℝ) ≤ (m : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hm_ge
              have := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hle
              rw [Real.log_pow] at this
              push_cast at this
              linarith
            have hpow_pos : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ bigOmega m := by positivity
            nlinarith
        _ ≤ ∑ m ∈ Finset.Icc 1 n, (3 / 2 : ℝ) ^ bigOmega m * Real.log (m : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro m hm _
            exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hm).1))
    have h2 := (sum_pow_bigOmega_mul_log_le n (by omega)).trans
      (mul_le_mul_of_nonneg_left ((sum_div_pow_bigOmega_le_euler n (by omega)).trans (euler_prod_le n hn))
        (by positivity))
    have h3 : (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) = Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hlogn_pos, Real.rpow_one]
    rw [h3] at h2
    have h4 : (1 / 2 : ℝ) * Real.log (n : ℝ) * ∑ m ∈ S_large, (3 / 2 : ℝ) ^ bigOmega m ≤
        15 * Real.exp 20 * (n : ℝ) * (Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) := by
      linarith
    have h5 : Real.log (n : ℝ) * ((1 / 2 : ℝ) * ∑ m ∈ S_large, (3 / 2 : ℝ) ^ bigOmega m) ≤
        Real.log (n : ℝ) * (15 * Real.exp 20 * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) := by
      linarith
    have h6 := le_of_mul_le_mul_left h5 hlogn_pos
    linarith
  have hsqrt_ge1 : 1 ≤ (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := Real.one_le_rpow hlogn_ge1 (by norm_num)
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-! ### Part 6: Final assembly for `erdos_542.variants.log_power` -/

private lemma pow_three_halves_ge_two_rpow (k : ℕ) :
    ((2 : ℝ) ^ k) ^ (7 / 12 : ℝ) ≤ (3 / 2 : ℝ) ^ k := by
  have hbase : (2 : ℝ) ^ (7 / 12 : ℝ) ≤ (3 / 2 : ℝ) := by
    have h12 : ((2 : ℝ) ^ (7 / 12 : ℝ)) ^ (12 : ℕ) ≤ (3 / 2 : ℝ) ^ (12 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 12 ≠ 0) (by norm_num) h12
  rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ),
    Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact pow_le_pow_left₀ (by positivity) hbase k

/--
Schinzel and Szekeres [ScSz59] proved that there are examples $A\subseteq\{2,\ldots,n\}$ with at
most $n/(\log n)^c$ many such $m$, for some real constant $c>0$.
-/
theorem erdos_542.variants.log_power : ∃ c > (0 : ℝ), ∃ᶠ n : ℕ in atTop, ∃ A : Finset ℕ,
    IsLcmFree n A ∧ 1 ∉ A ∧ ((uncovered n A).card : ℝ) ≤ n / (log n) ^ c := by
  refine ⟨1 / 20, by norm_num, ?_⟩
  apply Filter.Eventually.frequently
  -- Show the bound holds for all sufficiently large n
  have htend_log : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htend_ratio : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (7 / 12 : ℝ) / x ^ (1 / 30 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 20 : ℝ)) atTop (𝓝 0) :=
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num) |> fun _ ↦
        isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20) |>.tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (1 / 20 : ℝ)) ^ (7 / 12 : ℝ)) atTop (𝓝 (0 ^ (7 / 12 : ℝ))) :=
      (Real.continuousAt_rpow_const 0 (7 / 12) (Or.inr (by norm_num))).tendsto.comp h1
    rw [Real.zero_rpow (by norm_num)] at h2
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have : 0 ≤ Real.log x := Real.log_nonneg (le_of_lt hx)
      positivity
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hlog : 0 ≤ Real.log x := Real.log_nonneg (le_of_lt hx)
      have hx0 : 0 < x := by linarith
      rw [Real.div_rpow hlog (le_of_lt (Real.rpow_pos_of_pos hx0 _)), ← Real.rpow_mul (le_of_lt hx0)]
      have hexp : (1 / 20 : ℝ) * (7 / 12 : ℝ) ≤ 1 / 30 := by norm_num
      have hxpow : x ^ ((1 / 20 : ℝ) * (7 / 12 : ℝ)) ≤ x ^ (1 / 30 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt hx) hexp
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hlog _) (Real.rpow_pos_of_pos hx0 _) hxpow
  set K : ℝ := 1 + 30 * Real.exp 20
  have hK_pos : 0 < K := by positivity
  have hev_small : ∀ᶠ n : ℕ in atTop,
      (Real.log (Real.log (n : ℝ))) ^ (7 / 12 : ℝ) / (Real.log (n : ℝ)) ^ (1 / 30 : ℝ) ≤ 1 / (2 * K) := by
    have hcomp := htend_ratio.comp htend_log
    exact (tendsto_order.mp hcomp).2 (1 / (2 * K)) (by positivity) |>.mono fun _ h ↦ le_of_lt h
  have hev_log_big : ∀ᶠ n : ℕ in atTop, Real.exp 2 ≤ Real.log (n : ℝ) :=
    htend_log.eventually (eventually_ge_atTop (Real.exp 2))
  filter_upwards [eventually_ge_atTop 10, hev_small, hev_log_big] with n hn hsmall_n hlog_big
  refine ⟨minLcmSet n, minLcmSet_isLcmFree n, one_not_mem_minLcmSet n, ?_⟩
  have hlogn_pos : 0 < Real.log (n : ℝ) := by
    have := Real.exp_pos 2; linarith
  have hlogn_ge2 : 2 ≤ Real.log (n : ℝ) := by
    have h2 : (2 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ); linarith
    linarith
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by
    have h1 : (1 : ℝ) < Real.log (n : ℝ) := by linarith
    exact Real.log_pos h1
  -- Split uncovered into m * log n < n and m * log n ≥ n
  let U := uncovered n (minLcmSet n)
  let U_small : Finset ℕ := U.filter (fun (m : ℕ) ↦ (m : ℝ) * Real.log (n : ℝ) < (n : ℝ))
  let U_large : Finset ℕ := U.filter (fun (m : ℕ) ↦ (n : ℝ) ≤ (m : ℝ) * Real.log (n : ℝ))
  have hU_card : U.card = U_small.card + U_large.card := by
    have hunion : U = U_small ∪ U_large := by
      ext m
      simp only [U_small, U_large, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hm
        rcases lt_or_ge ((m : ℝ) * Real.log (n : ℝ)) (n : ℝ) with h | h
        · exact Or.inl ⟨hm, h⟩
        · exact Or.inr ⟨hm, h⟩
      · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
    have hdisj : Disjoint U_small U_large := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      linarith
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  -- Bound U_small: every m ∈ U_small has 1 ≤ m ≤ ⌊n / log n⌋
  have hU_small : (U_small.card : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
    have hsub : U_small ⊆ Finset.Icc 1 ⌊(n : ℝ) / Real.log (n : ℝ)⌋₊ := by
      intro m hm
      have hmU := (Finset.mem_filter.mp hm).1
      have hlt := (Finset.mem_filter.mp hm).2
      rw [Finset.mem_Icc]
      refine ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hmU).1).1, ?_⟩
      apply Nat.le_floor
      rw [le_div_iff₀ hlogn_pos]
      linarith
    have hc : U_small.card ≤ ⌊(n : ℝ) / Real.log (n : ℝ)⌋₊ := by
      calc U_small.card ≤ (Finset.Icc 1 ⌊(n : ℝ) / Real.log (n : ℝ)⌋₊).card := Finset.card_le_card hsub
        _ = ⌊(n : ℝ) / Real.log (n : ℝ)⌋₊ := by rw [Nat.card_Icc]; omega
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  -- Bound U_large via Markov on (3/2)^{Ω(m)}
  have hU_large_lower : ∀ m ∈ U_large,
      (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (7 / 12 : ℝ) ≤ (3 / 2 : ℝ) ^ bigOmega m := by
    intro m hm
    have hmU := (Finset.mem_filter.mp hm).1
    have hmT := (Finset.mem_filter.mp hm).2
    have hT1 : 1 ≤ Real.log (n : ℝ) := by linarith
    have hdexp := uncovered_double_exp hT1 hmU hmT
    have hlog_ineq : Real.log (n : ℝ) ≤ (2 : ℝ) ^ bigOmega m * Real.log (Real.log (n : ℝ)) := by
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hdexp
      rw [Real.log_pow] at h1
      push_cast at h1
      exact h1
    have hdiv : Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ (2 : ℝ) ^ bigOmega m := by
      rw [div_le_iff₀ hll_pos]
      exact hlog_ineq
    calc (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (7 / 12 : ℝ)
        ≤ ((2 : ℝ) ^ bigOmega m) ^ (7 / 12 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
      _ ≤ (3 / 2 : ℝ) ^ bigOmega m := pow_three_halves_ge_two_rpow (bigOmega m)
  have hU_large_sum :
      (U_large.card : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (7 / 12 : ℝ) ≤
        K * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by
    calc (U_large.card : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (7 / 12 : ℝ)
        = ∑ _m ∈ U_large, (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (7 / 12 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ U_large, (3 / 2 : ℝ) ^ bigOmega m := Finset.sum_le_sum hU_large_lower
      _ ≤ ∑ m ∈ Finset.Icc 1 n, (3 / 2 : ℝ) ^ bigOmega m := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
          · intro _ _ _; positivity
      _ ≤ K * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := sum_pow_bigOmega_le n (by omega)
  have hU_large : (U_large.card : ℝ) ≤ (1 / 2 : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ (1 / 20 : ℝ)) := by
    have hpos_div : 0 < (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ (7 / 12 : ℝ) :=
      Real.rpow_pos_of_pos (div_pos hlogn_pos hll_pos) _
    rw [Real.div_rpow (le_of_lt hlogn_pos) (le_of_lt hll_pos)] at hU_large_sum hpos_div
    have hstep : (U_large.card : ℝ) ≤
        K * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) *
          (Real.log (Real.log (n : ℝ))) ^ (7 / 12 : ℝ) / (Real.log (n : ℝ)) ^ (7 / 12 : ℝ) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogn_pos _)]
      have hpos_ll : 0 < (Real.log (Real.log (n : ℝ))) ^ (7 / 12 : ℝ) := Real.rpow_pos_of_pos hll_pos _
      rw [mul_div_assoc'] at hU_large_sum
      have := (div_le_iff₀ hpos_ll).mp hU_large_sum
      linarith
    have hpow_split : (Real.log (n : ℝ)) ^ (7 / 12 : ℝ) =
        (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 30 : ℝ) *
          (Real.log (n : ℝ)) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_add hlogn_pos, ← Real.rpow_add hlogn_pos]
      congr 1; norm_num
    rw [hpow_split] at hstep
    have hsimp : K * (n : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) *
          (Real.log (Real.log (n : ℝ))) ^ (7 / 12 : ℝ) /
          ((Real.log (n : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 30 : ℝ) *
            (Real.log (n : ℝ)) ^ (1 / 20 : ℝ)) =
        (K * ((Real.log (Real.log (n : ℝ))) ^ (7 / 12 : ℝ) / (Real.log (n : ℝ)) ^ (1 / 30 : ℝ))) *
          ((n : ℝ) / (Real.log (n : ℝ)) ^ (1 / 20 : ℝ)) := by
      have hne1 : (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hlogn_pos _)
      have hne2 : (Real.log (n : ℝ)) ^ (1 / 30 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hlogn_pos _)
      have hne3 : (Real.log (n : ℝ)) ^ (1 / 20 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hlogn_pos _)
      field_simp [hne1, hne2, hne3]
    rw [hsimp] at hstep
    have hcoeff : K * ((Real.log (Real.log (n : ℝ))) ^ (7 / 12 : ℝ) / (Real.log (n : ℝ)) ^ (1 / 30 : ℝ)) ≤ 1 / 2 := by
      calc K * ((Real.log (Real.log (n : ℝ))) ^ (7 / 12 : ℝ) / (Real.log (n : ℝ)) ^ (1 / 30 : ℝ))
          ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left hsmall_n (le_of_lt hK_pos)
        _ = 1 / 2 := by field_simp [ne_of_gt hK_pos]
    calc (U_large.card : ℝ)
        ≤ (K * ((Real.log (Real.log (n : ℝ))) ^ (7 / 12 : ℝ) / (Real.log (n : ℝ)) ^ (1 / 30 : ℝ))) *
            ((n : ℝ) / (Real.log (n : ℝ)) ^ (1 / 20 : ℝ)) := hstep
      _ ≤ (1 / 2 : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ (1 / 20 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hU_small_half : (n : ℝ) / Real.log (n : ℝ) ≤
      (1 / 2 : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ (1 / 20 : ℝ)) := by
    have h2le : 2 * (Real.log (n : ℝ)) ^ (1 / 20 : ℝ) ≤ Real.log (n : ℝ) := by
      have hpow : (Real.log (n : ℝ)) ^ (19 / 20 : ℝ) ≥ 2 := by
        have h1 : (Real.exp 2) ^ (19 / 20 : ℝ) ≤ (Real.log (n : ℝ)) ^ (19 / 20 : ℝ) :=
          Real.rpow_le_rpow (le_of_lt (Real.exp_pos 2)) hlog_big (by norm_num)
        have h2 : (2 : ℝ) ≤ (Real.exp 2) ^ (19 / 20 : ℝ) := by
          rw [← Real.exp_mul]
          have : (2 : ℝ) ≤ 1 + 2 * (19 / 20 : ℝ) := by norm_num
          linarith [Real.add_one_le_exp (2 * (19 / 20 : ℝ))]
        linarith
      have hsplit2 : Real.log (n : ℝ) = (Real.log (n : ℝ)) ^ (19 / 20 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 20 : ℝ) := by
        rw [← Real.rpow_add hlogn_pos]; norm_num
      conv_rhs => rw [hsplit2]
      have : 0 ≤ (Real.log (n : ℝ)) ^ (1 / 20 : ℝ) := by positivity
      nlinarith
    have hpos20 : 0 < (Real.log (n : ℝ)) ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos hlogn_pos _
    rw [show (1 / 2 : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ (1 / 20 : ℝ)) =
        (n : ℝ) / (2 * (Real.log (n : ℝ)) ^ (1 / 20 : ℝ)) by ring]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) h2le
  have hcard_cast : (U.card : ℝ) = (U_small.card : ℝ) + (U_large.card : ℝ) := by
    exact_mod_cast hU_card
  linarith

end Erdos542
