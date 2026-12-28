/-
Copyright 2026 Hong Haomiao.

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

open Filter
open scoped Topology

namespace Erdos265

/-- A strictly increasing sequence of positive integers for which both reciprocal series
converge to rational numbers. If the sequence begins with $1$, that term is retained in the
first series and omitted from the second, where its denominator would be zero.
Deleting this finite prefix changes the first sum by a rational number. -/
def IsRationalPairSequence (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ 1 ≤ a 0 ∧
    (∃ q : ℚ, HasSum (fun n ↦ (1 : ℝ) / a n) (q : ℝ)) ∧
    (∃ q : ℚ, HasSum (fun n : {n : ℕ // a n ≠ 1} ↦
      (1 : ℝ) / ((a n : ℝ) - 1)) (q : ℝ))

section Proof

/-- Scale sequence $M_k = 2^{k^2 + 11k + 40}$, growing super-exponentially while satisfying
$M_{k+1} \ge 4096 M_k$, $40 M_{k+1} \le M_k^2$, and $320 M_{k+1}^2 \le M_k^3$ for all $k$. -/
private def scale (k : ℕ) : ℕ :=
  2 ^ (k ^ 2 + 11 * k + 40)

private lemma scale_ge (k : ℕ) : (2 : ℕ) ^ 40 ≤ scale k := by
  unfold scale
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma scale_pos (k : ℕ) : (0 : ℝ) < (scale k : ℝ) := by
  have h : (2 : ℕ) ^ 40 ≤ scale k := scale_ge k
  have h1 : 0 < scale k := lt_of_lt_of_le (by positivity) h
  exact_mod_cast h1

private lemma scale_succ_eq (k : ℕ) : scale (k + 1) = 2 ^ (2 * k + 12) * scale k := by
  unfold scale
  rw [← pow_add]
  congr 1
  ring

private lemma scale_step_ge (k : ℕ) : (4096 : ℝ) * (scale k : ℝ) ≤ (scale (k + 1) : ℝ) := by
  have h1 : 4096 * scale k ≤ scale (k + 1) := by
    rw [scale_succ_eq]
    have hpow : 4096 ≤ 2 ^ (2 * k + 12) := by
      have : (4096 : ℕ) = 2 ^ 12 := by norm_num
      rw [this]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.mul_le_mul_right _ hpow
  exact_mod_cast h1

private lemma scale_sq_ge_succ (k : ℕ) : (40 : ℝ) * (scale (k + 1) : ℝ) ≤ (scale k : ℝ) ^ 2 := by
  have h1 : 40 * scale (k + 1) ≤ scale k ^ 2 := by
    unfold scale
    rw [← pow_mul]
    have h40 : (40 : ℕ) ≤ 2 ^ 6 := by norm_num
    calc 40 * 2 ^ ((k + 1) ^ 2 + 11 * (k + 1) + 40)
        ≤ 2 ^ 6 * 2 ^ ((k + 1) ^ 2 + 11 * (k + 1) + 40) := Nat.mul_le_mul_right _ h40
      _ = 2 ^ (6 + ((k + 1) ^ 2 + 11 * (k + 1) + 40)) := by rw [← pow_add]
      _ ≤ 2 ^ ((k ^ 2 + 11 * k + 40) * 2) := by
          apply Nat.pow_le_pow_right (by norm_num)
          nlinarith
  exact_mod_cast h1

private lemma scale_cube_ge_succ_sq (k : ℕ) :
    (320 : ℝ) * (scale (k + 1) : ℝ) ^ 2 ≤ (scale k : ℝ) ^ 3 := by
  have h1 : 320 * scale (k + 1) ^ 2 ≤ scale k ^ 3 := by
    unfold scale
    rw [← pow_mul, ← pow_mul]
    have h320 : (320 : ℕ) ≤ 2 ^ 9 := by norm_num
    calc 320 * 2 ^ (((k + 1) ^ 2 + 11 * (k + 1) + 40) * 2)
        ≤ 2 ^ 9 * 2 ^ (((k + 1) ^ 2 + 11 * (k + 1) + 40) * 2) := Nat.mul_le_mul_right _ h320
      _ = 2 ^ (9 + ((k + 1) ^ 2 + 11 * (k + 1) + 40) * 2) := by rw [← pow_add]
      _ ≤ 2 ^ ((k ^ 2 + 11 * k + 40) * 3) := by
          apply Nat.pow_le_pow_right (by norm_num)
          nlinarith
  exact_mod_cast h1

/-- Residual box invariant at stage $k$: $\alpha \in [\frac{9}{10 M_k}, \frac{1}{M_k}]$ and
$\beta \in [\frac{60}{100 M_k^2}, \frac{65}{100 M_k^2}]$. -/
private def InBox (k : ℕ) (α β : ℝ) : Prop :=
  (9 : ℝ) / (10 * (scale k : ℝ)) ≤ α ∧ α ≤ 1 / (scale k : ℝ) ∧
  (60 : ℝ) / (100 * (scale k : ℝ) ^ 2) ≤ β ∧ β ≤ (65 : ℝ) / (100 * (scale k : ℝ) ^ 2)

/-- Rounding lemma: for $r \in [1/12, 1]$ and $M \ge 2^{40}$, letting $x = \lfloor M / r \rfloor$
gives $M \le x \le 12 M$, $0 \le 1/x - r/M \le 1/M^2$, and
$|1/(x(x-1)) - r^2/M^2| \le 4/M^3$. -/
private lemma round_approx {M : ℕ} (hM : (2 : ℕ) ^ 40 ≤ M) {r : ℝ}
    (hr_lo : (1 : ℝ) / 12 ≤ r) (hr_hi : r ≤ 1) :
    let x := ⌊(M : ℝ) / r⌋₊
    M ≤ x ∧ x ≤ 12 * M ∧
    |(1 : ℝ) / (x : ℝ) - r / (M : ℝ)| ≤ 1 / (M : ℝ) ^ 2 ∧
    |(1 : ℝ) / ((x : ℝ) * ((x : ℝ) - 1)) - r ^ 2 / (M : ℝ) ^ 2| ≤ 4 / (M : ℝ) ^ 3 := by
  intro x
  have hM_real : (2 : ℝ) ^ 40 ≤ (M : ℝ) := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hr_pos : (0 : ℝ) < r := by linarith
  have hdiv_ge : (M : ℝ) ≤ (M : ℝ) / r := by
    rw [le_div_iff₀ hr_pos]
    nlinarith
  have hdiv_le : (M : ℝ) / r ≤ 12 * (M : ℝ) := by
    rw [div_le_iff₀ hr_pos]
    nlinarith
  have hx_ge_nat : M ≤ x := by
    exact Nat.le_floor hdiv_ge
  have hx_le_nat : x ≤ 12 * M := by
    have : (x : ℝ) ≤ 12 * (M : ℝ) := le_trans (Nat.floor_le (by positivity)) hdiv_le
    exact_mod_cast this
  have hx_ge : (M : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_ge_nat
  have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith
  have hx_sub_ge : (M : ℝ) / 2 ≤ (x : ℝ) - 1 := by linarith
  have hx_sub_pos : (0 : ℝ) < (x : ℝ) - 1 := by linarith
  have hfl_le : (x : ℝ) ≤ (M : ℝ) / r := Nat.floor_le (by positivity)
  have hfl_gt : (M : ℝ) / r - 1 < (x : ℝ) := by
    have := Nat.lt_floor_add_one ((M : ℝ) / r)
    linarith
  -- Bound on 1/x - r/M
  have hdiff_nonneg : 0 ≤ (1 : ℝ) / (x : ℝ) - r / (M : ℝ) := by
    have hrx : r * (x : ℝ) ≤ (M : ℝ) := by
      have := (le_div_iff₀ hr_pos).mp hfl_le
      linarith
    rw [sub_nonneg, div_le_div_iff₀ hM_pos hx_pos]
    nlinarith
  have hdiff_le : (1 : ℝ) / (x : ℝ) - r / (M : ℝ) ≤ 1 / (M : ℝ) ^ 2 := by
    have hrx : (M : ℝ) - r ≤ r * (x : ℝ) := by
      have h1 : (M : ℝ) / r - 1 ≤ (x : ℝ) := le_of_lt hfl_gt
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hr_pos)
      have h3 : r * ((M : ℝ) / r - 1) = (M : ℝ) - r := by field_simp
      linarith
    have h1 : (1 : ℝ) / (x : ℝ) - r / (M : ℝ) = ((M : ℝ) - r * (x : ℝ)) / ((x : ℝ) * (M : ℝ)) := by
      field_simp
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum : (M : ℝ) - r * (x : ℝ) ≤ r := by linarith
    calc ((M : ℝ) - r * (x : ℝ)) * (M : ℝ) ^ 2
        ≤ r * (M : ℝ) ^ 2 := by nlinarith
      _ ≤ 1 * (M : ℝ) ^ 2 := by nlinarith
      _ ≤ 1 * ((x : ℝ) * (M : ℝ)) := by nlinarith
  have habs1 : |(1 : ℝ) / (x : ℝ) - r / (M : ℝ)| ≤ 1 / (M : ℝ) ^ 2 := by
    rw [abs_of_nonneg hdiff_nonneg]
    exact hdiff_le
  -- Bound on 1/(x*(x-1)) - r^2/M^2
  have hterm1 : |(1 : ℝ) / ((x : ℝ) * ((x : ℝ) - 1)) - 1 / (x : ℝ) ^ 2| ≤ 2 / (M : ℝ) ^ 3 := by
    have heq : (1 : ℝ) / ((x : ℝ) * ((x : ℝ) - 1)) - 1 / (x : ℝ) ^ 2 =
        1 / ((x : ℝ) ^ 2 * ((x : ℝ) - 1)) := by
      field_simp
      ring
    rw [heq, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((x : ℝ) - (M : ℝ))]
  have hterm2 : |(1 : ℝ) / (x : ℝ) ^ 2 - r ^ 2 / (M : ℝ) ^ 2| ≤ 2 / (M : ℝ) ^ 3 := by
    have heq : (1 : ℝ) / (x : ℝ) ^ 2 - r ^ 2 / (M : ℝ) ^ 2 =
        ((1 : ℝ) / (x : ℝ) - r / (M : ℝ)) * ((1 : ℝ) / (x : ℝ) + r / (M : ℝ)) := by
      ring
    rw [heq, abs_mul]
    have hsum_pos : 0 ≤ (1 : ℝ) / (x : ℝ) + r / (M : ℝ) := by positivity
    rw [abs_of_nonneg hsum_pos]
    have hsum_le : (1 : ℝ) / (x : ℝ) + r / (M : ℝ) ≤ 2 / (M : ℝ) := by
      have h1 : (1 : ℝ) / (x : ℝ) ≤ 1 / (M : ℝ) :=
        one_div_le_one_div_of_le hM_pos hx_ge
      have h2 : r / (M : ℝ) ≤ 1 / (M : ℝ) :=
        div_le_div_of_nonneg_right hr_hi (le_of_lt hM_pos)
      calc (1 : ℝ) / (x : ℝ) + r / (M : ℝ)
          ≤ 1 / (M : ℝ) + 1 / (M : ℝ) := add_le_add h1 h2
        _ = 2 / (M : ℝ) := by ring
    calc |(1 : ℝ) / (x : ℝ) - r / (M : ℝ)| * ((1 : ℝ) / (x : ℝ) + r / (M : ℝ))
        ≤ (1 / (M : ℝ) ^ 2) * (2 / (M : ℝ)) :=
          mul_le_mul habs1 hsum_le hsum_pos (by positivity)
      _ = 2 / (M : ℝ) ^ 3 := by ring
  have habs2 : |(1 : ℝ) / ((x : ℝ) * ((x : ℝ) - 1)) - r ^ 2 / (M : ℝ) ^ 2| ≤ 4 / (M : ℝ) ^ 3 := by
    calc |(1 : ℝ) / ((x : ℝ) * ((x : ℝ) - 1)) - r ^ 2 / (M : ℝ) ^ 2|
        = |((1 : ℝ) / ((x : ℝ) * ((x : ℝ) - 1)) - 1 / (x : ℝ) ^ 2) +
            ((1 : ℝ) / (x : ℝ) ^ 2 - r ^ 2 / (M : ℝ) ^ 2)| := by ring_nf
      _ ≤ |(1 : ℝ) / ((x : ℝ) * ((x : ℝ) - 1)) - 1 / (x : ℝ) ^ 2| +
            |(1 : ℝ) / (x : ℝ) ^ 2 - r ^ 2 / (M : ℝ) ^ 2| := abs_add_le _ _
      _ ≤ 2 / (M : ℝ) ^ 3 + 2 / (M : ℝ) ^ 3 := add_le_add hterm1 hterm2
      _ = 4 / (M : ℝ) ^ 3 := by ring
  exact ⟨hx_ge_nat, hx_le_nat, habs1, habs2⟩

/-- One-step reduction: from any $(\alpha, \beta)$ in box $k$, choose integers
$x \in [M_k, 2 M_k]$ and $y \in [3 M_k, 12 M_k]$ so that the residual lies in box $k+1$. -/
private lemma box_step (k : ℕ) (α β : ℝ) (h : InBox k α β) :
    ∃ x y : ℕ, scale k ≤ x ∧ x ≤ 2 * scale k ∧ 3 * scale k ≤ y ∧ y ≤ 12 * scale k ∧
      InBox (k + 1)
        (α - ((1 : ℝ) / (x : ℝ) + (1 : ℝ) / (y : ℝ)))
        (β - ((1 : ℝ) / ((x : ℝ) * ((x : ℝ) - 1)) + (1 : ℝ) / ((y : ℝ) * ((y : ℝ) - 1)))) := by
  set M : ℝ := (scale k : ℝ)
  set M' : ℝ := (scale (k + 1) : ℝ)
  have hM_pos : 0 < M := scale_pos k
  have hM'_pos : 0 < M' := scale_pos (k + 1)
  have hstep : 4096 * M ≤ M' := scale_step_ge k
  have hsq : 40 * M' ≤ M ^ 2 := scale_sq_ge_succ k
  have hcube : 320 * M' ^ 2 ≤ M ^ 3 := scale_cube_ge_succ_sq k
  rcases h with ⟨hα_lo, hα_hi, hβ_lo, hβ_hi⟩
  -- Shifted target (α*, β*) aiming for the center of box (k+1)
  set αs : ℝ := α - (95 : ℝ) / (100 * M')
  set βs : ℝ := β - (625 : ℝ) / (1000 * M' ^ 2)
  set A : ℝ := M * αs
  set B : ℝ := M ^ 2 * βs
  -- Bounds on A and B
  have hM_div_M' : M / M' ≤ 1 / 4096 := by
    rw [div_le_div_iff₀ hM'_pos (by norm_num)]
    linarith
  have hA_lo : (89 : ℝ) / 100 ≤ A := by
    have h1 : (9 : ℝ) / 10 ≤ M * α := by
      have := mul_le_mul_of_nonneg_left hα_lo (le_of_lt hM_pos)
      have h2 : M * ((9 : ℝ) / (10 * M)) = 9 / 10 := by field_simp
      linarith
    have h2 : M * ((95 : ℝ) / (100 * M')) ≤ (1 : ℝ) / 100 := by
      have : M * ((95 : ℝ) / (100 * M')) = (95 : ℝ) / 100 * (M / M') := by ring
      rw [this]
      nlinarith
    have : A = M * α - M * ((95 : ℝ) / (100 * M')) := by ring
    linarith
  have hA_hi : A ≤ 1 := by
    have h1 : M * α ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hα_hi (le_of_lt hM_pos)
      have h2 : M * (1 / M) = 1 := by field_simp
      linarith
    have h2 : 0 ≤ M * ((95 : ℝ) / (100 * M')) := by positivity
    have : A = M * α - M * ((95 : ℝ) / (100 * M')) := by ring
    linarith
  have hB_lo : (59 : ℝ) / 100 ≤ B := by
    have h1 : (60 : ℝ) / 100 ≤ M ^ 2 * β := by
      have := mul_le_mul_of_nonneg_left hβ_lo (by positivity : (0 : ℝ) ≤ M ^ 2)
      have h2 : M ^ 2 * ((60 : ℝ) / (100 * M ^ 2)) = 60 / 100 := by field_simp
      linarith
    have h2 : M ^ 2 * ((625 : ℝ) / (1000 * M' ^ 2)) ≤ (1 : ℝ) / 100 := by
      have : M ^ 2 * ((625 : ℝ) / (1000 * M' ^ 2)) = (625 : ℝ) / 1000 * (M / M') ^ 2 := by ring
      rw [this]
      have hsq' : (M / M') ^ 2 ≤ (1 / 4096 : ℝ) ^ 2 := by
        nlinarith [div_nonneg (le_of_lt hM_pos) (le_of_lt hM'_pos)]
      nlinarith
    have : B = M ^ 2 * β - M ^ 2 * ((625 : ℝ) / (1000 * M' ^ 2)) := by ring
    linarith
  have hB_hi : B ≤ (65 : ℝ) / 100 := by
    have h1 : M ^ 2 * β ≤ (65 : ℝ) / 100 := by
      have := mul_le_mul_of_nonneg_left hβ_hi (by positivity : (0 : ℝ) ≤ M ^ 2)
      have h2 : M ^ 2 * ((65 : ℝ) / (100 * M ^ 2)) = 65 / 100 := by field_simp
      linarith
    have h2 : 0 ≤ M ^ 2 * ((625 : ℝ) / (1000 * M' ^ 2)) := by positivity
    have : B = M ^ 2 * β - M ^ 2 * ((625 : ℝ) / (1000 * M' ^ 2)) := by ring
    linarith
  -- Solve s + t = A, s^2 + t^2 = B via quadratic formula
  set Δ : ℝ := Real.sqrt (2 * B - A ^ 2)
  have hdisc_lo : (18 : ℝ) / 100 ≤ 2 * B - A ^ 2 := by nlinarith
  have hdisc_hi : 2 * B - A ^ 2 ≤ (51 : ℝ) / 100 := by nlinarith
  have hΔ_sq : Δ ^ 2 = 2 * B - A ^ 2 := Real.sq_sqrt (by linarith)
  have hΔ_nonneg : 0 ≤ Δ := Real.sqrt_nonneg _
  have hΔ_lo : (42 : ℝ) / 100 ≤ Δ := by
    have : ((42 : ℝ) / 100) ^ 2 ≤ Δ ^ 2 := by nlinarith
    nlinarith
  have hΔ_hi : Δ ≤ (72 : ℝ) / 100 := by
    have : Δ ^ 2 ≤ ((72 : ℝ) / 100) ^ 2 := by nlinarith
    nlinarith
  set s : ℝ := (A + Δ) / 2
  set t : ℝ := (A - Δ) / 2
  have hs_lo : (1 : ℝ) / 2 ≤ s := by dsimp [s]; linarith
  have hs_hi : s ≤ 1 := by dsimp [s]; linarith
  have ht_lo : (1 : ℝ) / 12 ≤ t := by dsimp [t]; linarith
  have ht_hi : t ≤ (1 : ℝ) / 3 := by dsimp [t]; linarith
  have hst_sum : s + t = A := by dsimp [s, t]; ring
  have hst_sq : s ^ 2 + t ^ 2 = B := by dsimp [s, t]; linear_combination hΔ_sq / 2
  -- Apply rounding lemma to s and t
  have hs_round := round_approx (scale_ge k) (by linarith only [hs_lo] : (1 : ℝ) / 12 ≤ s) hs_hi
  have ht_round := round_approx (scale_ge k) ht_lo (by linarith only [ht_hi] : t ≤ 1)
  set x : ℕ := ⌊(scale k : ℝ) / s⌋₊
  set y : ℕ := ⌊(scale k : ℝ) / t⌋₊
  have hs_u : |(1 : ℝ) / (x : ℝ) - s / M| ≤ 1 / M ^ 2 := hs_round.2.2.1
  have ht_u : |(1 : ℝ) / (y : ℝ) - t / M| ≤ 1 / M ^ 2 := ht_round.2.2.1
  have hs_v : |(1 : ℝ) / ((x : ℝ) * ((x : ℝ) - 1)) - s ^ 2 / M ^ 2| ≤ 4 / M ^ 3 := hs_round.2.2.2
  have ht_v : |(1 : ℝ) / ((y : ℝ) * ((y : ℝ) - 1)) - t ^ 2 / M ^ 2| ≤ 4 / M ^ 3 := ht_round.2.2.2
  refine ⟨x, y, hs_round.1, ?_, ?_, ht_round.2.1, ?_⟩
  · -- x ≤ 2 * scale k
    have hdiv : M / s ≤ 2 * M := by
      rw [div_le_iff₀ (by linarith only [hs_lo])]
      nlinarith only [hs_lo, hM_pos]
    have hx_le_r : (x : ℝ) ≤ ((2 * scale k : ℕ) : ℝ) := by
      push_cast
      exact le_trans (Nat.floor_le (div_nonneg (le_of_lt hM_pos) (by linarith only [hs_lo]))) hdiv
    exact Nat.cast_le.mp hx_le_r
  · -- 3 * scale k ≤ y
    have hdiv : 3 * M ≤ M / t := by
      rw [le_div_iff₀ (by linarith only [ht_lo])]
      nlinarith only [ht_hi, hM_pos]
    exact Nat.le_floor (by push_cast; exact hdiv)
  · -- Residual lies in box (k + 1)
    have hu_err : |((1 : ℝ) / (x : ℝ) + (1 : ℝ) / (y : ℝ)) - αs| ≤ 2 / M ^ 2 := by
      have hαs_eq : αs = s / M + t / M := by
        have : s / M + t / M = A / M := by rw [← add_div, hst_sum]
        rw [this]
        have hM_ne : M ≠ 0 := ne_of_gt hM_pos
        dsimp [A]
        field_simp [hM_ne]
      rw [hαs_eq]
      have hre : ((1 : ℝ) / (x : ℝ) + (1 : ℝ) / (y : ℝ)) - (s / M + t / M) =
          ((1 : ℝ) / (x : ℝ) - s / M) + ((1 : ℝ) / (y : ℝ) - t / M) := by ring
      rw [hre]
      calc |((1 : ℝ) / (x : ℝ) - s / M) + ((1 : ℝ) / (y : ℝ) - t / M)|
          ≤ |(1 : ℝ) / (x : ℝ) - s / M| + |(1 : ℝ) / (y : ℝ) - t / M| := abs_add_le _ _
        _ ≤ 1 / M ^ 2 + 1 / M ^ 2 := add_le_add hs_u ht_u
        _ = 2 / M ^ 2 := by ring
    have hv_err :
        |((1 : ℝ) / ((x : ℝ) * ((x : ℝ) - 1)) + (1 : ℝ) / ((y : ℝ) * ((y : ℝ) - 1))) - βs| ≤
          8 / M ^ 3 := by
      have hβs_eq : βs = s ^ 2 / M ^ 2 + t ^ 2 / M ^ 2 := by
        have : s ^ 2 / M ^ 2 + t ^ 2 / M ^ 2 = B / M ^ 2 := by rw [← add_div, hst_sq]
        rw [this]
        have hM_ne : M ≠ 0 := ne_of_gt hM_pos
        dsimp [B]
        field_simp [hM_ne]
      rw [hβs_eq]
      have hre : ((1 : ℝ) / ((x : ℝ) * ((x : ℝ) - 1)) + (1 : ℝ) / ((y : ℝ) * ((y : ℝ) - 1))) -
            (s ^ 2 / M ^ 2 + t ^ 2 / M ^ 2) =
          ((1 : ℝ) / ((x : ℝ) * ((x : ℝ) - 1)) - s ^ 2 / M ^ 2) +
            ((1 : ℝ) / ((y : ℝ) * ((y : ℝ) - 1)) - t ^ 2 / M ^ 2) := by ring
      rw [hre]
      calc |((1 : ℝ) / ((x : ℝ) * ((x : ℝ) - 1)) - s ^ 2 / M ^ 2) +
              ((1 : ℝ) / ((y : ℝ) * ((y : ℝ) - 1)) - t ^ 2 / M ^ 2)|
          ≤ |(1 : ℝ) / ((x : ℝ) * ((x : ℝ) - 1)) - s ^ 2 / M ^ 2| +
              |(1 : ℝ) / ((y : ℝ) * ((y : ℝ) - 1)) - t ^ 2 / M ^ 2| := abs_add_le _ _
        _ ≤ 4 / M ^ 3 + 4 / M ^ 3 := add_le_add hs_v ht_v
        _ = 8 / M ^ 3 := by ring
    have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
    have hM3_pos : 0 < M ^ 3 := pow_pos hM_pos 3
    have hM'2_pos : 0 < M' ^ 2 := sq_pos_of_pos hM'_pos
    have hu_small : 2 / M ^ 2 ≤ (5 : ℝ) / (100 * M') := by
      rw [div_le_div_iff₀ hM2_pos (by linarith only [hM'_pos])]
      linarith only [hsq]
    have hv_small : 8 / M ^ 3 ≤ (25 : ℝ) / (1000 * M' ^ 2) := by
      rw [div_le_div_iff₀ hM3_pos (by linarith only [hM'2_pos])]
      linarith only [hcube]
    have hu_bounds := abs_le.mp (le_trans hu_err hu_small)
    have hv_bounds := abs_le.mp (le_trans hv_err hv_small)
    dsimp only [αs, βs] at hu_bounds hv_bounds
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : (9 : ℝ) / (10 * M') = (95 : ℝ) / (100 * M') - (5 : ℝ) / (100 * M') := by ring
      linarith only [hu_bounds.2, h1]
    · have h1 : (1 : ℝ) / M' = (95 : ℝ) / (100 * M') + (5 : ℝ) / (100 * M') := by ring
      linarith only [hu_bounds.1, h1]
    · have h1 : (60 : ℝ) / (100 * M' ^ 2) =
          (625 : ℝ) / (1000 * M' ^ 2) - (25 : ℝ) / (1000 * M' ^ 2) := by ring
      linarith only [hv_bounds.2, h1]
    · have h1 : (65 : ℝ) / (100 * M' ^ 2) =
          (625 : ℝ) / (1000 * M' ^ 2) + (25 : ℝ) / (1000 * M' ^ 2) := by ring
      linarith only [hv_bounds.1, h1]

/-- State at stage $k$: remaining targets $(\alpha, \beta)$ satisfying `InBox k α β`. -/
private structure Stage (k : ℕ) where
  α : ℝ
  β : ℝ
  hin : InBox k α β

/-- Chosen pair $(x_k, y_k)$ and next stage from a given stage $k$. -/
private noncomputable def nextPair {k : ℕ} (s : Stage k) :
    { p : ℕ × ℕ //
      scale k ≤ p.1 ∧ p.1 ≤ 2 * scale k ∧ 3 * scale k ≤ p.2 ∧ p.2 ≤ 12 * scale k ∧
      InBox (k + 1)
        (s.α - ((1 : ℝ) / (p.1 : ℝ) + (1 : ℝ) / (p.2 : ℝ)))
        (s.β - ((1 : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 1)) +
          (1 : ℝ) / ((p.2 : ℝ) * ((p.2 : ℝ) - 1)))) } :=
  let h := box_step k s.α s.β s.hin
  let x := Classical.choose h
  let hy := Classical.choose_spec h
  let y := Classical.choose hy
  ⟨(x, y), Classical.choose_spec hy⟩

/-- Initial rational targets $q_1 = \frac{19}{20 \cdot 2^{40}}$ and
$q_2 = \frac{625}{1000 \cdot 2^{80}}$. -/
private def q1 : ℚ := 19 / (20 * 2 ^ 40)
private def q2 : ℚ := 625 / (1000 * 2 ^ 80)

private lemma init_inBox : InBox 0 (q1 : ℝ) (q2 : ℝ) := by
  unfold InBox q1 q2 scale
  norm_num

/-- Recursive sequence of stages starting from $(q_1, q_2)$. -/
private noncomputable def stageSeq : (k : ℕ) → Stage k
  | 0 => ⟨(q1 : ℝ), (q2 : ℝ), init_inBox⟩
  | k + 1 =>
    let p := nextPair (stageSeq k)
    ⟨(stageSeq k).α - ((1 : ℝ) / (p.1.1 : ℝ) + (1 : ℝ) / (p.1.2 : ℝ)),
     (stageSeq k).β - ((1 : ℝ) / ((p.1.1 : ℝ) * ((p.1.1 : ℝ) - 1)) +
       (1 : ℝ) / ((p.1.2 : ℝ) * ((p.1.2 : ℝ) - 1))),
     p.2.2.2.2.2⟩

private noncomputable def xSeq (k : ℕ) : ℕ := (nextPair (stageSeq k)).1.1
private noncomputable def ySeq (k : ℕ) : ℕ := (nextPair (stageSeq k)).1.2

private lemma xSeq_ge (k : ℕ) : scale k ≤ xSeq k := (nextPair (stageSeq k)).2.1
private lemma xSeq_le (k : ℕ) : xSeq k ≤ 2 * scale k := (nextPair (stageSeq k)).2.2.1
private lemma ySeq_ge (k : ℕ) : 3 * scale k ≤ ySeq k := (nextPair (stageSeq k)).2.2.2.1
private lemma ySeq_le (k : ℕ) : ySeq k ≤ 12 * scale k := (nextPair (stageSeq k)).2.2.2.2.1

/-- Interleaved sequence $a_{2k} = x_k$, $a_{2k+1} = y_k$. -/
private noncomputable def aSeq (n : ℕ) : ℕ :=
  if n % 2 = 0 then xSeq (n / 2) else ySeq (n / 2)

private lemma aSeq_even (k : ℕ) : aSeq (2 * k) = xSeq k := by
  simp [aSeq]

private lemma aSeq_odd (k : ℕ) : aSeq (2 * k + 1) = ySeq k := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [aSeq, h1, h2]

private lemma aSeq_strictMono : StrictMono aSeq := by
  apply strictMono_nat_of_lt_succ
  intro n
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega, aSeq_even, aSeq_odd]
    have h1 := xSeq_le k
    have h2 := ySeq_ge k
    have h3 : 0 < scale k := lt_of_lt_of_le (by positivity) (scale_ge k)
    omega
  · rw [aSeq_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, aSeq_even]
    have h1 := ySeq_le k
    have h2 := xSeq_ge (k + 1)
    have h3 : 4096 * scale k ≤ scale (k + 1) := by
      have := scale_step_ge k
      exact_mod_cast this
    have h4 : 0 < scale k := lt_of_lt_of_le (by positivity) (scale_ge k)
    omega

private lemma aSeq_ge_scale (n : ℕ) : scale (n / 2) ≤ aSeq n := by
  by_cases h : n % 2 = 0
  · simp [aSeq, h, xSeq_ge]
  · simp only [aSeq, h, ↓reduceIte]
    have := ySeq_ge (n / 2)
    omega

private lemma aSeq_ge_two (n : ℕ) : 2 ≤ aSeq n := by
  have h1 := aSeq_ge_scale n
  have h2 := scale_ge (n / 2)
  omega

private lemma partial_sum_u (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k), (1 : ℝ) / (aSeq i : ℝ) = (q1 : ℝ) - (stageSeq k).α := by
  induction k with
  | zero => simp [stageSeq]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, aSeq_even, aSeq_odd]
    change (q1 : ℝ) - (stageSeq k).α + (1 : ℝ) / (xSeq k : ℝ) + (1 : ℝ) / (ySeq k : ℝ) =
      (q1 : ℝ) - ((stageSeq k).α - ((1 : ℝ) / (xSeq k : ℝ) + (1 : ℝ) / (ySeq k : ℝ)))
    ring

private lemma partial_sum_v (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k), (1 : ℝ) / ((aSeq i : ℝ) * ((aSeq i : ℝ) - 1)) =
      (q2 : ℝ) - (stageSeq k).β := by
  induction k with
  | zero => simp [stageSeq]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, aSeq_even, aSeq_odd]
    change (q2 : ℝ) - (stageSeq k).β +
        (1 : ℝ) / ((xSeq k : ℝ) * ((xSeq k : ℝ) - 1)) +
        (1 : ℝ) / ((ySeq k : ℝ) * ((ySeq k : ℝ) - 1)) =
      (q2 : ℝ) - ((stageSeq k).β -
        ((1 : ℝ) / ((xSeq k : ℝ) * ((xSeq k : ℝ) - 1)) +
          (1 : ℝ) / ((ySeq k : ℝ) * ((ySeq k : ℝ) - 1))))
    ring

private lemma tendsto_inv_scale :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / (scale k : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat)
  have h1 : (k + 1 : ℕ) ≤ scale k := by
    unfold scale
    have : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have : 2 ^ (k + 1) ≤ 2 ^ (k ^ 2 + 11 * k + 40) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2 : ((k : ℝ) + 1) ≤ (scale k : ℝ) := by exact_mod_cast h1
  exact one_div_le_one_div_of_le (by positivity) h2

private lemma hasSum_of_even_partial_sums {f : ℕ → ℝ} {L : ℝ} (hf : ∀ n, 0 ≤ f n)
    (heven : Tendsto (fun k ↦ ∑ i ∈ Finset.range (2 * k), f i) atTop (𝓝 L)) :
    HasSum f L := by
  rw [hasSum_iff_tendsto_nat_of_nonneg hf]
  have hmono : Monotone (fun n ↦ ∑ i ∈ Finset.range n, f i) := by
    intro m n hmn
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) (fun i _ _ ↦ hf i)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 heven) (L - a) (by linarith)
    rw [eventually_atTop]
    refine ⟨2 * K, fun n hn ↦ ?_⟩
    have hdist := hK K le_rfl
    rw [Real.dist_eq, abs_lt] at hdist
    have hle : ∑ i ∈ Finset.range (2 * K), f i ≤ ∑ i ∈ Finset.range n, f i := hmono hn
    linarith
  · obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 heven) (b - L) (by linarith)
    rw [eventually_atTop]
    refine ⟨0, fun n _ ↦ ?_⟩
    set k := max K (n + 1)
    have hdist := hK k (le_max_left _ _)
    rw [Real.dist_eq, abs_lt] at hdist
    have hle : ∑ i ∈ Finset.range n, f i ≤ ∑ i ∈ Finset.range (2 * k), f i :=
      hmono (by omega)
    linarith

private lemma hasSum_u : HasSum (fun n ↦ (1 : ℝ) / (aSeq n : ℝ)) (q1 : ℝ) := by
  apply hasSum_of_even_partial_sums (fun n ↦ by positivity)
  have heq : (fun k ↦ ∑ i ∈ Finset.range (2 * k), (1 : ℝ) / (aSeq i : ℝ)) =
      (fun k ↦ (q1 : ℝ) - (stageSeq k).α) := funext partial_sum_u
  rw [heq]
  have hα0 : Tendsto (fun k ↦ (stageSeq k).α) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ le_trans (by positivity) (stageSeq k).hin.1)
      (fun k ↦ (stageSeq k).hin.2.1) tendsto_inv_scale
  simpa using tendsto_const_nhds.sub hα0

private lemma hasSum_v :
    HasSum (fun n ↦ (1 : ℝ) / ((aSeq n : ℝ) * ((aSeq n : ℝ) - 1))) (q2 : ℝ) := by
  apply hasSum_of_even_partial_sums (fun n ↦ by
    have h2 : (2 : ℝ) ≤ (aSeq n : ℝ) := by exact_mod_cast aSeq_ge_two n
    have h1 : (0 : ℝ) < (aSeq n : ℝ) - 1 := by linarith
    positivity)
  have heq : (fun k ↦ ∑ i ∈ Finset.range (2 * k), (1 : ℝ) / ((aSeq i : ℝ) * ((aSeq i : ℝ) - 1))) =
      (fun k ↦ (q2 : ℝ) - (stageSeq k).β) := funext partial_sum_v
  rw [heq]
  have hβ0 : Tendsto (fun k ↦ (stageSeq k).β) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ le_trans (by positivity) (stageSeq k).hin.2.2.1)
      (fun k ↦ ?_) tendsto_inv_scale
    have h1 := (stageSeq k).hin.2.2.2
    have hM_ge : (1 : ℝ) ≤ (scale k : ℝ) := by
      have := scale_ge k
      have h2 : (2 : ℝ) ^ 40 ≤ (scale k : ℝ) := by exact_mod_cast this
      linarith
    have hM_pos : 0 < (scale k : ℝ) := scale_pos k
    have h2 : (65 : ℝ) / (100 * (scale k : ℝ) ^ 2) ≤ 1 / (scale k : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hM_pos]
      nlinarith
    exact le_trans h1 h2
  simpa using tendsto_const_nhds.sub hβ0

private lemma hasSum_shifted :
    HasSum (fun n : {n : ℕ // aSeq n ≠ 1} ↦ (1 : ℝ) / ((aSeq n : ℝ) - 1)) ((q1 + q2 : ℚ) : ℝ) := by
  have hsum : HasSum (fun n ↦ (1 : ℝ) / ((aSeq n : ℝ) - 1)) ((q1 + q2 : ℚ) : ℝ) := by
    have hadd := hasSum_u.add hasSum_v
    push_cast
    refine hadd.congr_fun fun n ↦ ?_
    have h2 : (2 : ℝ) ≤ (aSeq n : ℝ) := by exact_mod_cast aSeq_ge_two n
    have ha0 : (aSeq n : ℝ) ≠ 0 := by linarith
    have ha1 : (aSeq n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hne : ∀ n, aSeq n ≠ 1 := fun n ↦ by have := aSeq_ge_two n; omega
  exact (Equiv.hasSum_iff (Equiv.subtypeUnivEquiv hne)).2 hsum

private lemma aSeq_super_exponential :
    Tendsto (fun n : ℕ ↦ (aSeq n : ℝ) ^ (1 / (n : ℝ))) atTop atTop := by
  have hbase : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) / 4)) atTop atTop := by
    have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / 4) atTop atTop :=
      Tendsto.atTop_div_const (by norm_num) tendsto_natCast_atTop_atTop
    exact (tendsto_rpow_atTop_of_base_gt_one (2 : ℝ) (by norm_num)).comp hdiv
  refine tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set e : ℕ := (n / 2) ^ 2 + 11 * (n / 2) + 40
  have hexp : n ^ 2 ≤ 4 * e := by
    have hdiv : 2 * (n / 2) + 1 ≥ n := by omega
    dsimp [e]
    nlinarith
  have hpow_nat : 2 ^ e ≤ aSeq n := aSeq_ge_scale n
  have hpow_real : (2 : ℝ) ^ (((n : ℝ) ^ 2) / 4) ≤ (aSeq n : ℝ) := by
    have h1 : (2 : ℝ) ^ (((n : ℝ) ^ 2) / 4) ≤ (2 : ℝ) ^ (e : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hexp_r : (n : ℝ) ^ 2 ≤ 4 * (e : ℝ) := by exact_mod_cast hexp
      linarith
    have h2 : (2 : ℝ) ^ (e : ℝ) ≤ (aSeq n : ℝ) := by
      rw [Real.rpow_natCast]
      have h3 : ((2 ^ e : ℕ) : ℝ) ≤ (aSeq n : ℝ) := Nat.cast_le.mpr hpow_nat
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h3
    exact le_trans h1 h2
  have h4 : ((2 : ℝ) ^ (((n : ℝ) ^ 2) / 4)) ^ (1 / (n : ℝ)) ≤ (aSeq n : ℝ) ^ (1 / (n : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hpow_real (by positivity)
  have h5 : ((2 : ℝ) ^ (((n : ℝ) ^ 2) / 4)) ^ (1 / (n : ℝ)) = (2 : ℝ) ^ ((n : ℝ) / 4) := by
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
  linarith

end Proof

/-- Erdős believed $a_n^{1/n}\to\infty$ to be possible.
This follows from the doubly exponential construction of Kovač and Tao [KoTa24]. -/
theorem erdos_265.variants.super_exponential :
    ∃ a : ℕ → ℕ, IsRationalPairSequence a ∧
      Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop atTop :=
  ⟨aSeq,
   ⟨aSeq_strictMono,
    le_trans (by norm_num) (aSeq_ge_two 0),
    ⟨q1, hasSum_u⟩,
    ⟨q1 + q2, hasSum_shifted⟩⟩,
   aSeq_super_exponential⟩

end Erdos265
