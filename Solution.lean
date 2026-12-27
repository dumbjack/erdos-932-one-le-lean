/-
Copyright 2026 Hong Haomiao (洪浩淼, @dumbjack).
Formalized by Gemini Neon.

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

namespace Set

@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Erdos932

section

/-! ### Part 1: Elementary Chebyshev Lower Bound on $\pi(X)$ and Upper Bound on $p_N$ -/

/-- The central binomial coefficient satisfies $4^m \le (2m + 1) \binom{2m}{m}$. -/
private lemma four_pow_le_mul_centralBinom (m : ℕ) :
    4 ^ m ≤ (2 * m + 1) * Nat.choose (2 * m) m := by
  have h4 : 4 ^ m = 2 ^ (2 * m) := by
    rw [pow_mul]
    norm_num
  rw [h4, ← Nat.sum_range_choose (2 * m)]
  calc
    ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k
        ≤ ∑ _k ∈ Finset.range (2 * m + 1), (2 * m).choose m := by
          refine Finset.sum_le_sum fun k _ => ?_
          simpa using Nat.choose_le_middle k (2 * m)
    _ = (2 * m + 1) * (2 * m).choose m := by
          simp

/-- For $m \ge 3$, $2m + 1 \le 2^m$. -/
private lemma two_mul_add_one_le_two_pow {m : ℕ} (hm : 3 ≤ m) :
    2 * m + 1 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2 : 2 ≤ 2 ^ k := by
      have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    calc
      2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih h2
      _ = 2 ^ (k + 1) := by ring

/-- For $m \ge 3$, $2^m \le \binom{2m}{m}$. -/
private lemma two_pow_le_centralBinom {m : ℕ} (hm : 3 ≤ m) :
    2 ^ m ≤ Nat.choose (2 * m) m := by
  have h1 := four_pow_le_mul_centralBinom m
  have h2 := two_mul_add_one_le_two_pow hm
  have h3 : 2 ^ m * 2 ^ m ≤ 2 ^ m * Nat.choose (2 * m) m := by
    calc
      2 ^ m * 2 ^ m = 4 ^ m := by rw [← mul_pow]; norm_num
      _ ≤ (2 * m + 1) * Nat.choose (2 * m) m := h1
      _ ≤ 2 ^ m * Nat.choose (2 * m) m := Nat.mul_le_mul_right _ h2
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

/-- Every prime power dividing $\binom{2m}{m}$ is at most $2m$. -/
private lemma prime_pow_factorization_centralBinom_le {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    p ^ ((Nat.choose (2 * m) m).factorization p) ≤ 2 * m := by
  have : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
  have hfac : (Nat.choose (2 * m) m).factorization p = multiplicity p (Nat.choose (2 * m) m) :=
    Nat.factorization_def _ hp
  rw [hfac]
  have hle_log : multiplicity p (Nat.choose (2 * m) m) ≤ Nat.log p (2 * m) := by
    have hmul : Nat.choose (2 * m) m * (m.factorial * m.factorial) = (2 * m).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      have hsub : 2 * m - m = m := by omega
      rw [hsub] at h
      linarith [h]
    have hch_ne : Nat.choose (2 * m) m ≠ 0 := hpos.ne'
    have hmf_ne : m.factorial ≠ 0 := Nat.factorial_ne_zero m
    have hval := congrArg (multiplicity p) hmul
    rw [Nat.multiplicity_mul hch_ne (mul_ne_zero hmf_ne hmf_ne),
        Nat.multiplicity_mul hmf_ne hmf_ne] at hval
    have hL2 := multiplicity_factorial (p := p) (n := 2 * m) (b := Nat.log p (2 * m) + 1)
      (Nat.lt_succ_self _)
    have hL1 := multiplicity_factorial (p := p) (n := m) (b := Nat.log p (2 * m) + 1)
      (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))
    have hsum :
        ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * m) + 1), (2 * m) / p ^ i
          ≤ (∑ i ∈ Finset.Ico 1 (Nat.log p (2 * m) + 1), 1)
            + 2 * ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * m) + 1), m / p ^ i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hd : 0 < p ^ i := pow_pos hp.pos i
      have hrem : 2 * m < (2 * (m / p ^ i) + 2) * p ^ i := by
        have hlt := Nat.lt_div_mul_add (a := m) hd
        have : m + 1 ≤ (m / p ^ i + 1) * p ^ i := by
          have : m < (m / p ^ i + 1) * p ^ i := by
            rw [add_mul, one_mul]
            exact hlt
          omega
        nlinarith
      have hdiv : (2 * m) / p ^ i < 2 * (m / p ^ i) + 2 :=
        (Nat.div_lt_iff_lt_mul hd).2 hrem
      omega
    have hcard : (∑ _i ∈ Finset.Ico 1 (Nat.log p (2 * m) + 1), (1 : ℕ)) = Nat.log p (2 * m) := by
      simp
    rw [hcard] at hsum
    omega
  exact (Nat.pow_le_pow_right hp.pos hle_log).trans (Nat.pow_log_le_self p (by omega))

/-- The finite set of primes in `[1, X]`. -/
private def primesUpTo (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter Nat.Prime

/-- Every prime factor of $\binom{2m}{m}$ is at most $2m$. -/
private lemma primeFactors_centralBinom_subset (m : ℕ) :
    (Nat.choose (2 * m) m).primeFactors ⊆ primesUpTo (2 * m) := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  rcases hp with ⟨hprime, hdvd, _⟩
  rw [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨hprime.one_lt.le, ?_⟩, hprime⟩
  have hdvd_fac : p ∣ (2 * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    exact dvd_trans hdvd ⟨m.factorial * (2 * m - m).factorial, by linarith⟩
  exact hprime.dvd_factorial.mp hdvd_fac

/-- For $m \ge 3$, $2^m \le (2m)^{\pi(2m)}$. -/
private lemma two_pow_le_pow_primesUpTo {m : ℕ} (hm : 3 ≤ m) :
    2 ^ m ≤ (2 * m) ^ (primesUpTo (2 * m)).card := by
  have h1 := two_pow_le_centralBinom hm
  have hpos : (Nat.choose (2 * m) m) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hprod : Nat.choose (2 * m) m =
      ∏ p ∈ (Nat.choose (2 * m) m).primeFactors,
        p ^ ((Nat.choose (2 * m) m).factorization p) := by
    simpa [Finsupp.prod] using (Nat.prod_factorization_pow_eq_self hpos).symm
  calc
    2 ^ m ≤ Nat.choose (2 * m) m := h1
    _ = ∏ p ∈ (Nat.choose (2 * m) m).primeFactors,
          p ^ ((Nat.choose (2 * m) m).factorization p) := hprod
    _ ≤ ∏ _p ∈ (Nat.choose (2 * m) m).primeFactors, (2 * m) := by
          refine Finset.prod_le_prod fun p hp => ?_
          exact prime_pow_factorization_centralBinom_le (Nat.prime_of_mem_primeFactors hp) (by omega)
    _ ≤ ∏ _p ∈ primesUpTo (2 * m), (2 * m) := by
          refine Finset.prod_le_prod_of_subset_of_one_le
            (primeFactors_centralBinom_subset m) (fun _ _ _ => by omega)
    _ = (2 * m) ^ (primesUpTo (2 * m)).card := by simp

/-- Elementary Chebyshev lower bound: for $X \ge 6$, $\pi(X) \ge X / (6 \log X)$. -/
private lemma primesUpTo_card_lower {X : ℕ} (hX : 6 ≤ X) :
    (X : ℝ) / (6 * Real.log X) ≤ ((primesUpTo X).card : ℝ) := by
  set m := X / 2 with hm_def
  have hm3 : 3 ≤ m := by omega
  have h2m_le : 2 * m ≤ X := Nat.mul_div_le X 2
  have hX_le_3m : X ≤ 3 * m := by omega
  have hsub : primesUpTo (2 * m) ⊆ primesUpTo X := by
    intro p hp
    simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans h2m_le⟩, hp.2⟩
  have hcard_le : (primesUpTo (2 * m)).card ≤ (primesUpTo X).card :=
    Finset.card_le_card hsub
  have hpow : (2 : ℝ) ^ m ≤ ((2 * m : ℕ) : ℝ) ^ (primesUpTo (2 * m)).card := by
    exact_mod_cast two_pow_le_pow_primesUpTo hm3
  have hlog : (m : ℝ) * Real.log 2 ≤ ((primesUpTo (2 * m)).card : ℝ) * Real.log (2 * m : ℕ) := by
    have h1 := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow, Real.log_pow] at h1
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hlt : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp 1 < 4 := by
        linarith [Real.exp_one_lt_d9]
      have hsq' : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        exact hsq
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have := Real.log_lt_log (Real.exp_pos _) hlt
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlog2m_le : Real.log (2 * m : ℕ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < 2 * m by omega)) (by exact_mod_cast h2m_le)
  have hm_real : (X : ℝ) / 3 ≤ (m : ℝ) := by
    have : (X : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hX_le_3m
    linarith
  have hstep : (X : ℝ) / 6 ≤ ((primesUpTo X).card : ℝ) * Real.log (X : ℝ) := by
    calc
      (X : ℝ) / 6 = ((X : ℝ) / 3) * (1 / 2) := by ring
      _ ≤ (m : ℝ) * Real.log 2 := by
            have hm_nn : (0 : ℝ) ≤ m := by positivity
            nlinarith
      _ ≤ ((primesUpTo (2 * m)).card : ℝ) * Real.log (2 * m : ℕ) := hlog
      _ ≤ ((primesUpTo X).card : ℝ) * Real.log (X : ℝ) := by
            have hc : ((primesUpTo (2 * m)).card : ℝ) ≤ ((primesUpTo X).card : ℝ) := by
              exact_mod_cast hcard_le
            have hlog2m_nn : 0 ≤ Real.log (2 * m : ℕ) :=
              Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * m by omega))
            nlinarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- If there are at least $N + 1$ primes up to $X$, then the $N$-th prime satisfies $p_N \le X$. -/
private lemma nth_prime_le_of_card_gt {N X : ℕ} (h : N < (primesUpTo X).card) :
    Nat.nth Nat.Prime N ≤ X := by
  by_contra hlt
  push Not at hlt
  have hsub : primesUpTo X ⊆ (Finset.range N).image (Nat.nth Nat.Prime) := by
    intro p hp
    simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
    have hcount := Nat.nth_count hp.2
    rw [Finset.mem_image]
    refine ⟨Nat.count Nat.Prime p, ?_, hcount⟩
    rw [Finset.mem_range]
    by_contra hge
    push Not at hge
    have hmono : Nat.nth Nat.Prime N ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime p) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hge
    rw [hcount] at hmono
    omega
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at hle
  omega

/-- Elementary upper bound $32 \log N \le N$ for $N \ge 256$. -/
private lemma thirtytwo_log_le {N : ℕ} (hN : 256 ≤ N) :
    32 * Real.log (N : ℝ) ≤ (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hsqrt : Real.log (N : ℝ) ≤ 4 * ((N : ℝ) ^ (1 / 4 : ℝ)) := by
    have h1 : Real.log ((N : ℝ) ^ (1 / 4 : ℝ)) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
      Real.log_le_self (by positivity)
    rw [Real.log_rpow hN_pos] at h1
    linarith
  -- Actually even simpler: log(N) = 2 * log(sqrt N) ≤ 2 * sqrt N, and 64 * sqrt N ≤ N for N ≥ 4096.
  -- Let's use N ≥ 256 via log(x) ≤ x / 4 for x ≥ 16? No, 32 * log N ≤ N directly via log(N / 256) ≤ N/256 - 1:
  have hlog256 : Real.log 256 < 6 := by
    have h256 : (256 : ℝ) < Real.exp 6 := by
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h6 : (2.7 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h6
      norm_num at h6 ⊢
      linarith
    have := Real.log_lt_log (by norm_num) h256
    rwa [Real.log_exp] at this
  have hlog_div : Real.log ((N : ℝ) / 256) ≤ (N : ℝ) / 256 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hN_pos.ne' (by norm_num)] at hlog_div
  have hN_real : (256 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith

/-- For all $N \ge 256$, $p_N \le 33 N \log N$. -/
private lemma nth_prime_le_mul_log {N : ℕ} (hN : 256 ≤ N) :
    (Nat.nth Nat.Prime N : ℝ) ≤ 33 * (N : ℝ) * Real.log (N : ℝ) := by
  have hN_real : (256 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN_ge : 5 < Real.log (N : ℝ) := by
    have hlt : Real.exp 5 < (N : ℝ) := by
      have he : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have h5 : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 :=
        pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      rw [← Real.exp_nat_mul] at h5
      norm_num at h5 ⊢
      linarith
    have := Real.log_lt_log (Real.exp_pos _) hlt
    rwa [Real.log_exp] at this
  set X : ℕ := Nat.ceil (32 * (N : ℝ) * Real.log (N : ℝ)) with hX_def
  have hX_ge_real : 32 * (N : ℝ) * Real.log (N : ℝ) ≤ (X : ℝ) := Nat.le_ceil _
  have hX_le_real : (X : ℝ) ≤ 32 * (N : ℝ) * Real.log (N : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hX6 : 6 ≤ X := by
    have : (6 : ℝ) ≤ X := by nlinarith
    exact_mod_cast this
  have hX_le_N2 : (X : ℝ) ≤ (N : ℝ) ^ 2 + 1 := by
    have h32 := thirtytwo_log_le hN
    nlinarith
  have hX_le_N3 : (X : ℝ) ≤ (N : ℝ) ^ 3 := by
    nlinarith
  have hlogX_le : Real.log (X : ℝ) ≤ 3 * Real.log (N : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hX_le_N3
    rwa [Real.log_pow] at h1
  have hlogX_pos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hpi := primesUpTo_card_lower hX6
  have hpi_gt : (N : ℝ) < ((primesUpTo X).card : ℝ) := by
    have hdiv : (32 * (N : ℝ) * Real.log (N : ℝ)) / (18 * Real.log (N : ℝ)) ≤
        (X : ℝ) / (6 * Real.log (X : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hsimp : (32 * (N : ℝ) * Real.log (N : ℝ)) / (18 * Real.log (N : ℝ)) =
        (32 / 18 : ℝ) * (N : ℝ) := by
      field_simp
    linarith
  have hpi_nat : N < (primesUpTo X).card := by exact_mod_cast hpi_gt
  have hpN_le : Nat.nth Nat.Prime N ≤ X := nth_prime_le_of_card_gt hpi_nat
  have hpN_real : (Nat.nth Nat.Prime N : ℝ) ≤ (X : ℝ) := by exact_mod_cast hpN_le
  nlinarith

/-! ### Part 2: Elementary Rankin Bound for Smooth Numbers at $\sigma = 1/2$ -/

/-- The set of $y$-smooth integers in $[1, X]$. -/
private def smoothSet (X y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun m => ∀ p ∈ m.primeFactors, p ≤ y)

/-- Elementary telescoping bound $\sum_{k=1}^{y} 1/\sqrt{k} \le 2 \sqrt{y}$. -/
private lemma sum_inv_sqrt_le (y : ℕ) :
    ∑ k ∈ Finset.Icc 1 y, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (y : ℝ) := by
  induction y with
  | zero => simp
  | succ y ih =>
    have hIcc : Finset.Icc 1 (y + 1) = insert (y + 1) (Finset.Icc 1 y) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : 1 / Real.sqrt ((y + 1 : ℕ) : ℝ) + 2 * Real.sqrt (y : ℝ) ≤
        2 * Real.sqrt ((y + 1 : ℕ) : ℝ) := by
      have hs1 : 0 < Real.sqrt ((y + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [← sub_nonneg]
      have hmul : 0 ≤ (2 * Real.sqrt ((y + 1 : ℕ) : ℝ) -
          (1 / Real.sqrt ((y + 1 : ℕ) : ℝ) + 2 * Real.sqrt (y : ℝ))) *
          Real.sqrt ((y + 1 : ℕ) : ℝ) := by
        have hsq : Real.sqrt ((y + 1 : ℕ) : ℝ) * Real.sqrt ((y + 1 : ℕ) : ℝ) =
            ((y + 1 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
        have hamgm : 2 * Real.sqrt (y : ℝ) * Real.sqrt ((y + 1 : ℕ) : ℝ) ≤
            (y : ℝ) + ((y + 1 : ℕ) : ℝ) := by
          have hnn : 0 ≤ (Real.sqrt (y : ℝ) - Real.sqrt ((y + 1 : ℕ) : ℝ)) ^ 2 := sq_nonneg _
          have hsy : Real.sqrt (y : ℝ) * Real.sqrt (y : ℝ) = (y : ℝ) :=
            Real.mul_self_sqrt (by positivity)
          nlinarith
        have hdiv : (1 / Real.sqrt ((y + 1 : ℕ) : ℝ)) * Real.sqrt ((y + 1 : ℕ) : ℝ) = 1 :=
          div_mul_cancel₀ 1 hs1.ne'
        push_cast at hsq hamgm hdiv ⊢
        nlinarith
      exact nonneg_of_mul_nonneg_left hmul hs1
    linarith

/-- For every prime $p$, $\frac{1}{1 - 1/\sqrt{p}} \le \exp(4 / \sqrt{p})$. -/
private lemma inv_one_sub_inv_sqrt_le_exp {p : ℕ} (hp : p.Prime) :
    (1 - 1 / Real.sqrt (p : ℝ))⁻¹ ≤ Real.exp (4 / Real.sqrt (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hsp : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hle34 : 1 / Real.sqrt (p : ℝ) ≤ 3 / 4 := by
    rw [div_le_div_iff₀ hsp (by norm_num)]
    have h16 : (16 : ℝ) ≤ 9 * (p : ℝ) := by linarith
    have hsq : (4 : ℝ) ^ 2 ≤ (3 * Real.sqrt (p : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    nlinarith
  have hden : (1 / 4 : ℝ) ≤ 1 - 1 / Real.sqrt (p : ℝ) := by linarith
  have hden_pos : 0 < 1 - 1 / Real.sqrt (p : ℝ) := by linarith
  have h1 : (1 - 1 / Real.sqrt (p : ℝ))⁻¹ ≤ 1 + 4 / Real.sqrt (p : ℝ) := by
    rw [inv_eq_one_div, div_le_iff₀ hden_pos]
    have hstep : 1 / Real.sqrt (p : ℝ) ≤ (4 / Real.sqrt (p : ℝ)) * (1 - 1 / Real.sqrt (p : ℝ)) :=
      calc
        1 / Real.sqrt (p : ℝ) = (4 / Real.sqrt (p : ℝ)) * (1 / 4) := by ring
        _ ≤ (4 / Real.sqrt (p : ℝ)) * (1 - 1 / Real.sqrt (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
    linarith
  exact h1.trans (by linarith [Real.add_one_le_exp (4 / Real.sqrt (p : ℝ))])

/-- Rankin's Euler-product bound at $\sigma = 1/2$ for $y$-smooth integers in $[1, X]$. -/
private lemma smooth_inv_sqrt_sum_le_prod (X y : ℕ) :
    ∑ m ∈ smoothSet X y, (1 : ℝ) / Real.sqrt (m : ℝ) ≤
      ∏ p ∈ primesUpTo y, (1 - 1 / Real.sqrt (p : ℝ))⁻¹ := by
  -- Step 1: Bound the sum over smoothSet X y by the finite Euler product up to exponent X.
  have hfinite :
      ∑ m ∈ smoothSet X y, (1 : ℝ) / Real.sqrt (m : ℝ) ≤
        ∏ p ∈ primesUpTo y, ∑ k ∈ Finset.range (X + 1), (1 / Real.sqrt (p : ℝ)) ^ k := by
    rw [Finset.prod_sum]
    let g : ℕ → (∀ p ∈ primesUpTo y, ℕ) := fun m p _ => m.factorization p
    have hg_mem : ∀ m ∈ smoothSet X y,
        g m ∈ (primesUpTo y).pi (fun _ => Finset.range (X + 1)) := by
      intro m hm
      rw [Finset.mem_pi]
      intro p hp
      rw [Finset.mem_range]
      simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc] at hm
      simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
      have hm_pos : 0 < m := by omega
      have hpow_le : p ^ (m.factorization p) ≤ m :=
        Nat.le_of_dvd hm_pos (Nat.ordProj_dvd m p)
      have hlt : m.factorization p < p ^ (m.factorization p) :=
        Nat.lt_pow_self hp.2.one_lt
      dsimp only [g]
      omega
    have hg_inj : Set.InjOn g (smoothSet X y : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_coe, smoothSet, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
      have hfac_eq : m₁.factorization = m₂.factorization := by
        ext p
        by_cases hp : p ∈ primesUpTo y
        · exact congrFun (congrFun heq p) hp
        · have h1 : m₁.factorization p = 0 := by
            by_contra hne
            have hmem : p ∈ m₁.primeFactors := by
              rw [Nat.mem_primeFactors_of_ne_zero (by omega)]
              exact ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne),
                (Nat.Prime.dvd_iff_one_le_factorization
                  (Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne))
                  (by omega)).mpr (Nat.one_le_iff_ne_zero.mpr hne)⟩
            have hle := hm₁.2 p hmem
            have hprime := Nat.prime_of_mem_primeFactors hmem
            exact hp (by simp [primesUpTo, hprime, hprime.one_lt.le, hle])
          have h2 : m₂.factorization p = 0 := by
            by_contra hne
            have hmem : p ∈ m₂.primeFactors := by
              rw [Nat.mem_primeFactors_of_ne_zero (by omega)]
              exact ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne),
                (Nat.Prime.dvd_iff_one_le_factorization
                  (Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne))
                  (by omega)).mpr (Nat.one_le_iff_ne_zero.mpr hne)⟩
            have hle := hm₂.2 p hmem
            have hprime := Nat.prime_of_mem_primeFactors hmem
            exact hp (by simp [primesUpTo, hprime, hprime.one_lt.le, hle])
          rw [h1, h2]
      have h1 := Nat.prod_factorization_pow_eq_self (show m₁ ≠ 0 by omega)
      have h2 := Nat.prod_factorization_pow_eq_self (show m₂ ≠ 0 by omega)
      rw [← h1, ← h2, hfac_eq]
    have hg_val : ∀ m ∈ smoothSet X y,
        ∏ p ∈ (primesUpTo y).attach, (1 / Real.sqrt (p.1 : ℝ)) ^ (g m p.1 p.2) =
          1 / Real.sqrt (m : ℝ) := by
      intro m hm
      simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc] at hm
      have hsub : m.primeFactors ⊆ primesUpTo y := by
        intro p hp
        have hprime := Nat.prime_of_mem_primeFactors hp
        simp [primesUpTo, hprime, hprime.one_lt.le, hm.2 p hp]
      have hprod_nat : ∏ p ∈ primesUpTo y, p ^ (m.factorization p) = m := by
        have h1 : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m := by
          simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self (show m ≠ 0 by omega)
        calc
          ∏ p ∈ primesUpTo y, p ^ (m.factorization p)
              = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
                symm
                refine Finset.prod_subset hsub fun p _ hp_not => ?_
                have : m.factorization p = 0 :=
                  Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
                simp [this]
          _ = m := h1
      have hsqrt_pow : ∀ (x : ℝ) (k : ℕ), 0 ≤ x → Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
        intro x k hx
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih]
      have hprod_real :
          (∏ p ∈ (primesUpTo y).attach, Real.sqrt (p.1 : ℝ) ^ (m.factorization p.1)) =
            Real.sqrt (m : ℝ) := by
        have hcast : ((∏ p ∈ primesUpTo y, p ^ (m.factorization p) : ℕ) : ℝ) = (m : ℝ) :=
          congrArg Nat.cast hprod_nat
        rw [← hcast, Nat.cast_prod, Real.sqrt_prod _ (fun p _ => by positivity)]
        rw [← Finset.prod_attach (primesUpTo y) (fun p => Real.sqrt ((p ^ m.factorization p : ℕ) : ℝ))]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [Nat.cast_pow, hsqrt_pow _ _ (Nat.cast_nonneg _)]
      calc
        ∏ p ∈ (primesUpTo y).attach, (1 / Real.sqrt (p.1 : ℝ)) ^ (g m p.1 p.2)
            = ∏ p ∈ (primesUpTo y).attach, (1 : ℝ) / (Real.sqrt (p.1 : ℝ) ^ (m.factorization p.1)) := by
              refine Finset.prod_congr rfl fun p _ => ?_
              simp [g, one_div, inv_pow]
        _ = 1 / ∏ p ∈ (primesUpTo y).attach, Real.sqrt (p.1 : ℝ) ^ (m.factorization p.1) := by
              rw [Finset.prod_div_distrib, Finset.prod_const_one]
        _ = 1 / Real.sqrt (m : ℝ) := by rw [hprod_real]
    calc
      ∑ m ∈ smoothSet X y, (1 : ℝ) / Real.sqrt (m : ℝ)
          = ∑ m ∈ smoothSet X y,
              ∏ p ∈ (primesUpTo y).attach, (1 / Real.sqrt (p.1 : ℝ)) ^ (g m p.1 p.2) := by
            refine Finset.sum_congr rfl fun m hm => (hg_val m hm).symm
      _ = ∑ f ∈ (smoothSet X y).image g,
              ∏ p ∈ (primesUpTo y).attach, (1 / Real.sqrt (p.1 : ℝ)) ^ (f p.1 p.2) := by
            rw [Finset.sum_image hg_inj]
      _ ≤ ∑ f ∈ (primesUpTo y).pi (fun _ => Finset.range (X + 1)),
              ∏ p ∈ (primesUpTo y).attach, (1 / Real.sqrt (p.1 : ℝ)) ^ (f p.1 p.2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ?_)
            · intro f hf
              rcases Finset.mem_image.mp hf with ⟨m, hm, rfl⟩
              exact hg_mem m hm
            · exact Finset.prod_nonneg fun _ _ => by positivity
  -- Step 2: Bound each finite geometric sum by (1 - 1/sqrt p)⁻¹.
  refine hfinite.trans (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) ?_)
  intro p hp
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
  set r : ℝ := 1 / Real.sqrt (p : ℝ) with hr_def
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by
    rw [hr_def, div_lt_one (Real.sqrt_pos.mpr hp_pos), ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hp.2.one_lt)
  rw [geom_sum_eq hr_lt.ne]
  have hnum : r ^ (X + 1) - 1 = -(1 - r ^ (X + 1)) := by ring
  have hden : r - 1 = -(1 - r) := by ring
  rw [hnum, hden, neg_div_neg_eq, inv_eq_one_div]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  have : 0 ≤ r ^ (X + 1) := by positivity
  linarith

/-- Main Rankin smooth-number upper bound: $\Psi(X, y) \le \sqrt{X} \exp(8 \sqrt{y})$. -/
private lemma smoothSet_card_le (X y : ℕ) :
    ((smoothSet X y).card : ℝ) ≤ Real.sqrt (X : ℝ) * Real.exp (8 * Real.sqrt (y : ℝ)) := by
  have h1 : ((smoothSet X y).card : ℝ) ≤
      Real.sqrt (X : ℝ) * ∑ m ∈ smoothSet X y, (1 : ℝ) / Real.sqrt (m : ℝ) := by
    rw [Finset.mul_sum]
    calc
      ((smoothSet X y).card : ℝ) = ∑ _m ∈ smoothSet X y, (1 : ℝ) := by simp
      _ ≤ ∑ m ∈ smoothSet X y, Real.sqrt (X : ℝ) * (1 / Real.sqrt (m : ℝ)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc] at hm
            have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
            have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
            have hle : Real.sqrt (m : ℝ) ≤ Real.sqrt (X : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast hm.1.2)
            rw [mul_one_div, le_div_iff₀ hsm]
            linarith
  have h2 := smooth_inv_sqrt_sum_le_prod X y
  have h3 : ∏ p ∈ primesUpTo y, (1 - 1 / Real.sqrt (p : ℝ))⁻¹ ≤
      Real.exp (8 * Real.sqrt (y : ℝ)) := by
    calc
      ∏ p ∈ primesUpTo y, (1 - 1 / Real.sqrt (p : ℝ))⁻¹
          ≤ ∏ p ∈ primesUpTo y, Real.exp (4 / Real.sqrt (p : ℝ)) := by
            refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
            · simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
              have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
              have hlt : 1 / Real.sqrt (p : ℝ) < 1 := by
                rw [div_lt_one (Real.sqrt_pos.mpr hp_pos), ← Real.sqrt_one]
                exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hp.2.one_lt)
              exact inv_nonneg.mpr (by linarith)
            · simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
              exact inv_one_sub_inv_sqrt_le_exp hp.2
      _ = Real.exp (∑ p ∈ primesUpTo y, 4 / Real.sqrt (p : ℝ)) := by
            rw [Real.exp_sum]
      _ ≤ Real.exp (8 * Real.sqrt (y : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hsub : primesUpTo y ⊆ Finset.Icc 1 y := Finset.filter_subset _ _
            have hsum_le : ∑ p ∈ primesUpTo y, 4 / Real.sqrt (p : ℝ) ≤
                ∑ k ∈ Finset.Icc 1 y, 4 / Real.sqrt (k : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
            have h4 : ∑ k ∈ Finset.Icc 1 y, 4 / Real.sqrt (k : ℝ) =
                4 * ∑ k ∈ Finset.Icc 1 y, (1 : ℝ) / Real.sqrt (k : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
            linarith [sum_inv_sqrt_le y]
  calc
    ((smoothSet X y).card : ℝ)
        ≤ Real.sqrt (X : ℝ) * ∑ m ∈ smoothSet X y, (1 : ℝ) / Real.sqrt (m : ℝ) := h1
    _ ≤ Real.sqrt (X : ℝ) * ∏ p ∈ primesUpTo y, (1 - 1 / Real.sqrt (p : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (X : ℝ) * Real.exp (8 * Real.sqrt (y : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)

/-! ### Part 3: Combining Large Prime Gaps and Smooth-Number Count -/

/-- The target set of indices $r$ with a $(p_{r+1} - p_r)$-smooth integer in $(p_r, p_{r+1})$. -/
private def targetSet : Set ℕ :=
  { r : ℕ | 1 ≤ (Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime) |>.filter
      (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)).card }

/-- Sum of the first $N$ prime gaps is $p_N - p_0 \le p_N$. -/
private lemma sum_prime_gaps_le (N : ℕ) :
    ∑ r ∈ Finset.range N, (Nat.nth Nat.Prime (r + 1) - Nat.nth Nat.Prime r) ≤
      Nat.nth Nat.Prime N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hmono : Nat.nth Nat.Prime N ≤ Nat.nth Nat.Prime (N + 1) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_succ N)
    omega

/-- Counting indices $r < N$ in `targetSet` with small gap $p_{r+1} - p_r \le y$ via injection into `smoothSet p_N y`. -/
private lemma small_gap_card_le_smoothSet (N y : ℕ) :
    ((Finset.range N).filter (fun r =>
        1 ≤ (Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime) |>.filter
          (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)).card ∧
        r.succ.nth Nat.Prime - r.nth Nat.Prime ≤ y)).card ≤
      (smoothSet (Nat.nth Nat.Prime N) y).card := by
  classical
  set A := (Finset.range N).filter (fun r =>
    1 ≤ (Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime) |>.filter
      (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)).card ∧
    r.succ.nth Nat.Prime - r.nth Nat.Prime ≤ y) with hA_def
  let pick : ℕ → ℕ := fun r =>
    if h : ((Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime)).filter
        (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)).Nonempty
    then h.choose
    else 0
  have hpick_spec : ∀ r ∈ A,
      Nat.nth Nat.Prime r < pick r ∧
      pick r < Nat.nth Nat.Prime (r + 1) ∧
      (pick r).maxPrimeFac < Nat.nth Nat.Prime (r + 1) - Nat.nth Nat.Prime r := by
    intro r hr
    simp only [hA_def, Finset.mem_filter, Finset.mem_range] at hr
    have hne : ((Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime)).filter
        (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)).Nonempty :=
      Finset.card_pos.mp (by omega)
    have hmem : pick r ∈ (Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime)).filter
        (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime) := by
      simp only [pick, hne, ↓reduceDIte]
      exact hne.choose_spec
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hmem
    exact ⟨hmem.1.1, hmem.1.2, hmem.2⟩
  refine Finset.card_le_card_of_injOn pick ?_ ?_
  · intro r hr
    have hspec := hpick_spec r hr
    simp only [Finset.mem_coe, hA_def, Finset.mem_filter, Finset.mem_range, Nat.succ_eq_add_one] at hr
    simp only [Finset.mem_coe, smoothSet, Finset.mem_filter, Finset.mem_Icc]
    have hpr_pos : 1 ≤ Nat.nth Nat.Prime r :=
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r).one_lt.le
    have hle_pN : Nat.nth Nat.Prime (r + 1) ≤ Nat.nth Nat.Prime N :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
    refine ⟨⟨by omega, by omega⟩, fun p hp => ?_⟩
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hle_max : p ≤ (pick r).maxPrimeFac :=
      Nat.le_maxPrimeFac (by omega) hprime hdvd
    omega
  · intro r₁ hr₁ r₂ hr₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hpick_spec r₁ hr₁
      have h2 := hpick_spec r₂ hr₂
      have hmono : Nat.nth Nat.Prime (r₁ + 1) ≤ Nat.nth Nat.Prime r₂ :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hlt
      omega
    · have h1 := hpick_spec r₁ hr₁
      have h2 := hpick_spec r₂ hr₂
      have hmono : Nat.nth Nat.Prime (r₂ + 1) ≤ Nat.nth Nat.Prime r₁ :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hgt
      omega

end

/--
Erdős could show that the density of $r$ such that at least one integer $p_r < m < p_{r+1}$
has all prime factors $< p_{r+1} - p_r$ is $0$.
-/
theorem erdos_932.variants.one_le :
    { r : ℕ | 1 ≤ (Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime) |>.filter
      (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)).card }.HasDensity 0 := by
  classical
  change targetSet.HasDensity 0
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  -- Choose K large enough so that 33 / K < ε / 2.
  set K : ℕ := Nat.ceil (66 / ε) + 1 with hK_def
  have hK_pos : (0 : ℝ) < K := by positivity
  have hK_gt : 66 / ε < (K : ℝ) := by
    have : 66 / ε ≤ Nat.ceil (66 / ε) := Nat.le_ceil _
    push_cast [hK_def]
    linarith
  have h33K : (33 : ℝ) / (K : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hK_pos]
    have : 66 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK_gt
    linarith
  -- Choose T large enough for the smooth-number decay.
  set T : ℝ := max (16 * Real.sqrt (K : ℝ) + 4) (2 * Real.sqrt 33 / ε + 1) with hT_def
  have hT_pos : 0 < T := by
    have : 0 < 16 * Real.sqrt (K : ℝ) + 4 := by positivity
    exact lt_of_lt_of_le this (le_max_left _ _)
  set N₀ : ℕ := max 256 (Nat.ceil (Real.exp (T ^ 2)) + 1) with hN0_def
  refine ⟨N₀, fun N hN => ?_⟩
  have hN256 : 256 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : 0 < N := by omega
  have hN_real_pos : (0 : ℝ) < N := by positivity
  have hN_exp : Real.exp (T ^ 2) < (N : ℝ) := by
    have h1 : Nat.ceil (Real.exp (T ^ 2)) + 1 ≤ N := le_trans (le_max_right _ _) hN
    have h2 : Real.exp (T ^ 2) ≤ (Nat.ceil (Real.exp (T ^ 2)) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (Real.exp (T ^ 2)) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  have hlogN_gt : T ^ 2 < Real.log (N : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hN_exp
    rwa [Real.log_exp] at this
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_trans (sq_pos_of_pos hT_pos) hlogN_gt
  -- Rewrite partialDensity in terms of Finset.range N.
  have hden_ncard : ((Set.univ : Set ℕ) ∩ Set.Iio N).ncard = N := by
    rw [Set.univ_inter]
    have hcoe : (Set.Iio N) = (Finset.range N : Set ℕ) := by
      ext x; simp
    rw [hcoe, Set.ncard_coe_finset, Finset.card_range]
  have hnum_ncard : ((targetSet ∩ Set.univ) ∩ Set.Iio N).ncard =
      ((Finset.range N).filter (fun r =>
        1 ≤ (Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime) |>.filter
          (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)).card)).card := by
    rw [Set.inter_univ]
    have hcoe : (targetSet ∩ Set.Iio N) =
        (((Finset.range N).filter (fun r =>
          1 ≤ (Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime) |>.filter
            (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)).card) : Finset ℕ) : Set ℕ) := by
      ext r
      simp [targetSet, and_comm]
    rw [hcoe, Set.ncard_coe_finset]
  rw [Real.dist_eq, sub_zero, Set.partialDensity, hden_ncard, hnum_ncard]
  rw [abs_of_nonneg (by positivity)]
  -- Split the filtered Finset.range N at threshold y = ⌊K log N⌋.
  set y : ℕ := Nat.floor ((K : ℝ) * Real.log (N : ℝ)) with hy_def
  have hy_le : (y : ℝ) ≤ (K : ℝ) * Real.log (N : ℝ) := Nat.floor_le (by positivity)
  have hy_lt : (K : ℝ) * Real.log (N : ℝ) < (y : ℝ) + 1 := Nat.lt_floor_add_one _
  set A := (Finset.range N).filter (fun r =>
    1 ≤ (Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime) |>.filter
      (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)).card) with hA_def
  set Abig := A.filter (fun r => y < r.succ.nth Nat.Prime - r.nth Nat.Prime) with hAbig_def
  set Asmall := A.filter (fun r => r.succ.nth Nat.Prime - r.nth Nat.Prime ≤ y) with hAsmall_def
  have hcard_split : A.card ≤ Abig.card + Asmall.card := by
    have hsub : A ⊆ Abig ∪ Asmall := by
      intro r hr
      rw [Finset.mem_union]
      by_cases h : r.succ.nth Nat.Prime - r.nth Nat.Prime ≤ y
      · exact Or.inr (Finset.mem_filter.mpr ⟨hr, h⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hr, Nat.lt_of_not_ge h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  -- Upper bound on Abig.card / N.
  have hpN_bound := nth_prime_le_mul_log hN256
  have hbig_bound : (Abig.card : ℝ) / (N : ℝ) < ε / 2 := by
    have hsum_big : Abig.card * (y + 1) ≤ Nat.nth Nat.Prime N := by
      calc
        Abig.card * (y + 1)
            = ∑ _r ∈ Abig, (y + 1) := by simp
        _ ≤ ∑ r ∈ Abig, (r.succ.nth Nat.Prime - r.nth Nat.Prime) := by
              refine Finset.sum_le_sum fun r hr => ?_
              simp only [hAbig_def, Finset.mem_filter] at hr
              omega
        _ ≤ ∑ r ∈ Finset.range N, (r.succ.nth Nat.Prime - r.nth Nat.Prime) := by
              refine Finset.sum_le_sum_of_subset ?_
              intro r hr
              simp only [hAbig_def, hA_def, Finset.mem_filter] at hr
              exact hr.1.1
        _ ≤ Nat.nth Nat.Prime N := sum_prime_gaps_le N
    have hsum_real : (Abig.card : ℝ) * ((K : ℝ) * Real.log (N : ℝ)) ≤
        33 * (N : ℝ) * Real.log (N : ℝ) := by
      have h1 : (Abig.card : ℝ) * ((y : ℝ) + 1) ≤ (Nat.nth Nat.Prime N : ℝ) := by
        exact_mod_cast hsum_big
      have h2 : (Abig.card : ℝ) * ((K : ℝ) * Real.log (N : ℝ)) ≤
          (Abig.card : ℝ) * ((y : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hy_lt.le (Nat.cast_nonneg _)
      linarith
    have hbig_le : (Abig.card : ℝ) / (N : ℝ) ≤ (33 : ℝ) / (K : ℝ) := by
      rw [div_le_div_iff₀ hN_real_pos hK_pos]
      have hmul : ((Abig.card : ℝ) * (K : ℝ)) * Real.log (N : ℝ) ≤
          (33 * (N : ℝ)) * Real.log (N : ℝ) := by linarith
      exact le_of_mul_le_mul_right hmul hlogN_pos
    exact lt_of_le_of_lt hbig_le h33K
  -- Upper bound on Asmall.card / N.
  have hsmall_bound : (Asmall.card : ℝ) / (N : ℝ) < ε / 2 := by
    have hAsmall_eq : Asmall = (Finset.range N).filter (fun r =>
        1 ≤ (Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime) |>.filter
          (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)).card ∧
        r.succ.nth Nat.Prime - r.nth Nat.Prime ≤ y) := by
      ext r
      simp only [hAsmall_def, hA_def, Finset.mem_filter]
      tauto
    have hle_smooth : (Asmall.card : ℝ) ≤ ((smoothSet (Nat.nth Nat.Prime N) y).card : ℝ) := by
      rw [hAsmall_eq]
      exact_mod_cast small_gap_card_le_smoothSet N y
    have hsmooth := smoothSet_card_le (Nat.nth Nat.Prime N) y
    set t : ℝ := Real.sqrt (Real.log (N : ℝ)) with ht_def
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hlogN_pos
    have ht_sq : t ^ 2 = Real.log (N : ℝ) := Real.sq_sqrt hlogN_pos.le
    have ht_gt_T : T < t := by
      have : T ^ 2 < t ^ 2 := by rwa [ht_sq]
      nlinarith
    have ht_ge1 : 16 * Real.sqrt (K : ℝ) + 4 ≤ t :=
      (le_max_left _ _).trans ht_gt_T.le
    have ht_gt2 : 2 * Real.sqrt 33 / ε < t := by
      have : 2 * Real.sqrt 33 / ε + 1 ≤ T := le_max_right _ _
      linarith
    have hsqrt_pN : Real.sqrt (Nat.nth Nat.Prime N : ℝ) ≤
        Real.sqrt 33 * Real.sqrt (N : ℝ) * t := by
      calc
        Real.sqrt (Nat.nth Nat.Prime N : ℝ)
            ≤ Real.sqrt (33 * (N : ℝ) * Real.log (N : ℝ)) := Real.sqrt_le_sqrt hpN_bound
        _ = Real.sqrt (33 * (N : ℝ)) * Real.sqrt (Real.log (N : ℝ)) :=
              Real.sqrt_mul (by positivity) _
        _ = Real.sqrt 33 * Real.sqrt (N : ℝ) * t := by
              rw [Real.sqrt_mul (by norm_num)]
    have hexp_y : Real.exp (8 * Real.sqrt (y : ℝ)) ≤
        Real.exp (8 * Real.sqrt (K : ℝ) * t) := by
      refine Real.exp_le_exp.mpr ?_
      have hy_sqrt : Real.sqrt (y : ℝ) ≤ Real.sqrt (K : ℝ) * t := by
        calc
          Real.sqrt (y : ℝ) ≤ Real.sqrt ((K : ℝ) * Real.log (N : ℝ)) :=
            Real.sqrt_le_sqrt hy_le
          _ = Real.sqrt (K : ℝ) * t := Real.sqrt_mul (by positivity) _
      linarith
    have hsqrtN_eq : Real.sqrt (N : ℝ) = Real.exp (t ^ 2 / 2) := by
      have h1 : Real.exp (t ^ 2) = (N : ℝ) := by rw [ht_sq, Real.exp_log hN_real_pos]
      have h2 : (Real.exp (t ^ 2 / 2)) ^ 2 = (N : ℝ) := by
        rw [← Real.exp_nat_mul]
        have : (2 : ℕ) * (t ^ 2 / 2) = t ^ 2 := by push_cast; ring
        rw [this, h1]
      rw [← h2, Real.sqrt_sq (Real.exp_pos _).le]
    have hdecay : t * Real.exp (8 * Real.sqrt (K : ℝ) * t) / Real.sqrt (N : ℝ) ≤ 1 / t := by
      rw [hsqrtN_eq, div_le_iff₀ (Real.exp_pos _)]
      have hexp_le : t * Real.exp (8 * Real.sqrt (K : ℝ) * t) ≤
          Real.exp (t + 8 * Real.sqrt (K : ℝ) * t) := by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) (Real.exp_pos _).le
      have hquad : t + 8 * Real.sqrt (K : ℝ) * t ≤ t ^ 2 / 2 - t := by
        nlinarith
      have h2 : Real.exp (t + 8 * Real.sqrt (K : ℝ) * t) ≤ Real.exp (t ^ 2 / 2 - t) :=
        Real.exp_le_exp.mpr hquad
      have h3 : Real.exp (t ^ 2 / 2 - t) ≤ (1 / t) * Real.exp (t ^ 2 / 2) := by
        rw [Real.exp_sub, div_eq_mul_inv, one_div, mul_comm (t⁻¹)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact inv_anti₀ ht_pos (by linarith [Real.add_one_le_exp t])
      linarith
    have hsmall_div : (Asmall.card : ℝ) / (N : ℝ) ≤ Real.sqrt 33 / t := by
      have hN_sq : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
        (Real.mul_self_sqrt hN_real_pos.le).symm
      have hAsmall_le : (Asmall.card : ℝ) ≤
          Real.sqrt 33 * Real.sqrt (N : ℝ) * (t * Real.exp (8 * Real.sqrt (K : ℝ) * t)) := by
        have htmp := hle_smooth.trans hsmooth
        have hmul := mul_le_mul hsqrt_pN hexp_y (Real.exp_pos _).le (by positivity)
        linarith
      calc
        (Asmall.card : ℝ) / (N : ℝ)
            ≤ (Real.sqrt 33 * Real.sqrt (N : ℝ) * (t * Real.exp (8 * Real.sqrt (K : ℝ) * t))) /
                (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by
              rw [← hN_sq]
              exact div_le_div_of_nonneg_right hAsmall_le hN_real_pos.le
        _ = Real.sqrt 33 * (t * Real.exp (8 * Real.sqrt (K : ℝ) * t) / Real.sqrt (N : ℝ)) := by
              have hsn : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_real_pos).ne'
              field_simp
        _ ≤ Real.sqrt 33 * (1 / t) :=
              mul_le_mul_of_nonneg_left hdecay (Real.sqrt_nonneg _)
        _ = Real.sqrt 33 / t := by ring
    have hlt_eps : Real.sqrt 33 / t < ε / 2 := by
      rw [div_lt_iff₀ ht_pos]
      have : 2 * Real.sqrt 33 < t * ε := (div_lt_iff₀ hε).mp ht_gt2
      linarith
    exact lt_of_le_of_lt hsmall_div hlt_eps
  -- Combine the two halves.
  have hsplit_real : (A.card : ℝ) / (N : ℝ) ≤
      (Abig.card : ℝ) / (N : ℝ) + (Asmall.card : ℝ) / (N : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_split) hN_real_pos.le
  linarith

end Erdos932
