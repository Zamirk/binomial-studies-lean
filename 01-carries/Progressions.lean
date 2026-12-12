import PrimePowers

/-!
# Simultaneous divisibility on an arithmetic progression

SPDX-License-Identifier: Apache-2.0

Euler's theorem gives a shared initial exponent. We then choose a multiplier
in one residue class for each prime using the Chinese remainder theorem.
-/

namespace BinomialCarries

variable {m x y p q : ℕ}

/-- Combine the local classes for all prime factors of a positive modulus. -/
theorem combine (hm : 0 < m) (hx : x ≡ 1 [MOD m^2]) (hy : y ≡ 1 [MOD m^2])
    (h1 : 1 < y) (h2 : y < x) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ ∀ j : ℕ, m ∣ (x^(a+d*j)).choose (y^(a+d*j)) := by
  let S := m.primeFactors
  let L (r : ℕ) := Nat.log r x + 1 + m.factorization r
  let M (r : ℕ) := r ^ L r
  have pos (r : ℕ) (hr : r ∈ S) : 0 < M r :=
    pow_pos (Nat.prime_of_mem_primeFactors hr).pos _
  have cop : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime M) := by
    intro r hr s hs hrs
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hr)
      (Nat.prime_of_mem_primeFactors hs)).mpr hrs).pow (L r) (L s)
  have cond (r : ℕ) : ∃ a : ℕ, r ∈ S → ∀ i : ℕ, i ≡ a [MOD M r] →
      m.factorization r ≤ ((x^i).choose (y^i)).factorization r := by
    by_cases hr : r ∈ S
    · obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hr
      have hh := pow_dvd_pow_of_dvd hd 2
      obtain ⟨a, ha⟩ := localClass hp (hx.of_dvd hh) (hy.of_dvd hh) h1 h2 (m.factorization r)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hr h).elim⟩
  choose b hb using cond
  let z := Nat.chineseRemainderOfFinset b M S (fun r hr => (pos r hr).ne') cop
  let P := ∏ r ∈ S, M r
  have hP : 0 < P := Finset.prod_pos pos
  refine ⟨z.val + P, P, by omega, hP, fun j => ?_⟩
  apply (Nat.factorization_le_iff_dvd hm.ne' (Nat.choose_pos
    (Nat.pow_le_pow_left h2.le _)).ne').mp
  intro r
  by_cases hr : r ∈ S
  · have hd : M r ∣ P := Finset.dvd_prod_of_mem M hr
    apply hb r hr
    rw [add_assoc]
    exact (Nat.left_modEq_add_iff.mpr (dvd_add hd (dvd_mul_of_dvd_left hd j))).symm.trans
      (z.property r hr)
  · have he : m.factorization r = 0 := Finsupp.notMem_support_iff.mp hr
    rw [he]
    exact Nat.zero_le _

/-- For any positive modulus coprime to both bases, there is an entire
arithmetic progression of positive exponents giving divisibility. -/
theorem progression (hpq : q < p) (hq : 1 < q) (hm : 0 < m)
    (hp' : p.Coprime m) (hq' : q.Coprime m) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ ∀ j : ℕ, m ∣ (p^(a+d*j)).choose (q^(a+d*j)) := by
  let T := (m^2).totient
  have ht : 0 < T := Nat.totient_pos.mpr (pow_pos hm _)
  obtain ⟨a, d, ha, hd, h⟩ := combine hm (Nat.ModEq.pow_totient (hp'.pow_right 2))
    (Nat.ModEq.pow_totient (hq'.pow_right 2)) (Nat.one_lt_pow ht.ne' hq)
    (Nat.pow_lt_pow_left hpq ht.ne')
  refine ⟨T*a, T*d, Nat.mul_pos ht ha, Nat.mul_pos ht hd, fun j => ?_⟩
  rw [mul_assoc, ← mul_add, pow_mul, pow_mul]
  exact h j

/-- In particular, divisibility by any specified power occurs above any threshold. -/
theorem arbitrarilyLarge (hpq : q < p) (hq : 1 < q) (hm : 0 < m)
    (hp' : p.Coprime m) (hq' : q.Coprime m) (h N : ℕ) :
    ∃ n : ℕ, N < n ∧ m^h ∣ (p^n).choose (q^n) := by
  obtain ⟨a, d, ha, hd, hab⟩ := progression hpq hq (pow_pos hm h)
    (hp'.pow_right h) (hq'.pow_right h)
  exact ⟨a + d*N, by have := Nat.le_mul_of_pos_left N hd; omega, hab N⟩

/-- The original prime-divisor question from MathOverflow 283944. -/
theorem original {r : ℕ} (hr : r.Prime) (hp : r > p) (hpq : p > q) (hq : q > 1) :
    ∃ n : ℕ, 0 < n ∧ r ∣ (p^n).choose (q^n) := by
  have hcop (a : ℕ) (ha : 0 < a) (har : a < r) : a.Coprime r :=
    (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha har)).symm
  simpa only [pow_one] using arbitrarilyLarge hpq hq hr.pos
    (hcop p (by omega) hp) (hcop q (by omega) (by omega)) 1 0

end BinomialCarries
