import Progressions

/-!
# An explicit class of exponents for the modulus 72

SPDX-License-Identifier: Apache-2.0
-/

namespace BinomialCarries

/-- A finite certificate at the first exponent and at the period suffices
to propagate a whole block of carries. -/
theorem certificate {r a b p q K h : ℕ} (hr : r.Prime) (hq : q ≤ p) (hK : 0 < K)
    (hp1 : p^b ≡ 1 [MOD r^(K+h-1)]) (hq1 : q^b ≡ 1 [MOD r^(K+h-1)])
    (hrev : ∀ k, K ≤ k → k < K+h → p^a % r^k < q^a % r^k) (j : ℕ) :
    r^h ∣ (p^(a+b*j)).choose (q^(a+b*j)) := by
  have hle := Nat.pow_le_pow_left hq (a+b*j)
  apply (hr.pow_dvd_iff_le_factorization (Nat.choose_pos hle).ne').mpr
  apply count hr hle hK
  intro k hk hk'
  have fix {u : ℕ} (e : u^b ≡ 1 [MOD r^(K+h-1)]) : u^(a+b*j) % r^k = u^a % r^k := by
    have d := pow_dvd_pow r (by omega : k ≤ K+h-1)
    rw [pow_add, pow_mul]
    simpa only [one_pow, mul_one, Nat.ModEq] using ((e.of_dvd d).pow j).mul_left (u^a)
  rw [fix hp1, fix hq1]
  exact hrev k hk hk'

/-- The levels in the first figure give 72 as a divisor for two classes. -/
theorem twoClasses (a : ℕ) (ha : a = 3 ∨ a = 27) (j : ℕ) :
    72 ∣ (7^(a+48*j)).choose (5^(a+48*j)) := by
  have h2 : 2^3 ∣ (7^(a+48*j)).choose (5^(a+48*j)) := by
    apply certificate (K := 4) Nat.prime_two (by decide) (by decide) (by decide) (by decide)
    intro k hk hk'
    have h : k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases ha with rfl | rfl <;> rcases h with rfl | rfl | rfl <;> decide
  have h3 : 3^2 ∣ (7^(a+48*j)).choose (5^(a+48*j)) := by
    apply certificate (K := 1) Nat.prime_three (by decide) (by decide) (by decide) (by decide)
    intro k hk hk'
    have h : k = 1 ∨ k = 2 := by omega
    rcases ha with rfl | rfl <;> rcases h with rfl | rfl <;> decide
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime (2^3) (3^2)) h2 h3

/-- The two certified classes combine to a single progression. -/
theorem seventyTwo (j : ℕ) : 72 ∣ (7^(3+24*j)).choose (5^(3+24*j)) := by
  by_cases h : j % 2 = 0
  · rw [show 3 + 24*j = 3 + 48*(j/2) by omega]
    exact twoClasses 3 (Or.inl rfl) _
  · rw [show 3 + 24*j = 27 + 48*(j/2) by omega]
    exact twoClasses 27 (Or.inr rfl) _

end BinomialCarries
