import Blocks

/-!
# From a block of carries to a prime power divisor

SPDX-License-Identifier: Apache-2.0
-/

namespace BinomialCarries

variable {r x y K L h : ℕ}

/-- An exponent realizing a strict residue reversal at every level from K to L. -/
theorem reversals (hr : r.Prime) (hx : x ≡ 1 [MOD r^2]) (hy : y ≡ 1 [MOD r^2])
    (h1 : 1 < y) (h2 : y < x) (hK : x < r^K) (hKL : K ≤ L) :
    ∃ i : ℕ, ∀ k, K ≤ k → k ≤ L → x^i % r^k < y^i % r^k := by
  let : Fact r.Prime := ⟨hr⟩
  let s := padicValNat r (x-1)
  let t := padicValNat r (y-1)
  have vs : emultiplicity r (x-1) = s :=
    (padicValNat_eq_emultiplicity_of_ne_one hr.ne_one (by omega)).symm
  have vt : emultiplicity r (y-1) = t :=
    (padicValNat_eq_emultiplicity_of_ne_one hr.ne_one (by omega)).symm
  have d : r ∣ r^2 := dvd_pow_self _ (by decide)
  rcases le_or_gt s t with hst | hst
  · have hs : 0 < s := one_le_padicValNat_of_dvd (by omega) (d.trans hx.symm.dvd')
    apply low hr hx hy h1 h2 hK hKL hs vs
    exact ((Nat.modEq_iff_dvd' h1.le).mpr
      ((pow_dvd_pow r hst).trans pow_padicValNat_dvd)).symm
  · have ht : 0 < t := one_le_padicValNat_of_dvd (by omega) (d.trans hy.symm.dvd')
    apply high hr hy h1 (h2.trans hK) hKL ht vt
    exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ x)).mpr
      ((pow_dvd_pow r hst).trans pow_padicValNat_dvd)).symm

/-- Kummer's theorem counts at least h carries if the residues reverse
order at h consecutive positive levels. -/
theorem count (hr : r.Prime) (hle : y ≤ x) (hK : 0 < K)
    (rev : ∀ k, K ≤ k → k < K+h → x % r^k < y % r^k) :
    h ≤ (x.choose y).factorization r := by
  rw [Nat.factorization_choose hr hle (b := K+h+Nat.log r x+1) (by omega)]
  have he : (Finset.Ico K (K+h)).card = h := by rw [Nat.card_Ico]; omega
  apply he.ge.trans
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hk
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  have lt := rev k hlo hhi
  by_contra! hsmall
  have e := Nat.add_mod y (x - y) (r^k)
  rw [Nat.add_sub_of_le hle, Nat.mod_eq_of_lt hsmall] at e
  rw [e] at lt
  exact (Nat.le_add_right _ _).not_gt lt

/-- A whole residue class of exponents gives at least h factors of r. -/
theorem localClass (hr : r.Prime) (hx : x ≡ 1 [MOD r^2]) (hy : y ≡ 1 [MOD r^2])
    (h1 : 1 < y) (h2 : y < x) (h : ℕ) :
    ∃ a : ℕ, ∀ i : ℕ, i ≡ a [MOD r^(Nat.log r x + 1 + h)] →
      h ≤ ((x^i).choose (y^i)).factorization r := by
  let K := Nat.log r x + 1
  obtain ⟨a, ha⟩ := reversals hr hx hy h1 h2 (Nat.lt_pow_succ_log_self hr.one_lt x)
    (Nat.le_add_right K h)
  refine ⟨a, fun i hi => count hr (Nat.pow_le_pow_left h2.le i)
    (by omega : 0 < K) ?_⟩
  intro k hk hk'
  have d := pow_dvd_pow r hk'.le
  have ex := (transport hr hx (h1.trans h2) hi).of_dvd d
  have ey := (transport hr hy h1 hi).of_dvd d
  exact lt_of_eq_of_lt ex ((ha k hk hk'.le).trans_eq ey.symm)

end BinomialCarries
