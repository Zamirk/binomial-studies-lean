import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Wilson

/-!
# Lifting powers of principal units

SPDX-License-Identifier: Apache-2.0

A common congruence modulo r² allows one proof to include the prime 2.
The finite injection argument below adapts the odd-prime construction by
@Moriae1337 in lefttosolve2/open-math-agents#261806 to arbitrary residues.
-/
namespace BinomialCarries

variable {r x y : ℕ}

theorem unit (hr : r.Prime) (hx : x ≡ 1 [MOD r^2]) : ¬r ∣ x :=
  fun h => hr.not_dvd_one ((hx.dvd_iff (dvd_pow_self _ (by decide : 2 ≠ 0))).mp h)

/-- The lifting-the-exponent identity with a uniform sufficient hypothesis. -/
theorem lift (hr : r.Prime) (hx : x ≡ 1 [MOD r^2]) (hy : y ≡ 1 [MOD r^2])
    (hle : y ≤ x) (n : ℕ) :
    emultiplicity r (x^n - y^n) = emultiplicity r (x-y) + emultiplicity r n := by
  have hd := (hy.trans hx.symm).dvd'
  have hu := unit hr hx
  by_cases he : r = 2
  · subst r
    iterate 3 rw [← Int.natCast_emultiplicity]
    simp only [Int.ofNat_sub hle, Int.ofNat_sub (Nat.pow_le_pow_left hle n), Int.natCast_pow]
    apply Int.two_pow_sub_pow'
    · rw [← Int.ofNat_sub hle]
      exact_mod_cast (show 4 ∣ x - y from hd)
    · exact_mod_cast hu
  · exact Nat.emultiplicity_pow_sub_pow hr (hr.odd_of_ne_two he)
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd) hu n

/-- Raising to an exponent coprime to r cannot collapse two small distinct units. -/
theorem separate {i k : ℕ} (hr : r.Prime) (hi : ¬r ∣ i)
    (hx : x ≡ 1 [MOD r^2]) (hy : y ≡ 1 [MOD r^2]) (hlt : y < x) (hm : x < r^k)
    (h : x^i ≡ y^i [MOD r^k]) : False := by
  have hd := pow_dvd_iff_le_emultiplicity.mp h.symm.dvd'
  rw [lift hr hx hy hlt.le i, emultiplicity_eq_zero.mpr hi, add_zero] at hd
  exact (Nat.le_of_dvd (by omega : 0 < x-y) (pow_dvd_iff_le_emultiplicity.mpr hd)).not_gt
    (by omega)

/-- For x of depth s, the exact period of powers modulo r^(s+u) is r^u. -/
theorem period {s : ℕ} (hr : r.Prime) (hx : x ≡ 1 [MOD r^2]) (h1 : 1 < x)
    (hv : emultiplicity r (x-1) = s) (j u : ℕ) :
    r^(s+u) ∣ x^j - 1 ↔ r^u ∣ j := by
  have e := lift hr hx (Nat.ModEq.refl 1) h1.le j
  rw [one_pow, hv] at e
  rw [pow_dvd_iff_le_emultiplicity, e, Nat.cast_add,
    ENat.add_le_add_iff_left (by simp), pow_dvd_iff_le_emultiplicity]

/-- It suffices to specify exponents modulo r^k to fix residues modulo r^k. -/
theorem transport {i j k : ℕ} (hr : r.Prime) (hx : x ≡ 1 [MOD r^2]) (h1 : 1 < x)
    (hij : i ≡ j [MOD r^k]) : x^i ≡ x^j [MOD r^k] := by
  wlog hle : i ≤ j generalizing i j
  · exact (this hij.symm (le_of_not_ge hle)).symm
  have hd := pow_dvd_iff_le_emultiplicity.mp hij.dvd'
  have hh : r^k ∣ x^(j-i) - 1 := by
    apply pow_dvd_iff_le_emultiplicity.mpr
    have e := lift hr hx (Nat.ModEq.refl 1) h1.le (j-i)
    rw [one_pow] at e
    rw [e]
    exact hd.trans (le_add_self)
  have he := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega : 0 < x))).mpr hh
  simpa only [mul_one, ← pow_add, Nat.add_sub_of_le hle] using he.mul_left (x^i)

end BinomialCarries
