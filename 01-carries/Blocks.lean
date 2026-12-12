import Residues

/-!
# Consecutive carries

SPDX-License-Identifier: Apache-2.0

For each prime we prescribe just one extreme residue at the highest level.
Reduction to every lower level in the block then gives the same inequality.
-/

namespace BinomialCarries

variable {r x y K L s t : ℕ}

/-- A positive gap between congruent residues is at least one modulus. -/
theorem gap {a b d : ℕ} (h : a ≡ b [MOD d]) (hlt : a < b) : a + d ≤ b := by
  have := Nat.le_of_dvd (by omega : 0 < b-a) h.dvd'
  omega

/-- At each level, send the larger base to the smallest admissible
residue other than 1. The smaller base avoids both of these residues. -/
theorem low (hr : r.Prime) (hx : x ≡ 1 [MOD r^2]) (hy : y ≡ 1 [MOD r^2])
    (h1 : 1 < y) (h2 : y < x) (hK : x < r^K) (hKL : K ≤ L)
    (hs : 0 < s) (hv : emultiplicity r (x-1) = s) (hd : y ≡ 1 [MOD r^s]) :
    ∃ i : ℕ, ∀ k, K ≤ k → k ≤ L → x^i % r^k < y^i % r^k := by
  have hD := Nat.one_lt_pow hs.ne' hr.one_lt
  have hb : 1 + r^s ≤ x := by
    have := Nat.le_of_dvd (by omega : 0 < x-1) (pow_dvd_iff_le_emultiplicity.mpr hv.ge)
    omega
  have hM : x < r^L := hK.trans_le (Nat.pow_le_pow_right hr.pos hKL)
  have hsK : s < K := (pow_lt_pow_iff_right₀ hr.one_lt).mp (by omega)
  obtain ⟨i, hi, hit⟩ := first hr hx (by omega) hs hv (by omega : s < L) (by omega)
  refine ⟨i, fun k hk hk' => ?_⟩
  have hm := hK.trans_le (Nat.pow_le_pow_right hr.pos hk)
  have ex := Nat.mod_mod_of_dvd (x^i) (pow_dvd_pow r hk')
  rw [hit, Nat.mod_eq_of_lt (by omega : 1 + r^s < r^k)] at ex
  rw [← ex]
  have ey : y^i % r^k ≡ 1 [MOD r^s] :=
    ((Nat.mod_modEq _ _).of_dvd (pow_dvd_pow r (by omega : s ≤ k))).trans
      (by simpa using hd.pow i)
  have he : 1 < y^i % r^k := by
    have hne : y^i % r^k ≠ 1 :=
      fun e => separate hr hi hy (Nat.ModEq.refl 1) h1 (h2.trans hm)
        (by rw [Nat.ModEq, one_pow, e, Nat.mod_eq_of_lt (by omega : 1 < r^k)])
    by_contra! h
    exact hne (ey.eq_of_lt_of_lt (by omega) hD)
  exact lt_of_le_of_ne (gap ey.symm he)
    (fun e => separate hr hi hx hy h2 hm (ex.symm.trans e))

/-- If the smaller base has lesser depth, its largest admissible residue
exceeds every possible residue for the larger base. -/
theorem high (hr : r.Prime) (hy : y ≡ 1 [MOD r^2]) (h1 : 1 < y)
    (hK : y < r^K) (hKL : K ≤ L) (ht : 0 < t)
    (hv : emultiplicity r (y-1) = t) (hd : x ≡ 1 [MOD r^(t+1)]) :
    ∃ i : ℕ, ∀ k, K ≤ k → k ≤ L → x^i % r^k < y^i % r^k := by
  have hD := Nat.one_lt_pow ht.ne' hr.one_lt
  have hb := Nat.le_of_dvd (by omega : 0 < y-1) (pow_dvd_iff_le_emultiplicity.mpr hv.ge)
  have htK : t < K := (pow_lt_pow_iff_right₀ hr.one_lt).mp (by omega)
  obtain ⟨i, hit⟩ := last hr hy h1 ht hv (by omega : t < L)
  refine ⟨i, fun k hk hk' => ?_⟩
  have hm := hK.trans_le (Nat.pow_le_pow_right hr.pos hk)
  have ex : x^i % r^k ≡ 1 + r^k [MOD r^(t+1)] := by
    have hx : x^i ≡ 1 [MOD r^(t+1)] := by simpa using hd.pow i
    exact ((Nat.mod_modEq _ _).of_dvd (pow_dvd_pow r (by omega : t+1 ≤ k))).trans
      (hx.trans (Nat.left_modEq_add_iff.mpr (pow_dvd_pow r (by omega))))
  have hxlt := Nat.mod_lt (x^i) (pow_pos hr.pos k)
  have hx' := gap ex (by omega)
  have hy' : 1 + r^k ≤ y^i % r^k + r^t := by
    refine gap ?_ (lt_of_lt_of_le hD (Nat.le_add_left _ _))
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < r^k), Nat.mod_add_mod]
    exact (Nat.mod_eq_of_lt (by omega : 1 < r^k)).symm.trans (hit.of_dvd (pow_dvd_pow r hk')).symm
  have : r^t < r^(t+1) := pow_lt_pow_right₀ hr.one_lt (Nat.lt_succ_self t)
  omega

end BinomialCarries
