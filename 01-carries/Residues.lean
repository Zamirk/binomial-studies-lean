import Lifting

/-!
# Reaching selected residues

SPDX-License-Identifier: Apache-2.0

The finite injection argument is adapted from @Moriae1337, pull request
261806 in lefttosolve2/open-math-agents. Here the prime can be 2, and
any admissible residue can be prescribed.
-/

namespace BinomialCarries

variable {r x s L : ℕ}

/-- The powers of x exhaust all residues of the form 1 modulo r^s,
where s is the valuation of x−1. -/
theorem prescribe (hr : r.Prime) (hx : x ≡ 1 [MOD r^2]) (h1 : 1 < x)
    (hs : 0 < s) (hv : emultiplicity r (x-1) = s) (hsL : s ≤ L)
    {a : ℕ} (ha : a % r^s = 1) (hlt : a < r^L) :
    ∃ i : ℕ, x^i % r^L = a := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hsL
  have hD := Nat.one_lt_pow hs.ne' hr.one_lt
  have hcop := hr.coprime_iff_not_dvd.mpr (unit hr hx)
  have hd : x ≡ 1 [MOD r^s] :=
    ((Nat.modEq_iff_dvd' h1.le).mpr (pow_dvd_iff_le_emultiplicity.mpr hv.ge)).symm
  have bound {b : ℕ} (hb : b < r^(s+t)) : b / r^s < r^t := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    rwa [mul_comm, ← pow_add]
  let f : Fin (r^t) → Fin (r^t) := fun i =>
    ⟨x^i.val % r^(s+t) / r^s, bound (Nat.mod_lt _ (pow_pos hr.pos _))⟩
  have rem (i : ℕ) : x^i % r^(s+t) % r^s = 1 := by
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow r (by omega : s ≤ s+t))]
    exact Nat.mod_eq_of_modEq (by simpa using hd.pow i) hD
  have inj : Function.Injective f := by
    intro i j he
    have e : x^i.val ≡ x^j.val [MOD r^(s+t)] :=
      Nat.ext_div_modEq (n := r^s) (congrArg Fin.val he) ((rem _).trans (rem _).symm)
    wlog hij : i ≤ j generalizing i j
    · exact (this he.symm e.symm (le_of_not_ge hij)).symm
    have hh : x^(j.val-i.val) ≡ 1 [MOD r^(s+t)] := by
      apply Nat.ModEq.cancel_left_of_coprime (hcop.pow (s+t) i.val)
      rw [mul_one, ← pow_add, Nat.add_sub_of_le hij]
      exact e.symm
    have hdiv := (period hr hx h1 hv _ t).mp hh.symm.dvd'
    apply Fin.ext
    by_contra hne
    have := Nat.le_of_dvd (by change i.val ≤ j.val at hij; omega) hdiv
    omega
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective inj ⟨a / r^s, bound hlt⟩
  exact ⟨i.val, Nat.ext_div_modEq (n := r^s) (congrArg Fin.val hi)
    ((rem _).trans ha.symm)⟩

/-- At the first residue after 1, the selected exponent is prime to r. -/
theorem first (hr : r.Prime) (hx : x ≡ 1 [MOD r^2]) (h1 : 1 < x)
    (hs : 0 < s) (hv : emultiplicity r (x-1) = s) (hsL : s < L)
    (hlt : 1 + r^s < r^L) :
    ∃ i : ℕ, ¬r ∣ i ∧ x^i % r^L = 1 + r^s := by
  have hD := Nat.one_lt_pow hs.ne' hr.one_lt
  obtain ⟨i, hi⟩ := prescribe hr hx h1 hs hv hsL.le
    (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hD]) hlt
  refine ⟨i, ?_, hi⟩
  intro hi'
  have bad := (period hr hx h1 hv i 1).mpr (by simpa using hi')
  have m := (Nat.mod_modEq (x^i) (r^L)).of_dvd (pow_dvd_pow r hsL)
  rw [hi] at m
  have e := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega : 0 < x))).mpr bad
  exact (pow_lt_pow_right₀ hr.one_lt (Nat.lt_succ_self s)).not_ge
    (Nat.le_of_dvd (by omega) (Nat.left_modEq_add_iff.mp (e.trans m.symm)))

/-- The final residue congruent to 1 modulo r^s. -/
theorem last (hr : r.Prime) (hx : x ≡ 1 [MOD r^2]) (h1 : 1 < x)
    (hs : 0 < s) (hv : emultiplicity r (x-1) = s) (hsL : s < L) :
    ∃ i : ℕ, x^i + r^s ≡ 1 [MOD r^L] := by
  have hD := Nat.one_lt_pow hs.ne' hr.one_lt
  have hM := pow_lt_pow_right₀ hr.one_lt hsL
  have h : (r^L - r^s + 1) % r^s = 1 := by
    have d := Nat.dvd_sub (pow_dvd_pow r hsL.le) dvd_rfl
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd d, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hD]
  obtain ⟨i, hi⟩ := prescribe hr hx h1 hs hv hsL.le h (by omega)
  refine ⟨i, ?_⟩
  have e : x^i ≡ r^L - r^s + 1 [MOD r^L] := hi.trans (Nat.mod_eq_of_lt (by omega)).symm
  have h' := e.add_right (r^s)
  rw [show r^L - r^s + 1 + r^s = 1 + r^L by omega] at h'
  exact h'.trans (by rw [Nat.ModEq, Nat.add_mod_right])

end BinomialCarries
