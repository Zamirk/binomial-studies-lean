-- SPDX-License-Identifier: Apache-2.0
-- Samir Kahvedzic, assisted by OpenAI Codex (GPT-6).
import Bound

/-!
For any p-periodic integer sequence, the leading residue at order (k+1)(p−1)
is governed by its sum over a period. We give a short difference proof
and show that the extra signed factorial weights do not change this digit.
-/

namespace BinomialSteps

open Finset OMA.S_mo_510730
open scoped fwdDiff

variable {p : ℕ} {g : ℕ → ℤ}

/-- The first full period of differences modulo p. -/
lemma initial (hp : p.Prime) (g : ℕ → ℤ) :
    (p : ℤ) ∣ Δ_[1]^[p-1] g 0 - ∑ j ∈ range p, g j := by
  let F (t : ℕ) := ∑ j ∈ range t, g j
  have der : Δ_[1] F = g := by
    ext j
    simp [fwdDiff, F, sum_range_succ]
  have h := shift_eq_sum_fwdDiff_iter 1 F p 0
  rw [nsmul_eq_mul, mul_one, Nat.cast_id, zero_add, sum_range_succ,
    ← sum_range_add_sum_Ico _ hp.pos] at h
  simp only [nsmul_eq_mul, sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Function.iterate_zero_apply, Nat.choose_self, show F 0 = 0 by simp [F], zero_add] at h
  have step : Δ_[1]^[p] F = Δ_[1]^[p-1] g := by
    rw [← der, ← Function.iterate_succ_apply, show (p-1).succ = p by have := hp.pos; omega]
  rw [step] at h
  change (p : ℤ) ∣ Δ_[1]^[p-1] g 0 - F p
  rw [h, sub_add_cancel_right, dvd_neg]
  apply dvd_sum
  intro i hi
  rw [mem_Ico] at hi
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) hi.2)) _

/-- At each later multiple of p−1 the i=1 term is the only one that
can contribute to the next digit. -/
lemma advance (hp : p.Prime) (hg : Function.Periodic g p) (k : ℕ) :
    (p : ℤ)^(k+2) ∣ Δ_[1]^[(k+2)*(p-1)] g 0 +
      p * Δ_[1]^[(k+1)*(p-1)] g 0 := by
  have ht := hp.two_le
  let r := (k+1)*(p-1)-1
  have hpos : 0 < (k+1)*(p-1) := Nat.mul_pos (by omega) (by omega)
  have he : (k+2)*(p-1) = p+r := by dsimp [r]; rw [Nat.succ_mul]; omega
  have hr : 1+r = (k+1)*(p-1) := by dsimp [r]; omega
  rw [he, recurrence hp.pos hg,
    ← sum_Ico_consecutive _ (by decide : (1:ℕ) ≤ 2) ht,
    show Ico 1 (2 : ℕ) = {1} by decide, sum_singleton, Nat.choose_one_right, hr,
    neg_add, add_right_comm, neg_add_cancel, zero_add]
  rw [dvd_neg, pow_succ']
  apply dvd_sum
  intro i hi
  rw [mem_Ico] at hi
  exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) hi.2))
    (periodic_power hp hg (k+1) _ 0 (by omega))

theorem periodic_digit (hp : p.Prime) (hg : Function.Periodic g p) (k : ℕ) :
    (p : ℤ)^(k+1) ∣ Δ_[1]^[(k+1)*(p-1)] g 0 -
      (-(p : ℤ))^k * ∑ j ∈ range p, g j := by
  induction k with
  | zero => simpa using initial hp g
  | succ k ih =>
    have h := advance hp hg k
    have hh := mul_dvd_mul (dvd_refl (p : ℤ)) ih
    rw [← pow_succ'] at hh
    convert dvd_sub h hh using 1 <;> try rfl
    rw [pow_succ (-(p : ℤ))]
    ring

/-- The leading residue for arbitrary integer weights of period p. -/
theorem weighted_digit (hp : p.Prime) (ho : 2 < p) (hg : Function.Periodic g p) (k : ℕ) :
    (p : ℤ)^(k+1) ∣
      Δ_[1]^[(k+1)*(p-1)] (fun j => smooth p (j+1) * g j) 0 -
      (-(p : ℤ))^k * ∑ j ∈ range p, g j := by
  have hw := remove_weight hp ho hg ((k+1)*(p-1))
  rw [Nat.mul_div_cancel _ (by omega : 0 < p-1)] at hw
  have both := dvd_add hw (periodic_digit hp hg k)
  rwa [sub_add_sub_cancel] at both

lemma sign_total (hp : p.Prime) (ho : 2 < p) :
    ∑ j ∈ range p, signs p j = -1 := by
  have he : Even (p-1) := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨k, by omega⟩
  have first : ∑ j ∈ range (p-1), signs p j = ∑ j ∈ range (p-1), (-1 : ℤ)^j := by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    simp [signs, Nat.div_eq_of_lt (by omega : j+1 < p)]
  conv_lhs => arg 1; rw [← Nat.sub_add_cancel hp.pos]
  rw [sum_range_succ, first, neg_one_geom_sum, if_pos he]
  simp [signs, Nat.sub_add_cancel hp.pos, Nat.div_self hp.pos,
    (hp.odd_of_ne_two (by omega)).neg_one_pow]

/-- For every positive multiple of p−1, the next coefficient carries an
explicit nonzero leading digit, including for the prime 3. -/
theorem leading_digit (hp : p.Prime) (ho : 2 < p) (k : ℕ) :
    (p : ℤ)^(k+1) ∣ a p ((k+1)*(p-1)+1) + (-(p : ℤ))^k := by
  have hd := weighted_digit hp ho (repeating hp ho) k
  rw [sign_total hp ho, mul_neg_one, sub_neg_eq_add, ← difference_sum hp.pos] at hd
  exact hd

theorem sharp (hp : p.Prime) (ho : 2 < p) (k : ℕ) :
    (p : ℤ)^k ∣ a p ((k+1)*(p-1)+1) ∧
    ¬ (p : ℤ)^(k+1) ∣ a p ((k+1)*(p-1)+1) := by
  have h := leading_digit hp ho k
  have hsign : (-(p : ℤ))^k = (-1 : ℤ)^k * (p : ℤ)^k := by rw [← mul_pow, neg_one_mul]
  constructor
  · have h₁ := (pow_dvd_pow _ (Nat.le_succ k)).trans h
    rw [hsign] at h₁
    exact (dvd_add_left (dvd_mul_left _ _)).mp h₁
  · intro hn
    have hh := (dvd_add_right hn).mp h
    rw [hsign, pow_succ, mul_comm ((-1 : ℤ)^k)] at hh
    have hd := (mul_dvd_mul_iff_left (by positivity : (p : ℤ)^k ≠ 0)).mp hh
    have hu : IsUnit ((-1 : ℤ)^k) := isUnit_one.neg.pow k
    have hu' : IsUnit (p : ℤ) := isUnit_of_dvd_unit hd hu
    have hpos : (2 : ℤ) < p := by exact_mod_cast ho
    rcases Int.isUnit_iff.mp hu' with h|h <;> omega

end BinomialSteps
