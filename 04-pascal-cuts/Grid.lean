-- SPDX-License-Identifier: Apache-2.0
-- Selected upstream lemmas. Changes by @Zamirk with OpenAI Codex.
-- Retain the grid, row and column sums and prime obstruction.
-- Omit unrelated lemmas and use targeted imports. See ATTRIBUTION.md.
import Mathlib.NumberTheory.Wilson
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

-- Credit: @mgv27
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bf4909f89c86a69c17f4ce4dfea5de49082f7016/statements/mse-4815847.lean
namespace OMA.S_mse_4815847

/-- Positions `(r, k)` of the entries of Pascal's triangle with rows `0..N`, without the 1s. -/
def entries (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter (fun p => 1 ≤ p.2 ∧ p.2 + 1 ≤ p.1)
end OMA.S_mse_4815847

-- Credit: @cj-55m
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bf4909f89c86a69c17f4ce4dfea5de49082f7016/reductions/mse-4815847.R2.lean
namespace OMA.R_mse_4815847_R2
open OMA.S_mse_4815847 Finset

theorem mem_entries {N : ℕ} {p : ℕ × ℕ} :
    p ∈ entries N ↔ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 + 1 ≤ p.1 := by
  simp only [entries, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

lemma sum_entries_rows {M : Type*} [AddCommMonoid M] (N : ℕ) (g : ℕ × ℕ → M) :
    ∑ p ∈ entries N, g p = ∑ r ∈ range (N + 1), ∑ k ∈ Ioo 0 r, g (r, k) := by
  rw [entries, sum_filter, sum_product]
  refine sum_congr rfl fun r hr => ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [mem_filter, mem_range, mem_Ioo] at hr ⊢
  omega

lemma sum_entries_cols {M : Type*} [AddCommMonoid M] (N : ℕ) (g : ℕ × ℕ → M) :
    ∑ p ∈ entries N, g p = ∑ k ∈ Ioo 0 N, ∑ r ∈ Ioc k N, g (r, k) := by
  rw [entries, sum_filter, sum_product_right]
  have h1 : ∀ k ∈ range (N + 1), (∑ r ∈ range (N + 1),
      if 1 ≤ (r, k).2 ∧ (r, k).2 + 1 ≤ (r, k).1 then g (r, k) else 0) =
      if k ∈ Ioo 0 N then ∑ r ∈ Ioc k N, g (r, k) else 0 := by
    intro k hk
    rw [← sum_filter]
    split_ifs with hkk
    · refine sum_congr ?_ fun _ _ => rfl
      ext r
      simp only [mem_filter, mem_range, mem_Ioc, mem_Ioo] at hk hkk ⊢
      omega
    · refine sum_eq_zero fun r hr => ?_
      simp only [mem_filter, mem_range, mem_Ioo] at hr hkk hk
      omega
  rw [sum_congr rfl h1, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [mem_filter, mem_range, mem_Ioo]
  omega

lemma row_sum (r : ℕ) : ∑ k ∈ Ioo 0 r, r.choose k = 2 ^ r - 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hset : range (r + 1) = insert 0 (insert r (Ioo 0 r)) := by
    ext k; simp only [mem_range, mem_insert, mem_Ioo]; omega
  have h := Nat.sum_range_choose r
  rw [hset, sum_insert (by simp; omega), sum_insert (by simp)] at h
  simp only [Nat.choose_zero_right, Nat.choose_self] at h
  omega

lemma rows_total_add (R : ℕ) :
    (∑ r ∈ range (R + 1), (2 ^ r - 2)) + 2 * R + 2 = 2 ^ (R + 1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    have : 2 ≤ 2 ^ (R + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (R + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ 2 (R + 1)]
    omega

lemma total_add (N : ℕ) :
    (∑ p ∈ entries N, p.1.choose p.2) + 2 * N + 2 = 2 ^ (N + 1) := by
  rw [sum_entries_rows, sum_congr rfl fun r _ => row_sum r]; exact rows_total_add N

lemma col_sum_add {N k : ℕ} (hk : k ≤ N) :
    (∑ r ∈ Ioc k N, r.choose k) + 1 = (N + 1).choose (k + 1) := by
  rw [← Nat.sum_Icc_choose N k]
  have hset : Icc k N = insert k (Ioc k N) := by
    ext r; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
  rw [hset, sum_insert (by simp), Nat.choose_self, add_comm]
end OMA.R_mse_4815847_R2

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bf4909f89c86a69c17f4ce4dfea5de49082f7016/reductions/mse-4815847.R2.H1.R2.lean
namespace OMA.R_mse_4815847_R2_H1_R2
open OMA.S_mse_4815847 Finset Polynomial
open OMA.R_mse_4815847_R2

lemma translated_row {p : ℕ} [Fact p.Prime] (e j k : ℕ) :
    (((p^e+j).choose k : ℕ) : ZMod p) = (j.choose k : ZMod p) +
      (if p^e≤k then (j.choose (k-p^e) : ZMod p) else 0) := by
  let X' := (X : (ZMod p)[X])
  have he : (X'+1)^(p^e+j) = (X'+1)^j + (X'+1)^j * X'^(p^e) := by
    rw [pow_add, add_pow_char_pow X' 1 p e, one_pow, add_mul, one_mul]
    ring
  have hh := congrArg (fun f : (ZMod p)[X] => f.coeff k) he
  simpa only [X', coeff_X_add_one_pow, coeff_add, coeff_mul_X_pow'] using hh

lemma right_copy_sum {p q j : ℕ} [Fact p.Prime] (hq : 0<q) :
    (∑ k ∈ Ioo 0 (q+j), if q≤k then (j.choose (k-q):ZMod p) else 0) =
      (2:ZMod p)^j-1 := by
  rw [← sum_filter]
  have he : (Ioo 0 (q+j)).filter (fun k => q≤k) = Ico q (q+j) := by
    ext k; simp only [mem_filter, mem_Ioo, mem_Ico]; omega
  rw [he, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  have hh := Nat.sum_range_choose j
  rw [sum_range_succ, Nat.choose_self] at hh
  have hcast := congrArg (fun x : ℕ => (x:ZMod p)) hh
  push_cast at hcast
  linear_combination hcast

lemma required_half (N : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (balanced : (∑ v ∈ (entries N).filter P, v.1.choose v.2) =
      ∑ v ∈ (entries N).filter (fun v => ¬P v), v.1.choose v.2) :
    (∑ v ∈ (entries N).filter P, v.1.choose v.2) + N + 1 = 2^N := by
  have h := total_add N
  have partition := sum_filter_add_sum_filter_not (entries N) P (fun v => v.1.choose v.2)
  rw [← partition, ← balanced, pow_succ] at h
  linarith only [h]

/-- When the whole right copy is selected, balance forces the selected mass
from the left copy to be one modulo p, even if it crosses the line. -/
lemma spilled_mass {p : ℕ} [Fact p.Prime] (e m : ℕ) (he : 0<e)
    (P : ℕ × ℕ → Prop) [DecidablePred P]
    (before : ∀ r<p^e, ∀ k∈Ioo 0 r, ¬P (r,k))
    (right_copy : ∀ j ≤ m, ∀ k∈Ioo 0 (p^e+j), p^e≤k → P (p^e+j,k))
    (bal : (∑ v ∈ (entries (p^e+m)).filter P, v.1.choose v.2) =
       ∑ v ∈ (entries (p^e+m)).filter (fun v => ¬P v), v.1.choose v.2) :
    (∑ j ∈ range (m+1), ∑ k ∈ Ioc 0 j,
      if P (p^e+j,k) then (j.choose k:ZMod p) else 0) = 1 := by
  have hp := (Fact.out : p.Prime).pos
  have hq : 0<p^e := pow_pos hp _
  have row (j : ℕ) (hj : j ≤ m) :
      (∑ k ∈ Ioo 0 (p^e+j), if P (p^e+j,k) then (((p^e+j).choose k : ℕ):ZMod p) else 0) =
      (∑ k ∈ Ioc 0 j, if P (p^e+j,k) then (j.choose k:ZMod p) else 0) + ((2:ZMod p)^j-1) := by
    rw [← right_copy_sum (p:=p) (q:=p^e) (j:=j) hq]
    have hl : (∑ k ∈ Ioo 0 (p^e+j), if P (p^e+j,k) then (j.choose k:ZMod p) else 0) =
        ∑ k ∈ Ioc 0 j, if P (p^e+j,k) then (j.choose k:ZMod p) else 0 := by
      symm
      apply sum_subset_zero_on_sdiff
      · intro k hk; simp only [mem_Ioc,mem_Ioo] at hk ⊢; omega
      · intro k hk
        simp only [mem_sdiff,mem_Ioo,mem_Ioc,not_and] at hk
        have hx : j<k := by omega
        simp [Nat.choose_eq_zero_of_lt hx]
      · intros; rfl
    rw [← hl, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    by_cases h : P (p^e+j,k)
    · simp [h, translated_row]
    · simp [h, show ¬p^e≤k from fun hh => h (right_copy j hj k hk hh)]
  have hmass := congrArg (fun n : ℕ => (n:ZMod p)) (required_half _ P bal)
  push_cast at hmass
  rw [sum_filter, sum_entries_rows, show p^e+m+1 = p^e+(m+1) by omega, sum_range_add] at hmass
  have hz : (∑ r ∈ range (p^e), ∑ k ∈ Ioo 0 r,
      if P (r,k) then (r.choose k:ZMod p) else 0) = 0 := by
    refine sum_eq_zero fun r hr => sum_eq_zero fun k hk => ?_
    rw [if_neg (before r (mem_range.mp hr) k hk)]
  rw [hz, zero_add, sum_congr rfl (fun j hj => row j (by simpa using hj)),
    sum_add_distrib, sum_sub_distrib, pow_add _ (p^e) m] at hmass
  have two : (2:ZMod p)^(p^e) = 2 := by simp
  simp only [two, ZMod.natCast_self, zero_pow he.ne', zero_add, sum_const, card_range,
    nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at hmass
  have geom := geom_sum_mul (2:ZMod p) (m+1)
  rw [show (2:ZMod p)-1 = 1 by ring, mul_one, pow_succ] at geom
  linear_combination hmass - geom

lemma prime_obstruction {p : ℕ} [Fact p.Prime] (e m : ℕ) (he : 0<e)
    (P : ℕ × ℕ → Prop) [DecidablePred P]
    (before : ∀ r<p^e, ∀ k∈Ioo 0 r, ¬P (r,k))
    (left_copy : ∀ j ≤ m, ∀ k∈Ioo 0 (p^e+j), k≤j → ¬P (p^e+j,k))
    (right_copy : ∀ j ≤ m, ∀ k∈Ioo 0 (p^e+j), p^e≤k → P (p^e+j,k)) :
    (∑ v ∈ (entries (p^e+m)).filter P, v.1.choose v.2) ≠
       ∑ v ∈ (entries (p^e+m)).filter (fun v => ¬P v), v.1.choose v.2 := by
  intro bal
  have residue := spilled_mass e m he P before right_copy bal
  have zero : (∑ j ∈ range (m+1), ∑ k ∈ Ioc 0 j,
      if P (p^e+j,k) then (j.choose k:ZMod p) else 0) = 0 := by
    apply sum_eq_zero
    intro j hj
    apply sum_eq_zero
    intro k hk
    have hp := (Fact.out : p.Prime).pos
    have hq : 0<p^e := pow_pos hp _
    exact if_neg (left_copy j (by simpa using hj) k (by
      simp only [mem_Ioc,mem_Ioo] at hk ⊢; omega) (mem_Ioc.mp hk).2)
  exact zero_ne_one (zero.symm.trans residue)

/-- For a prime-power boundary index only a crossing of the left copy with
selected mass congruent to one can still give a balanced cut. -/
def H2 : Prop := ∀ (N p e : ℕ) [Fact p.Prime] (u d : ℚ), 2≤N → 0<e → p^e≤N → 0<u →
    (N:ℚ)+u ≤ d → d < (N:ℚ)+u*((N-1:ℕ):ℚ) →
    ((p^e-1:ℕ):ℚ)+u*((p^e-2:ℕ):ℚ) ≤ d → d < ((p^e+1:ℕ):ℚ)+u*((p^e:ℕ):ℚ) →
    d < (N:ℚ)+u*((N-p^e:ℕ):ℚ) →
    (∑ j ∈ Finset.range (N-p^e+1), ∑ k ∈ Finset.Ioc 0 j,
      if d<((p^e+j:ℕ):ℚ)+u*k then (j.choose k:ZMod p) else 0) = 1 →
    (∑ k ∈ Finset.Ioo 0 N, ((min N ⌊d-u*k⌋₊+1).choose (k+1)-1)) + N+1 ≠ 2^N
end OMA.R_mse_4815847_R2_H1_R2
