import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Two finite sums for Levin's binomial inequality

The two sums use the central binomial coefficient, including the term
at zero. They are the sequences A and B in Bruce Levin, arXiv:2607.07837,
equations (2.3)–(2.4). We derive a recurrence directly by Pascal's rule.
Generated with OpenAI Codex under Samir Kahvedzic's direction.
-/

namespace Levin
open Finset

def central (k : ℕ) : ℚ := (Nat.choose (2*k) k : ℚ)

def term (n k : ℕ) : ℚ := central k * (Nat.choose (n-2*k) k : ℚ)

def A (n : ℕ) : ℚ := ∑ k ∈ range (n/3+1), term n k

def B (n : ℕ) : ℚ := ∑ k ∈ range (n/3+1), k * term n k

theorem term_zero {n k : ℕ} (h : n < 3*k) : term n k = 0 := by
  simp [term, Nat.choose_eq_zero_of_lt (show n-2*k < k by omega)]

theorem widen_A (n m : ℕ) (h : n/3 ≤ m) :
    A n = ∑ k ∈ range (m+1), term n k := by
  refine sum_subset (range_mono (Nat.succ_le_succ h)) ?_
  intro k _ hk
  rw [mem_range] at hk
  exact term_zero (by omega)

theorem widen_B (n m : ℕ) (h : n/3 ≤ m) :
    B n = ∑ k ∈ range (m+1), k * term n k := by
  refine sum_subset (range_mono (Nat.succ_le_succ h)) ?_
  intro k _ hk
  rw [mem_range] at hk
  rw [term_zero (show n < 3*k by omega), mul_zero]

theorem central_twice (k : ℕ) :
    central (k+1) = 2 * (Nat.choose (2*k+1) (k+1) : ℚ) := by
  have he := Nat.choose_symm (show k+1 ≤ 2*k+1 by omega)
  rw [show 2*k+1-(k+1) = k by omega] at he
  unfold central
  rw [show 2*(k+1) = 2*k+1+1 by omega, Nat.choose_succ_succ', he, Nat.cast_add]
  ring

theorem central_next (k : ℕ) :
    ((k:ℚ)+1)*central (k+1) = (4*k+2)*central k := by
  have h := congrArg (fun x : ℕ => (x:ℚ)) (Nat.add_one_mul_choose_eq (2*k) k)
  push_cast at h
  rw [central_twice, central]
  linear_combination -2*h

private theorem left_step (n k : ℕ) :
    ((n:ℚ)+1) * (term (n+1) k - term n k) =
        3*(k*term (n+1) k) - 2*(k*term n k) := by
  by_cases hk : n+1 < 3*k
  · rw [term_zero hk,term_zero (show n < 3*k by omega)]
    ring
  have h := congrArg (fun x : ℕ => (x:ℚ)) (Nat.choose_mul_succ_eq (n-2*k) k)
  rw [show n-2*k+1 = n+1-2*k by omega] at h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show k ≤ n+1-2*k by omega),
    Nat.cast_sub (show 2*k ≤ n+1 by omega)] at h
  push_cast at h
  unfold term
  linear_combination -central k * h

private theorem right_step (n k : ℕ) :
    (((k:ℚ)+1)*term (n+3) (k+1)) - ((k:ℚ)+1)*term (n+2) (k+1) =
       4*(k*term n k)+2*term n k := by
  by_cases hk : n < 3*k
  · rw [term_zero hk,term_zero (show n+3 < 3*(k+1) by omega),
      term_zero (show n+2 < 3*(k+1) by omega)]
    ring
  unfold term
  rw [show n+3-2*(k+1) = n-2*k+1 by omega,
    show n+2-2*(k+1) = n-2*k by omega, Nat.choose_succ_succ', Nat.cast_add]
  linear_combination (Nat.choose (n-2*k) k : ℚ) * central_next k

theorem first_relation (n : ℕ) :
    ((n:ℚ)+1)*(A (n+1)-A n) = 3*B (n+1)-2*B n := by
  rw [widen_A (n+1) (n+1) (by omega), widen_A n (n+1) (by omega),
    widen_B (n+1) (n+1) (by omega), widen_B n (n+1) (by omega),
    ← sum_sub_distrib, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => left_step n k

theorem second_relation (n : ℕ) :
    B (n+3)-B (n+2) = 4*B n+2*A n := by
  rw [widen_B (n+3) (n+1) (by omega), widen_B (n+2) (n+1) (by omega),
    widen_B n n (by omega), widen_A n n (by omega),
    ← sum_sub_distrib, sum_range_succ', mul_sum, mul_sum, ← sum_add_distrib]
  simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero, Nat.cast_add, Nat.cast_one]
  exact sum_congr rfl fun k _ => right_step n k

/-- Eliminate the auxiliary sum B using adjacent values of both relations. -/
theorem recurrence (n : ℕ) :
    ((n:ℚ)+4)*A (n+4) - (2*n+7)*A (n+3) + (n+3:ℚ)*A (n+2) -
      (4*n+10)*A (n+1) + (4*n+8)*A n = 0 := by
  have h := first_relation (n+3)
  have g := first_relation (n+2)
  push_cast at h g
  linear_combination h - g - 4*first_relation n + 3*second_relation (n+1) - 2*second_relation n

/-- The gap at index n+1, with the k = 0 term included. -/
def D (n : ℕ) : ℚ := 2*A n - A (n+1)

/-- The change in the gap. -/
def change (n : ℕ) : ℚ := D (n+1) - D n

theorem gap_recurrence (n : ℕ) :
    ((n:ℚ)+5)*D (n+4) - (2*n+7)*D (n+3) + (n+4:ℚ)*D (n+2) -
      (4*n+12)*D (n+1) + (4*n+8)*D n = 0 := by
  have g := recurrence (n+1)
  push_cast at g
  unfold D
  linear_combination 2 * recurrence n - g

theorem change_recurrence (n : ℕ) :
    ((n:ℚ)+5)*change (n+3) =
      (n+2:ℚ)*change (n+2) - 2*change (n+1) + (4*n+10)*change n + 2*D n := by
  unfold change
  linear_combination gap_recurrence n

end Levin
