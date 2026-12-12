import Levin.Positivity

/-!
# Levin's weighted binomial inequality

Source: Bruce Levin, MathOverflow question 490637, and arXiv:2607.07837.
We use the same expectation as the finite statement mo-490637 by
@zarnab222-dev for Left To Solve. Here there is no upper cutoff.
-/

namespace Levin
open Finset

def weight (k : ℕ) : ℚ := (Nat.choose (2*k-1) k : ℚ)

def expectation (m : ℕ) (f : ℕ → ℕ) : ℚ :=
  (∑ k ∈ Icc 1 m, weight k * (f k : ℚ)) / ∑ k ∈ Icc 1 m, weight k

def numerator (n m : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 m, weight k * (Nat.choose (n-2*k) k : ℚ)

theorem weight_pos (m : ℕ) (hm : 1 ≤ m) : 0 < ∑ k ∈ Icc 1 m, weight k := by
  apply sum_pos'
  · intro k _
    unfold weight
    positivity
  · exact ⟨1, mem_Icc.mpr ⟨le_rfl,hm⟩, by norm_num [weight]⟩

theorem A_eq (n m : ℕ) (h : n/3 ≤ m) : A n = 1 + 2*numerator n m := by
  have he : range (m+1) = insert 0 (Icc 1 m) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [widen_A n m h, he, sum_insert (by simp), numerator, mul_sum]
  have hz : term n 0 = 1 := by simp [term, central]
  rw [hz]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hk' := (mem_Icc.mp hk).1
  cases k with
  | zero => omega
  | succ k =>
    unfold term weight
    rw [central_twice, show 2*(k+1)-1 = 2*k+1 by omega, mul_assoc]

/-- At seven the two expectations are equal after doubling the first. -/
theorem equality_seven :
    2 * expectation (7 / 3) (fun k => Nat.choose (7 - 1 - 2*k) k) =
        expectation (7 / 3) (fun k => Nat.choose (7 - 2*k) k) := by
  have h := gap_at_seven
  rw [D, A_eq 6 (7/3) (by decide), A_eq (6+1) (7/3) (by decide)] at h
  change 2 * (numerator 6 (7/3) / _) = numerator 7 (7/3) / _
  rw [← mul_div_assoc]
  exact congrArg (fun x : ℚ => x / ∑ k ∈ Icc 1 (7/3 : ℕ), weight k)
    (show 2*numerator 6 (7/3) = numerator 7 (7/3) by norm_num at h ⊢; linarith)

/-- Strictness holds throughout the infinite range n ≥ 8. -/
theorem strict_inequality (n : ℕ) (hn : 8 ≤ n) :
    2 * expectation (n / 3) (fun k => Nat.choose (n - 1 - 2*k) k) >
        expectation (n / 3) (fun k => Nat.choose (n - 2*k) k) := by
  have h := strict_gap (n-1) (by omega)
  rw [D, show n-1+1 = n by omega, A_eq (n-1) (n/3) (by omega),
    A_eq n (n/3) le_rfl] at h
  unfold expectation
  rw [← mul_div_assoc]
  exact div_lt_div_of_pos_right (show numerator n (n/3) < 2 * numerator (n-1) (n/3)
    by linarith) (weight_pos (n/3) (by omega))

/-- The full inequality, for every integer n ≥ 7. -/
theorem weighted_binomial (n : ℕ) (hn : 7 ≤ n) :
    2 * expectation (n / 3) (fun k => Nat.choose (n - 1 - 2*k) k) ≥
        expectation (n / 3) (fun k => Nat.choose (n - 2*k) k) := by
  rcases hn.eq_or_lt with rfl | h
  · exact equality_seven.ge
  exact (strict_inequality n h).le

end Levin
