import Levin.Recurrence

/-!
# Positivity of the gap

The recurrence for a single change has a negative coefficient. Substituting
the preceding recurrence once removes it. All coefficients in the new
identity are nonnegative from index one onward.
-/

namespace Levin

theorem two_steps (n : ℕ) :
    ((n:ℚ)+6)*(n+5)*change (n+4) =
      ((n:ℚ)^2 + 3*n - 4)*change (n+2) +
      (4*(n:ℚ)^2 + 32*n + 64)*change (n+1) +
      ((n:ℚ)+3)*(4*n+10)*change n +
      2*((n:ℚ)+3)*D n + 2*((n:ℚ)+5)*D (n+1) := by
  have g := change_recurrence (n+1)
  push_cast at g
  linear_combination ((n:ℚ)+5)*g + ((n:ℚ)+3)*change_recurrence n

theorem propagate {n : ℕ} (hn : 1 ≤ n) (hd : 1 < D n) (he : 1 < D (n+1))
    (h₀ : 0 < change n) (h₁ : 0 < change (n+1)) (h₂ : 0 < change (n+2)) :
    0 < change (n+4) := by
  have h : (1:ℚ) ≤ n := by exact_mod_cast hn
  have hc : 0 ≤ (n:ℚ)^2 + 3*n - 4 := by nlinarith
  have hp : 0 < D n := by linarith
  have hq : 0 < D (n+1) := by linarith
  apply pos_of_mul_pos_right (a := ((n:ℚ)+6)*(n+5)) _ (by positivity)
  rw [two_steps]
  have hx := mul_nonneg hc h₂.le
  positivity

/-- Only indices 12 through 15 are needed to start the induction. -/
theorem increasing_tail (m : ℕ) (hm : 12 ≤ m) :
    1 < D m ∧ 0 < change m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m < 16
    · interval_cases m <;> decide +kernel
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, m = n+4 := ⟨m-4,by omega⟩
    have d := ih (n+3) (by omega) (by omega)
    have a := ih n (by omega) (by omega)
    have b := ih (n+1) (by omega) (by omega)
    have c := ih (n+2) (by omega) (by omega)
    exact ⟨lt_trans d.1 (sub_pos.mp d.2),
      propagate (by omega) a.1 b.1 a.2 b.2 c.2⟩

theorem gap_at_seven : D 6 = 1 := by decide +kernel

theorem strict_gap (n : ℕ) (hn : 7 ≤ n) : 1 < D n := by
  by_cases h : n < 12
  · interval_cases n <;> decide +kernel
  exact (increasing_tail n (by omega)).1

end Levin
