-- SPDX-License-Identifier: Apache-2.0
-- Samir Kahvedzic, assisted by OpenAI Codex (GPT-6).
import Deficit

/-!
Prime powers obstruct a much larger class of cuts than straight lines.
Here P marks the excluded cells and is upward closed in row and column.
The contribution from a column of the included set is bounded by the
hockey-stick sum up to the largest height allowed in that column.
-/

namespace PascalCut

open Finset OMA.S_mse_4815847 OMA.R_mse_4815847_R2 OMA.R_mse_4815847_R2_H1_R2

def Upward (P : ℕ × ℕ → Prop) : Prop :=
  ∀ ⦃r k s l : ℕ⦄, r ≤ s → k ≤ l → P (r,k) → P (s,l)

def Balanced (N : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] : Prop :=
    (∑ v ∈ (entries N).filter P, v.1.choose v.2) =
     ∑ v ∈ (entries N).filter (fun v => ¬P v), v.1.choose v.2

variable {N q : ℕ} {P : ℕ × ℕ → Prop} [DecidablePred P]

lemma column_bound (k : ℕ) (hk : k < N) (h : ℕ) (hh : k ≤ h)
    (stop : ∀ r ∈ Ioc k N, ¬P (r,k) → r ≤ h) :
    (∑ r ∈ Ioc k N, if ¬P (r,k) then r.choose k else 0) ≤
      (min N h + 1).choose (k+1) - 1 := by
  rw [← sum_filter]
  have sub : (Ioc k N).filter (fun r => ¬P (r,k)) ⊆ Ioc k (min N h) := by
    intro r hr
    obtain ⟨hr, hP⟩ := mem_filter.mp hr
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hr).1, le_min (mem_Ioc.mp hr).2 (stop r hr hP)⟩
  apply (sum_le_sum_of_subset sub).trans
  have := col_sum_add (le_min hk.le hh)
  omega

/-- All the cells in column q and beyond, and all bottom cells at or
beyond column N−q, are excluded. The shortfall is at least q. -/
theorem mass_deficit (hq : 0 < q) (hl : q < N)
    (edge : ∀ r k, k < r → q ≤ k → P (r,k))
    (base : ∀ k, N-q ≤ k → P (N,k)) :
    (∑ v ∈ (entries N).filter (fun v => ¬P v), v.1.choose v.2) + N+1+q ≤ 2^N := by
  let h (k : ℕ) := if q ≤ k then min k (N-1) else if N-q ≤ k then N-1 else N
  have bound := deficit hq hl h (fun k hk => by simp [h, hk])
    (fun k hk => by simp only [h, if_pos hk]; split_ifs <;> omega)
  rw [sum_filter, sum_entries_cols]
  refine le_trans ?_ bound
  gcongr with k hk
  rw [mem_Ioo] at hk
  apply column_bound k hk.2 (h k) (by unfold h; split_ifs <;> omega)
  intro r hr hp
  obtain ⟨hrk, hrN⟩ := mem_Ioc.mp hr
  have hlt : ¬q ≤ k := fun he => hp (edge r k hrk he)
  simp only [h, if_neg hlt]
  split_ifs with hb
  · have ne : r ≠ N := by rintro rfl; exact hp (base k hb)
    omega
  · exact hrN

/-- If the switch on the right edge is within one row of a prime power,
the included and excluded weights cannot balance. -/
theorem prime_boundary {p e : ℕ} (hp : p.Prime) (he : 0 < e) (hN : p^e ≤ N)
    (up : Upward P) (early : ¬P (p^e-1,p^e-2)) (late : P (p^e+1,p^e)) :
    ¬Balanced N P := by
  let : Fact p.Prime := ⟨hp⟩
  have pos := pow_pos hp.pos e
  have edge (r k : ℕ) (hr : k < r) (hk : p^e ≤ k) : P (r,k) :=
    up (by omega) hk late
  intro bal
  by_cases bottom : P (N,N-p^e) ∧ p^e < N
  · have mass := mass_deficit pos bottom.2 edge (fun k hk => up le_rfl hk bottom.1)
    have half := required_half N P bal
    rw [show (∑ v ∈ (entries N).filter P, v.1.choose v.2) =
      ∑ v ∈ (entries N).filter (fun v => ¬P v), v.1.choose v.2 from bal] at half
    omega
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hN
    apply prime_obstruction e m he P _ _ _ bal
    · intro r hr k hk hP
      rw [mem_Ioo] at hk
      exact early (up (by omega) (by omega) hP)
    · intro j hj k hv hk hP
      rw [mem_Ioo] at hv
      exact bottom ⟨up (by omega) (by omega) hP, by omega⟩
    · intro j _ k hk hq
      exact edge _ _ (mem_Ioo.mp hk).2 hq

/-- If row r is the last full row, neither r nor r+1 can be a prime power.
The predicate is on all grid points, so we can also compare unused endpoints. -/
theorem adjacent {r : ℕ} (hr : r < N) (up : Upward P)
    (last : ¬P (r,r-1)) (next : P (r+1,r)) (bal : Balanced N P)
    {p e : ℕ} (hp : p.Prime) (he : 0 < e) : p^e ≠ r ∧ p^e ≠ r+1 := by
  constructor
  · intro eq
    exact prime_boundary hp he (by omega) up
      (fun h => last (up (by omega) (by omega) h))
      (up (by omega) (by omega) next) bal
  · intro eq
    exact prime_boundary hp he (by omega) up
      (fun h => last (up (by omega) (by omega) h))
      (up (by omega) (by omega) next) bal

/-- Straight cuts with nonnegative coefficients are a special case.
The theorem also applies when some cells lie exactly on the threshold. -/
theorem line_boundary {p e : ℕ} (hp : p.Prime) (he : 0 < e) (hN : p^e ≤ N)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (early : a * (p^e-1 : ℕ) + b * (p^e-2 : ℕ) ≤ c)
    (late : c < a * (p^e+1 : ℕ) + b * (p^e : ℕ)) :
    ¬Balanced N (fun v => c < a*v.1 + b*v.2) := by
  refine prime_boundary hp he hN ?_ (not_lt.mpr early) late
  intro r k s l hrs hkl h
  exact lt_of_lt_of_le h (add_le_add
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrs) ha)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkl) hb))

/-- The gap q is attained at N = 2q. The included region consists of all
columns with index below q. This is a straight vertical cut. -/
theorem sharp (hq : 0 < q) :
    (∑ v ∈ (entries (2*q)).filter (fun v => v.2 < q), v.1.choose v.2)
      + 2*q + 1 + q = 2^(2*q) := by
  have mass : (∑ v ∈ (entries (2*q)).filter (fun v => v.2 < q), v.1.choose v.2) =
      ∑ k ∈ Ioo 0 q, ∑ r ∈ Ioc k (2*q), r.choose k := by
    rw [sum_filter, sum_entries_cols]
    simp only [← ite_sum_zero, ← sum_filter]
    congr 1
    ext k
    simp only [mem_filter, mem_Ioo]
    omega
  have cols := sum_congr (s₁ := Ioo 0 q) rfl (fun k hk =>
    col_sum_add (show k ≤ 2*q by rw [mem_Ioo] at hk; omega))
  simp only [sum_add_distrib, sum_const, Nat.card_Ioo, smul_eq_mul, mul_one,
    Nat.choose_succ_succ, Nat.succ_eq_add_one] at cols
  have total := two_ranges hq (by omega : q < 2*q)
  rw [show 2*q-q = q by omega] at total
  rw [mass]
  omega

end PascalCut
