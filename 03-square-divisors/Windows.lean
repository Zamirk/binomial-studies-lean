import Slots
import Digits

-- SPDX-License-Identifier: Apache-2.0
-- Samir Kahvedzic with OpenAI Codex.
-- The target statement is from @bennybuoy's reduction, OMA #104467.

namespace SquareDigits
open Finset

/-- Add the repeated-prime estimates for primes up to K. -/
theorem smallBound (r N : ℕ) (hN : 2^(2*r^2 + 14*r + 2) ≤ N)
    (K : ℕ) (hK : K ≤ 2^r) :
    ∃ E : Finset ℕ, 2^(2*r) * E.card ≤ K * (3*N) ∧
      ∀ n < N, ∀ p ≤ K, Nat.Prime p → p^2 ∣ n →
        n.centralBinom.factorization p < n.factorization p → n ∈ E := by
  induction K with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    intro n hn p hp pr
    have := pr.two_le
    omega
  | succ K ih =>
    obtain ⟨E,hE,he⟩ := ih (by omega)
    by_cases h : Nat.Prime (K+1)
    · let F := (range N).filter (fun n =>
        (K+1)^2 ∣ n ∧ n.centralBinom.factorization (K+1) < n.factorization (K+1))
      have hF : 2^(2*r) * F.card ≤ 3*N := repeated_rate (K+1) r N h hK hN
      refine ⟨E ∪ F,?_,?_⟩
      · refine (Nat.mul_le_mul_left _ (card_union_le E F)).trans ?_
        rw [mul_add,add_mul,one_mul]
        exact Nat.add_le_add hE hF
      intro n hn p hp pr div bad
      rcases lt_or_eq_of_le hp with lt | rfl
      · exact mem_union_left _ (he n hn p (by omega) pr div bad)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hn,div,bad⟩)
    · refine ⟨E,hE.trans (Nat.mul_le_mul_right _ (by omega)),?_⟩
      intro n hn p hp pr
      have ne : p ≠ K+1 := by rintro rfl; contradiction
      exact he n hn p (by omega) pr

/-- Small primes cost 3N and the square cover costs N after scaling by 2^r. -/
theorem exceptional (r N : ℕ) (hN : 2^(2*r^2 + 14*r + 2) ≤ N) :
    ∃ T : Finset ℕ, 2^r * T.card ≤ 4*N ∧
      ∀ n < N, ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p →
        n.centralBinom.factorization p < n.factorization p → n ∈ T := by
  have pos : 0 < 2^r := by positivity
  obtain ⟨E,hE,he⟩ := smallBound r N hN (2^r) le_rfl
  rw [two_mul r, pow_add, mul_assoc] at hE
  have cap := Nat.le_of_mul_le_mul_left hE pos
  let F := (Ioc N.sqrt ((N-1)/2^r)).image (SquareSlots.decode N)
  have fcap : 2^r * F.card ≤ N := by
    have hcard : F.card ≤ (N-1)/2^r :=
      card_image_le.trans (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _)
    exact (Nat.mul_le_mul_left _ hcard).trans ((Nat.mul_div_le _ _).trans (Nat.sub_le _ _))
  refine ⟨E ∪ F,?_,?_⟩
  · have h := Nat.mul_le_mul_left (2^r) (card_union_le E F)
    rw [mul_add] at h
    omega
  intro n hn p hp high bad
  obtain ⟨pr,_,nz⟩ := Nat.mem_primeFactors.mp hp
  have div := (pr.pow_dvd_iff_le_factorization nz).mpr high
  rcases le_or_gt p (2^r) with lo | big
  · exact mem_union_left _ (he n hn p lo pr div bad)
  obtain ⟨k,eq⟩ := div
  have hk : 0 < k := by by_contra! h; simp [show k=0 by omega] at eq; contradiction
  obtain ⟨u,hu,hu'⟩ := SquareSlots.pack pos big hk (eq ▸ hn.le : p^2*k ≤ N)
  exact mem_union_right _ (mem_image.mpr ⟨u,hu,hu'.trans eq.symm⟩)

/-- An explicit finite bound, uniform in the window length. -/
theorem windowRate (L r N : ℕ) (hN : 2^(2*r^2 + 14*r + 2) ≤ N+L) :
    2^r * ((range N).filter (fun a =>
      ∃ i ∈ range (L + 1), ∃ p ∈ (a + i).primeFactors,
        2 ≤ (a + i).factorization p ∧
        (a + i).centralBinom.factorization p < (a + i).factorization p)).card ≤
    4*(L+1)*(N+L) := by
  classical
  obtain ⟨T,hT,hit⟩ := exceptional r (N+L) hN
  let W := (range (L+1) ×ˢ T).image (fun z => z.2 - z.1)
  have hcard : W.card ≤ (L+1)*T.card := card_image_le.trans (by simp [card_product])
  have cost : 2^r * W.card ≤ 4*(L+1)*(N+L) := by
    refine (Nat.mul_le_mul_left _ hcard).trans ?_
    rw [mul_left_comm, mul_comm 4 (L+1), mul_assoc]
    exact Nat.mul_le_mul_left _ hT
  refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans cost
  intro a ha
  obtain ⟨ha',i,hi,p,hp,h2,bad⟩ := mem_filter.mp ha
  have := mem_range.mp ha'
  have := mem_range.mp hi
  have hm := hit (a+i) (by omega) p hp h2 bad
  exact mem_image.mpr ⟨(i,a+i),mem_product.mpr ⟨hi,hm⟩,Nat.add_sub_cancel a i⟩

end SquareDigits

theorem SquareDigits.zeroDensity :
    ∀ L D : ℕ, ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    D * ((Finset.range N).filter (fun a =>
      ∃ i ∈ Finset.range (L + 1), ∃ p ∈ (a + i).primeFactors,
        2 ≤ (a + i).factorization p ∧
        (a + i).centralBinom.factorization p < (a + i).factorization p)).card ≤ N := by
  intro L D
  let r := Nat.log 2 (8*(L+1)*D) + 1
  refine ⟨max L (2^(2*r^2+14*r+2)),?_⟩
  intro N hN
  have hr : 8*(L+1)*D ≤ 2^r := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have bound := SquareDigits.windowRate L r N (by omega)
  have hL : N+L ≤ 2*N := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 8*(L+1))
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ hr).trans (bound.trans ?_)
  exact (Nat.mul_le_mul_left _ hL).trans_eq (by ring)
