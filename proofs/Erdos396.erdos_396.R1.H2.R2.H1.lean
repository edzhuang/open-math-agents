import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2
-- Credit: @edzhuang
-- Kummer's theorem for the central binomial coefficient: the p-adic valuation of choose (2n) n
-- is the number of j >= 1 with p ^ j <= n % p ^ j + n % p ^ j (carries when adding n to n in
-- base p). Every j counted by the statement lies in the range 1 <= j <= log p (2n).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2.H1 := by
  intro p n hp
  have hkey : (Nat.centralBinom n).factorization p =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
        (fun i => p ^ i ≤ n % p ^ i + (2 * n - n) % p ^ i)).card := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.factorization_choose hp (by omega) (Nat.lt_succ_self _)
  rw [hkey]
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter, Finset.mem_Icc] at hj
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨hj.1.1, by omega⟩, ?_⟩
  have h2 : 2 * n - n = n := by omega
  rw [h2]
  omega
