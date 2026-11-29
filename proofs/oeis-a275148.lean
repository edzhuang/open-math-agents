import OMAStatements.S_oeis_a275148
import Mathlib

open OMA.S_oeis_a275148 Polynomial
open Nat hiding Prime
open scoped Function

theorem OMA.solution : type_of% @OMA.S_oeis_a275148.main := by
  intro hB
  have hprimes : (Set.ofPred Nat.Prime).Infinite := infinite_setOfPred_prime
  have hexists : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ (n + k ^ 2).Prime := by
    intro n hn
    let f : ℤ[X] := X ^ 2 + C (n : ℤ)
    have hmonic : f.Monic := monic_X_pow_add_C (a := (n : ℤ)) (n := 2) two_ne_zero
    have hlead : 0 < f.leadingCoeff := by
      rw [leadingCoeff_X_pow_add_C (by decide : 0 < 2)]
      decide
    have hirr : Irreducible f := by
      rw [hmonic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
      refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
      · have hinj : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
        have hdeg : (f.map (algebraMap ℤ ℚ)).natDegree = 2 := by
          rw [natDegree_map_eq_of_injective hinj]
          show (X ^ 2 + C (n : ℤ)).natDegree = 2
          exact natDegree_X_pow_add_C
        rw [hdeg]
        decide
      · intro x hx
        rw [IsRoot, eval_map] at hx
        simp [f, eval₂_add, eval₂_pow, eval₂_X] at hx
        have hsq : (0 : ℚ) ≤ x ^ 2 := sq_nonneg x
        have hn0 : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
        linarith
    have hgcd : ∀ p : ℕ, p.Prime → ∃ x : ℤ, ¬ (p : ℤ) ∣ f.eval x := by
      intro p hp
      by_cases h0 : (p : ℤ) ∣ f.eval 0
      · refine ⟨1, ?_⟩
        intro h1
        have hsub : (p : ℤ) ∣ f.eval 1 - f.eval 0 := dvd_sub h1 h0
        have heq : f.eval 1 - f.eval 0 = 1 := by
          simp [f]
        rw [heq] at hsub
        exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hsub)
      · exact ⟨0, h0⟩
    have hinf := hB f hirr hlead hgcd
    obtain ⟨k, hkmem, hkpos⟩ := hinf.exists_gt 0
    refine ⟨k, Nat.succ_le_of_lt hkpos, ?_⟩
    have hkprime : _root_.Prime (f.eval (k : ℤ)) := hkmem
    have heval : f.eval (k : ℤ) = (n + k ^ 2 : ℕ) := by
      simp [f, eval_add, eval_X, pow_two]
      ring
    rw [heval, Int.prime_iff_natAbs_prime, Int.natAbs_natCast] at hkprime
    exact hkprime
  refine ⟨hexists, ?_⟩
  rw [Set.infinite_iff_exists_gt]
  intro N
  let M : ℕ := (Finset.Icc 1 N).sup A085099
  have hunb : ∃ n : ℕ, 1 ≤ n ∧ M < A085099 n := by
    let q : Fin M → ℕ := fun i => nth Nat.Prime i
    let a : Fin M → ℕ := fun i =>
      let k := i.val + 1
      (q i - k ^ 2 % q i) % q i
    have hqpos : ∀ i : Fin M, 0 < q i := fun i =>
      Nat.Prime.pos (nth_mem_of_infinite hprimes i)
    have hqne : ∀ i : Fin M, q i ≠ 0 := fun i => (hqpos i).ne'
    have hs : ∀ i ∈ (Finset.univ : Finset (Fin M)), q i ≠ 0 := fun i _ => hqne i
    have hpp : Set.Pairwise (Finset.univ : Finset (Fin M)) (Coprime on q) := by
      intro i _ j _ hij
      have hneq : q i ≠ q j := by
        intro h
        exact hij (Fin.ext ((nth_strictMono hprimes).injective h))
      exact (coprime_primes (nth_mem_of_infinite hprimes i) (nth_mem_of_infinite hprimes j)).2 hneq
    let n0 := chineseRemainderOfFinset a q (Finset.univ : Finset (Fin M)) hs hpp
    let Mod : ℕ := ∏ i : Fin M, q i
    have hMpos : 0 < Mod := by
      refine Finset.prod_pos ?_
      intro i _
      exact hqpos i
    let n : ℕ := n0.val + Mod
    have hn1 : 1 ≤ n := by
      have : 1 ≤ Mod := Nat.succ_le_of_lt hMpos
      exact le_trans this (Nat.le_add_left _ _)
    have hkill : ∀ k : ℕ, 1 ≤ k → k ≤ M → ¬ (n + k ^ 2).Prime := by
      intro k hk1 hkM
      let i : Fin M := ⟨k - 1, by omega⟩
      have hik : i.val + 1 = k := by
        change (k - 1) + 1 = k
        exact Nat.sub_add_cancel hk1
      have hqi : Nat.Prime (q i) := nth_mem_of_infinite hprimes i
      have hdivM : q i ∣ Mod := Finset.dvd_prod_of_mem q (Finset.mem_univ i)
      have hncong : n ≡ a i [MOD q i] := by
        have h0 : n0.val ≡ a i [MOD q i] := n0.prop i (Finset.mem_univ i)
        have hM0 : Mod ≡ 0 [MOD q i] := (modEq_zero_iff_dvd).2 hdivM
        simpa using h0.add hM0
      have ha_lt : a i < q i := Nat.mod_lt _ (hqpos i)
      have hnmod : n % q i = a i := by
        have h := hncong
        rw [ModEq] at h
        simpa [Nat.mod_eq_of_lt ha_lt] using h
      have hr : k ^ 2 % q i < q i := Nat.mod_lt _ (hqpos i)
      have hsum : (n + k ^ 2) % q i = 0 := by
        rw [Nat.add_mod, hnmod]
        have har : (a i + k ^ 2 % q i) % q i = 0 := by
          have ha_def : a i = (q i - k ^ 2 % q i) % q i := by
            simp only [a, hik]
          rw [ha_def]
          set r := k ^ 2 % q i
          by_cases hr0 : r = 0
          · rw [hr0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.zero_mod]
          · have hsub_lt : q i - r < q i := Nat.sub_lt (hqpos i) (Nat.pos_of_ne_zero hr0)
            rw [Nat.mod_eq_of_lt hsub_lt]
            have hrle : r ≤ q i := le_of_lt hr
            rw [Nat.sub_add_cancel hrle, Nat.mod_self]
        simpa using har
      have hdvd : q i ∣ n + k ^ 2 := dvd_of_mod_eq_zero hsum
      have hqle : q i ≤ Mod :=
        Finset.single_le_prod' (s := Finset.univ) (f := q)
          (fun j _ => le_of_lt (Nat.Prime.one_lt (nth_mem_of_infinite hprimes j)))
          (Finset.mem_univ i)
      have hlt : q i < n + k ^ 2 := by
        have hMn : Mod ≤ n := Nat.le_add_left _ _
        have hk2 : 1 ≤ k ^ 2 := by
          have : 1 ≤ k := hk1
          nlinarith
        omega
      have hquot : 1 < (n + k ^ 2) / q i := by
        have hpos : 0 < (n + k ^ 2) / q i :=
          Nat.div_pos (le_of_lt hlt) (Nat.Prime.pos hqi)
        by_contra hle
        have hone : (n + k ^ 2) / q i = 1 := by omega
        have : n + k ^ 2 = q i := by
          rw [← Nat.mul_div_cancel' hdvd, hone, mul_one]
        omega
      rw [← Nat.mul_div_cancel' hdvd]
      exact Nat.not_prime_mul (Nat.Prime.ne_one hqi) (ne_of_gt hquot)
    have hne : {k : ℕ | 1 ≤ k ∧ (n + k ^ 2).Prime}.Nonempty := by
      obtain ⟨k, hk1, hkp⟩ := hexists n hn1
      exact ⟨k, hk1, hkp⟩
    have hmem := sInf_mem hne
    refine ⟨n, hn1, ?_⟩
    by_contra hle
    have hAle : A085099 n ≤ M := le_of_not_gt hle
    exact hkill (A085099 n) hmem.1 hAle hmem.2
  obtain ⟨n, hn, hnM⟩ := hunb
  let S : Set ℕ := {j | 1 ≤ j ∧ M < A085099 j}
  have hS : S.Nonempty := ⟨n, hn, hnM⟩
  let m := sInf S
  have hm : m ∈ S := sInf_mem hS
  have hmin : ∀ j : ℕ, j < m → ¬ (1 ≤ j ∧ M < A085099 j) := by
    intro j hj hjS
    have hjmem : j ∈ S := hjS
    have : m ≤ j := Nat.sInf_le hjmem
    omega
  have hmrec : IsRecord m := by
    refine ⟨hm.1, ?_⟩
    intro j hj hjm
    have hnot := hmin j hjm
    have hle : A085099 j ≤ M := by
      by_contra hgt
      exact hnot ⟨hj, lt_of_not_ge hgt⟩
    exact lt_of_le_of_lt hle hm.2
  have hmN : N < m := by
    by_contra h
    have hmle : m ≤ N := le_of_not_gt h
    have hmI : m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hm.1, hmle⟩
    have hleM : A085099 m ≤ M := Finset.le_sup (f := A085099) hmI
    exact not_lt_of_ge hleM hm.2
  exact ⟨m, hmrec, hmN⟩
