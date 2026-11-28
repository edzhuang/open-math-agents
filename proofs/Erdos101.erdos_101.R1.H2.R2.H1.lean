import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2

-- Step Erdos101.erdos_101.R1.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2
-- Credit: @edzhuang
-- A nonzero polynomial F of total degree at most d vanishes identically on at most d lines.
-- Take a point v with F v ≠ 0 and look at the lines v + t (1, s) through v. For all but finitely
-- many slopes s this line meets every given line (it is parallel to at most finitely many) and
-- meets distinct given lines at distinct parameters t (two lines share at most one point, and
-- that point is not v). For such s the one-variable polynomial t ↦ F (v + t (1, s)) is nonzero,
-- has degree at most d, and has a different root for every given line.

namespace OMA.P_Erdos101_R1_H2_R2_H1

open EuclideanGeometry
open scoped Polynomial

/-- Restriction of a plane polynomial to a parametrised line. -/
lemma restrict_eval (F : MvPolynomial (Fin 2) ℝ) (v w : ℝ²) (t : ℝ) :
    Polynomial.eval t (MvPolynomial.aeval
      (fun i => (Polynomial.C (v i) + Polynomial.C (w i) * Polynomial.X : ℝ[X])) F) =
      MvPolynomial.eval (fun i => (v + t • w) i) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, Polynomial.eval_mul, hp]
    simp
    ring_nf
    simp

lemma restrict_degree (F : MvPolynomial (Fin 2) ℝ) (d : ℕ) (hd : F.totalDegree ≤ d) (v w : ℝ²) :
    (MvPolynomial.aeval
      (fun i => (Polynomial.C (v i) + Polynomial.C (w i) * Polynomial.X : ℝ[X])) F).natDegree
      ≤ d := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have h1 : ∀ i : Fin 2,
      (Polynomial.C (v i) + Polynomial.C (w i) * Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
    intro i
    compute_degree
  have h2 : (∏ i : Fin 2,
      (Polynomial.C (v i) + Polynomial.C (w i) * Polynomial.X : ℝ[X]) ^ m i).natDegree ≤
      ∑ i : Fin 2, m i := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro i _
    exact (Polynomial.natDegree_pow_le_of_le (m i) (h1 i)).trans (by simp)
  have h3 : ∑ i : Fin 2, m i ≤ F.totalDegree := by
    have h := MvPolynomial.le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  rw [← Polynomial.C_eq_algebraMap]
  exact (Polynomial.natDegree_C_mul_le _ _).trans (h2.trans (h3.trans hd))

/-- A line through `v` of slope `w 1` meets the line through `x, y` unless they are parallel. -/
lemma meet (v w x y : ℝ²) (hw0 : w 0 = 1) (h : w 1 * (y 0 - x 0) ≠ y 1 - x 1) :
    ∃ t : ℝ, v + t • w ∈ line[ℝ, x, y] := by
  have hden : w 1 * (y 0 - x 0) - (y 1 - x 1) ≠ 0 := sub_ne_zero.mpr h
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r * (w 1 * (y 0 - x 0) - (y 1 - x 1)) =
      x 1 - v 1 - w 1 * (x 0 - v 0) := ⟨_, div_mul_cancel₀ _ hden⟩
  refine ⟨x 0 - v 0 + r * (y 0 - x 0), ?_⟩
  have heq : v + (x 0 - v 0 + r * (y 0 - x 0)) • w = AffineMap.lineMap x y r := by
    rw [AffineMap.lineMap_apply_module]
    ext i
    fin_cases i
    · simp [hw0]
      ring
    · simp
      linear_combination hr
  rw [heq]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- Two lines sharing two distinct points are equal. -/
lemma two_lines {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : ∃ x y : ℝ², x ≠ y ∧ L1 = line[ℝ, x, y])
    (h2 : ∃ x y : ℝ², x ≠ y ∧ L2 = line[ℝ, x, y])
    {q q' : ℝ²} (hq1 : q ∈ L1) (hq1' : q' ∈ L1) (hq2 : q ∈ L2) (hq2' : q' ∈ L2)
    (hne : q ≠ q') : L1 = L2 := by
  obtain ⟨x, y, -, rfl⟩ := h1
  obtain ⟨x', y', -, rfl⟩ := h2
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hq1 hq1' hne).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hq2 hq2' hne)

end OMA.P_Erdos101_R1_H2_R2_H1

open OMA.P_Erdos101_R1_H2_R2_H1 EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2.H1 := by
  intro d F hF hd A hA
  classical
  obtain ⟨x0, hx0⟩ : ∃ x : Fin 2 → ℝ, MvPolynomial.eval x F ≠ 0 := by
    by_contra hcon
    refine hF (MvPolynomial.funext (fun x => ?_))
    rw [map_zero]
    by_contra h
    exact hcon ⟨x, h⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ², (fun i => v i) = x0 := ⟨WithLp.toLp 2 x0, rfl⟩
  have hvF : MvPolynomial.eval (fun i => v i) F ≠ 0 := by
    rw [hv]
    exact hx0
  have hvL : ∀ L ∈ A, v ∉ L := fun L hL hvin => hvF ((hA L hL).2 v hvin)
  have hW : ∀ s : ℝ, ∃ w : ℝ², w 0 = 1 ∧ w 1 = s := fun s => ⟨!₂[1, s], by simp, by simp⟩
  choose W hW0 hW1 using hW
  have hbad1 : ∀ L ∈ A, {s : ℝ | ¬ ∃ t : ℝ, v + t • W s ∈ L}.Finite := by
    intro L hL
    obtain ⟨⟨x, y, hxy, rfl⟩, -⟩ := hA L hL
    apply Set.Subsingleton.finite
    intro s hs0 s' hs0'
    have hs : ¬ ∃ t : ℝ, v + t • W s ∈ line[ℝ, x, y] := hs0
    have hs' : ¬ ∃ t : ℝ, v + t • W s' ∈ line[ℝ, x, y] := hs0'
    have e1 : s * (y 0 - x 0) = y 1 - x 1 := by
      by_contra hne
      exact hs (meet v (W s) x y (hW0 s) (by rw [hW1]; exact hne))
    have e2 : s' * (y 0 - x 0) = y 1 - x 1 := by
      by_contra hne
      exact hs' (meet v (W s') x y (hW0 s') (by rw [hW1]; exact hne))
    by_contra hss
    have hu0 : y 0 - x 0 = 0 := by
      have h0 : (s - s') * (y 0 - x 0) = 0 := by linear_combination e1 - e2
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd (sub_eq_zero.mp h) hss
      · exact h
    have hu1 : y 1 - x 1 = 0 := by rw [← e1, hu0, mul_zero]
    apply hxy
    ext i
    fin_cases i
    · exact (sub_eq_zero.mp hu0).symm
    · exact (sub_eq_zero.mp hu1).symm
  have hbad2 : ∀ L1 ∈ A, ∀ L2 ∈ A, L1 ≠ L2 →
      {s : ℝ | ∃ t : ℝ, v + t • W s ∈ L1 ∧ v + t • W s ∈ L2}.Finite := by
    intro L1 h1 L2 h2 hne
    apply Set.Subsingleton.finite
    rintro s ⟨t, ht1, ht2⟩ s' ⟨t', ht1', ht2'⟩
    by_contra hss
    have hq : v + t • W s ≠ v + t' • W s' := by
      intro heq
      have c0 : t = t' := by
        have h := congrArg (fun p : ℝ² => p 0) heq
        simpa [hW0] using h
      have c1 : t * s = t' * s' := by
        have h := congrArg (fun p : ℝ² => p 1) heq
        simpa [hW1] using h
      have ht0 : t = 0 := by
        have h0 : t * (s - s') = 0 := by linear_combination c1 - s' * c0
        rcases mul_eq_zero.mp h0 with h | h
        · exact h
        · exact absurd (sub_eq_zero.mp h) hss
      rw [ht0, zero_smul, add_zero] at ht1
      exact hvL L1 h1 ht1
    exact hne (two_lines (hA L1 h1).1 (hA L2 h2).1 ht1 ht1' ht2 ht2' hq)
  have hB : ((⋃ L ∈ (A : Set (AffineSubspace ℝ ℝ²)), {s : ℝ | ¬ ∃ t : ℝ, v + t • W s ∈ L}) ∪
      ⋃ L1 ∈ (A : Set (AffineSubspace ℝ ℝ²)), ⋃ L2 ∈ (A : Set (AffineSubspace ℝ ℝ²)),
        {s : ℝ | L1 ≠ L2 ∧ ∃ t : ℝ, v + t • W s ∈ L1 ∧ v + t • W s ∈ L2}).Finite := by
    apply Set.Finite.union
    · exact Set.Finite.biUnion A.finite_toSet (fun L hL => hbad1 L hL)
    · apply Set.Finite.biUnion A.finite_toSet
      intro L1 h1
      apply Set.Finite.biUnion A.finite_toSet
      intro L2 h2
      by_cases hne : L1 = L2
      · have hempty : {s : ℝ | L1 ≠ L2 ∧ ∃ t : ℝ, v + t • W s ∈ L1 ∧ v + t • W s ∈ L2} = ∅ := by
          ext s
          simp [hne]
        rw [hempty]
        exact Set.finite_empty
      · exact (hbad2 L1 h1 L2 h2 hne).subset (fun s hs => hs.2)
  obtain ⟨s, hs⟩ := hB.exists_notMem
  have hs1 : ∀ L ∈ A, ∃ t : ℝ, v + t • W s ∈ L := by
    intro L hL
    by_contra hcon
    exact hs (Or.inl (Set.mem_iUnion₂.mpr ⟨L, hL, hcon⟩))
  have hs2 : ∀ L1 ∈ A, ∀ L2 ∈ A, L1 ≠ L2 → ∀ t : ℝ, v + t • W s ∈ L1 → v + t • W s ∈ L2 →
      False := by
    intro L1 h1 L2 h2 hne t ht1 ht2
    exact hs (Or.inr (Set.mem_iUnion₂.mpr ⟨L1, h1, Set.mem_iUnion₂.mpr ⟨L2, h2, hne, t, ht1, ht2⟩⟩))
  choose! T hT using hs1
  have hg0 : MvPolynomial.aeval
      (fun i => (Polynomial.C (v i) + Polynomial.C (W s i) * Polynomial.X : Polynomial ℝ)) F ≠ 0 := by
    intro h0
    have h := restrict_eval F v (W s) 0
    rw [h0, zero_smul, add_zero, Polynomial.eval_zero] at h
    exact hvF h.symm
  have hinj : Set.InjOn T (A : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 h1 L2 h2 heq
    by_contra hne
    exact hs2 L1 h1 L2 h2 hne (T L1) (hT L1 h1) (by rw [heq]; exact hT L2 h2)
  have hroots : (A.image T).val ⊆ (MvPolynomial.aeval
      (fun i => (Polynomial.C (v i) + Polynomial.C (W s i) * Polynomial.X : Polynomial ℝ)) F).roots := by
    intro a ha
    rw [Finset.mem_val, Finset.mem_image] at ha
    obtain ⟨L, hL, rfl⟩ := ha
    rw [Polynomial.mem_roots hg0, Polynomial.IsRoot.def, restrict_eval]
    exact (hA L hL).2 _ (hT L hL)
  calc A.card = (A.image T).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Polynomial.card_le_degree_of_subset_roots hroots
    _ ≤ d := restrict_degree F d hd v (W s)
