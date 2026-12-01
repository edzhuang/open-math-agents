import OMAStatements.S_mo_179206
import Mathlib

-- Problem: mo-179206, maximum revenue in sequential auctions equals maximum bipartite matching.
-- Credit: @edzhuang

open OMA.S_mo_179206

namespace MO179206

variable {N M : ℕ}

open Classical in
/-- In a maximum-weight matching `X`, every nonempty `S ⊆ X` has a pair whose bidder values its
item at least as much as every bidder outside `X \ S` does. Otherwise either an unmatched bidder
could replace a matched one, or rotating bidders along a cycle of improvements would give a
heavier matching. -/
theorem dominant (v : Fin N → Fin M → ℝ) (X : Finset (Fin N × Fin M)) (hX : IsMaxMatching v X)
    (S : Finset (Fin N × Fin M)) (hSX : S ⊆ X) (hne : S.Nonempty) :
    ∃ p ∈ S, ∀ i : Fin N, (∀ q ∈ X \ S, q.1 ≠ i) → v i p.2 ≤ v p.1 p.2 := by
  have : Nonempty (Fin N × Fin M) := ⟨hne.choose⟩
  have : Nonempty (Fin N) := ⟨hne.choose.1⟩
  by_contra hcon
  push Not at hcon
  choose! g hg1 hg2 using hcon
  obtain ⟨⟨hX1, hX2⟩, hXmax⟩ := hX
  by_cases hun : ∃ p ∈ S, ∀ q ∈ X, q.1 ≠ g p
  · obtain ⟨p, hpS, hp⟩ := hun
    have hpX := hSX hpS
    have hnot : ((g p, p.2) : Fin N × Fin M) ∉ X.erase p := fun h =>
      hp _ (Finset.mem_of_mem_erase h) rfl
    have hYm : IsMatching (insert (g p, p.2) (X.erase p)) := by
      have key : ∀ a ∈ X.erase p, a.1 ≠ g p ∧ a.2 ≠ p.2 := by
        intro a ha
        have haX := Finset.mem_of_mem_erase ha
        have hap := Finset.ne_of_mem_erase ha
        exact ⟨hp a haX, fun h => hap (hX2 a haX p hpX h)⟩
      constructor
      · intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hb with rfl | hb
        · rfl
        · exact absurd hab.symm (key b hb).1
        · exact absurd hab (key a ha).1
        · exact hX1 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
      · intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hb with rfl | hb
        · rfl
        · exact absurd hab.symm (key b hb).2
        · exact absurd hab (key a ha).2
        · exact hX2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
    have h1 := hXmax _ hYm
    have h2 : matchingWeight v (insert (g p, p.2) (X.erase p)) + v p.1 p.2 =
        matchingWeight v X + v (g p) p.2 := by
      unfold matchingWeight
      rw [Finset.sum_insert hnot, ← Finset.sum_erase_add _ _ hpX]
      ring
    linarith [hg2 p hpS]
  · push Not at hun
    choose! f hfX hf1 using hun
    have hfS : ∀ p ∈ S, f p ∈ S := by
      intro p hp
      by_contra h
      exact hg1 p hp (f p) (Finset.mem_sdiff.2 ⟨hfX p hp, h⟩) (hf1 p hp)
    obtain ⟨T, hT, hTmin⟩ := Finset.exists_min_image
      ((S.powerset).filter (fun T => T.Nonempty ∧ ∀ p ∈ T, f p ∈ T)) Finset.card
      ⟨S, by simp only [Finset.mem_filter, Finset.mem_powerset]; exact ⟨subset_rfl, hne, hfS⟩⟩
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT hTmin
    obtain ⟨hTS, hTne, hTf⟩ := hT
    have hsurj : T.image f = T := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        exact hTf y hy
      · apply hTmin
        refine ⟨fun x hx => ?_, hTne.image f, ?_⟩
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
          exact hTS (hTf y hy)
        · intro x hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
          exact Finset.mem_image_of_mem f (hTf y hy)
    have hinj : Set.InjOn f T := Finset.card_image_iff.1 (by rw [hsurj])
    have hTX : T ⊆ X := hTS.trans hSX
    -- the rotated matching
    set Z := T.image (fun p => (g p, p.2)) with hZ
    have hZinj : Set.InjOn (fun p : Fin N × Fin M => (g p, p.2)) T := by
      intro p hp q hq h
      exact hX2 p (hTX hp) q (hTX hq) (by simpa using congrArg Prod.snd h)
    have hdisj : Disjoint (X \ T) Z := by
      rw [Finset.disjoint_left]
      intro a ha haZ
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 haZ
      have := hX2 _ (Finset.mem_sdiff.1 ha).1 p (hTX hp) rfl
      exact (Finset.mem_sdiff.1 ha).2 (by rw [this]; exact hp)
    have hYm : IsMatching ((X \ T) ∪ Z) := by
      constructor
      · intro a ha b hb hab
        rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
        · exact hX1 a (Finset.mem_sdiff.1 ha).1 b (Finset.mem_sdiff.1 hb).1 hab
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
          have : a = f q := hX1 a (Finset.mem_sdiff.1 ha).1 (f q) (hfX q (hTS hq))
            (by rw [hab, hf1 q (hTS hq)])
          exact absurd (this ▸ hTf q hq) (Finset.mem_sdiff.1 ha).2
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
          have : b = f q := hX1 b (Finset.mem_sdiff.1 hb).1 (f q) (hfX q (hTS hq))
            (by rw [← hab, hf1 q (hTS hq)])
          exact absurd (this ▸ hTf q hq) (Finset.mem_sdiff.1 hb).2
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
          have hfpq : f p = f q := hX1 _ (hfX p (hTS hp)) _ (hfX q (hTS hq))
            (by rw [hf1 p (hTS hp), hf1 q (hTS hq)]; exact hab)
          rw [hinj hp hq hfpq]
      · intro a ha b hb hab
        rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
        · exact hX2 a (Finset.mem_sdiff.1 ha).1 b (Finset.mem_sdiff.1 hb).1 hab
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
          have : a = q := hX2 a (Finset.mem_sdiff.1 ha).1 q (hTX hq) hab
          exact absurd (this ▸ hq) (Finset.mem_sdiff.1 ha).2
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
          have : b = q := hX2 b (Finset.mem_sdiff.1 hb).1 q (hTX hq) hab.symm
          exact absurd (this ▸ hq) (Finset.mem_sdiff.1 hb).2
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
          rw [hX2 p (hTX hp) q (hTX hq) hab]
    have h1 := hXmax _ hYm
    have hlt : ∑ p ∈ T, v p.1 p.2 < ∑ p ∈ T, v (g p) p.2 :=
      Finset.sum_lt_sum_of_nonempty hTne (fun p hp => hg2 p (hTS hp))
    have h2 : matchingWeight v ((X \ T) ∪ Z) = ∑ q ∈ X \ T, v q.1 q.2 + ∑ p ∈ T, v (g p) p.2 := by
      unfold matchingWeight
      rw [Finset.sum_union hdisj, hZ, Finset.sum_image hZinj]
    have h3 : matchingWeight v X = ∑ q ∈ X \ T, v q.1 q.2 + ∑ p ∈ T, v p.1 p.2 := by
      unfold matchingWeight
      rw [Finset.sum_sdiff hTX]
    linarith

open Classical in
/-- The pairs of a maximum-weight matching can be listed so that each pair's bidder is a highest
bidder for its item among the bidders not listed before it. -/
theorem order (v : Fin N → Fin M → ℝ) (X : Finset (Fin N × Fin M)) (hX : IsMaxMatching v X) :
    ∀ (n : ℕ) (S : Finset (Fin N × Fin M)), S.card = n → S ⊆ X →
    ∃ L : List (Fin N × Fin M), L.Nodup ∧ L.toFinset = S ∧
      ∀ (s : ℕ) (hs : s < L.length) (i : Fin N), (∀ q ∈ X \ S, q.1 ≠ i) →
        (∀ q ∈ L.take s, q.1 ≠ i) → v i (L[s]).2 ≤ v (L[s]).1 (L[s]).2 := by
  intro n
  induction n with
  | zero =>
    intro S hS _
    rw [Finset.card_eq_zero] at hS
    subst hS
    exact ⟨[], List.nodup_nil, by simp, fun s hs => by simp at hs⟩
  | succ n ih =>
    intro S hS hSX
    have hne : S.Nonempty := by
      rw [← Finset.card_pos, hS]; exact Nat.succ_pos n
    obtain ⟨p, hpS, hp⟩ := dominant v X hX S hSX hne
    obtain ⟨L, hLnd, hLS, hL⟩ := ih (S.erase p) (by rw [Finset.card_erase_of_mem hpS, hS]; rfl)
      ((Finset.erase_subset p S).trans hSX)
    have hpL : p ∉ L := by
      intro h
      have := List.mem_toFinset.2 h
      rw [hLS] at this
      exact Finset.notMem_erase p S this
    refine ⟨p :: L, List.nodup_cons.2 ⟨hpL, hLnd⟩, ?_, ?_⟩
    · rw [List.toFinset_cons, hLS, Finset.insert_erase hpS]
    · intro s hs i hi1 hi2
      cases s with
      | zero => exact hp i hi1
      | succ s =>
        simp only [List.getElem_cons_succ]
        apply hL s (by simpa using hs) i
        · intro q hq
          rcases Finset.mem_sdiff.1 hq with ⟨hqX, hqS⟩
          by_cases hqp : q = p
          · subst hqp
            exact hi2 q (by simp)
          · exact hi1 q (Finset.mem_sdiff.2 ⟨hqX, fun h => hqS (Finset.mem_erase.2 ⟨hqp, h⟩)⟩)
        · intro q hq
          exact hi2 q (by simp [hq])

end MO179206

open MO179206 Classical in
theorem OMA.solution : type_of% @OMA.S_mo_179206.main := by
  intro N M v hv
  -- a maximum-weight matching of maximum size among those
  have hmatch_ne : (Finset.univ.filter (fun Y : Finset (Fin N × Fin M) => IsMatching Y)).Nonempty :=
    ⟨∅, by simp [IsMatching]⟩
  obtain ⟨X0, hX0, hX0max⟩ := Finset.exists_max_image _ (matchingWeight v) hmatch_ne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX0 hX0max
  have hmax_ne : (Finset.univ.filter (fun Y : Finset (Fin N × Fin M) => IsMaxMatching v Y)).Nonempty :=
    ⟨X0, by simpa using ⟨hX0, hX0max⟩⟩
  obtain ⟨X, hX, hXcard⟩ := Finset.exists_max_image _ Finset.card hmax_ne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX hXcard
  obtain ⟨⟨hX1, hX2⟩, hXmax⟩ := hX
  -- saturation: every bidder or every item is matched
  have hsat : (∀ i : Fin N, ∃ q ∈ X, q.1 = i) ∨ (∀ j : Fin M, ∃ q ∈ X, q.2 = j) := by
    by_contra h
    push Not at h
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
    have hnot : ((i, j) : Fin N × Fin M) ∉ X := fun h => hi _ h rfl
    have hm : IsMatching (insert (i, j) X) := by
      constructor
      · intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hb with rfl | hb
        · rfl
        · exact absurd hab.symm (hi b hb)
        · exact absurd hab (hi a ha)
        · exact hX1 a ha b hb hab
      · intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hb with rfl | hb
        · rfl
        · exact absurd hab.symm (hj b hb)
        · exact absurd hab (hj a ha)
        · exact hX2 a ha b hb hab
    have hw : matchingWeight v X ≤ matchingWeight v (insert (i, j) X) := by
      unfold matchingWeight
      rw [Finset.sum_insert hnot]
      linarith [hv i j]
    have := hXcard (insert (i, j) X) ⟨hm, fun Z hZ => (hXmax Z hZ).trans hw⟩
    rw [Finset.card_insert_of_notMem hnot] at this
    omega
  have hXM : IsMaxMatching v X := ⟨⟨hX1, hX2⟩, hXmax⟩
  refine ⟨X, hXM, ?_, ?_⟩
  · -- every run is a matching
    intro σ w hrun
    set D : Fin M → Finset (Fin N × Fin M) :=
      fun t => ((w t).map (fun b => (b, σ t))).toFinset with hD
    have hmemD : ∀ t p, p ∈ D t ↔ ∃ b, w t = some b ∧ p = (b, σ t) := by
      intro t p
      simp only [hD, Option.mem_toFinset, Option.mem_def, Option.map_eq_some_iff]
      constructor
      · rintro ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩
      · rintro ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin M))) D := by
      intro s _ t _ hst
      rw [Function.onFun, Finset.disjoint_left]
      intro p hps hpt
      obtain ⟨b, -, rfl⟩ := (hmemD s p).1 hps
      obtain ⟨c, -, hc⟩ := (hmemD t _).1 hpt
      exact hst (σ.injective (congrArg Prod.snd hc))
    have hwin : ∀ s t b, w s = some b → w t = some b → s = t := by
      intro s t b hs ht
      by_contra hst
      rcases lt_or_gt_of_ne hst with h | h
      · have := hrun t
        rw [ht] at this
        exact this.1 s h hs
      · have := hrun s
        rw [hs] at this
        exact this.1 t h ht
    have hYm : IsMatching (Finset.univ.biUnion D) := by
      constructor
      · intro a ha c hc hac
        obtain ⟨s, -, has⟩ := Finset.mem_biUnion.1 ha
        obtain ⟨t, -, hct⟩ := Finset.mem_biUnion.1 hc
        obtain ⟨b, hb, rfl⟩ := (hmemD s a).1 has
        obtain ⟨b', hb', rfl⟩ := (hmemD t c).1 hct
        simp only at hac
        subst hac
        rw [hwin s t b hb hb']
      · intro a ha c hc hac
        obtain ⟨s, -, has⟩ := Finset.mem_biUnion.1 ha
        obtain ⟨t, -, hct⟩ := Finset.mem_biUnion.1 hc
        obtain ⟨b, hb, rfl⟩ := (hmemD s a).1 has
        obtain ⟨b', hb', rfl⟩ := (hmemD t c).1 hct
        simp only at hac
        have hst := σ.injective hac
        subst hst
        rw [hb] at hb'
        cases hb'
        rfl
    have hrev : auctionRevenue v σ w = matchingWeight v (Finset.univ.biUnion D) := by
      unfold auctionRevenue matchingWeight
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      simp only [hD]
      cases w t <;> simp
    rw [hrev]
    exact hXmax _ hYm
  · -- the ordering built from `order`
    obtain ⟨L, hLnd, hLX, hL⟩ := order v X hXM X.card X rfl le_rfl
    have hLmem : ∀ q, q ∈ L ↔ q ∈ X := fun q => by rw [← hLX, List.mem_toFinset]
    have hsdiff : ∀ i : Fin N, ∀ q ∈ X \ X, q.1 ≠ i := by simp
    set R : List (Fin M) :=
      ((Finset.univ : Finset (Fin M)).filter (fun j => j ∉ X.image Prod.snd)).toList with hR
    set ℓ : List (Fin M) := L.map Prod.snd ++ R with hℓ
    have hnd : ℓ.Nodup := by
      rw [hℓ, List.nodup_append]
      refine ⟨?_, Finset.nodup_toList _, ?_⟩
      · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hLnd
        exact hX2 x ((hLmem x).1 hx) y ((hLmem y).1 hy) hxy
      · intro a ha b hb hab
        subst hab
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
        rw [hR, Finset.mem_toList, Finset.mem_filter] at hb
        exact hb.2 (Finset.mem_image_of_mem _ ((hLmem q).1 hq))
    have hall : ∀ j : Fin M, j ∈ ℓ := by
      intro j
      rw [hℓ, List.mem_append]
      by_cases hj : j ∈ X.image Prod.snd
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hj
        exact Or.inl (List.mem_map_of_mem ((hLmem q).2 hq))
      · right
        rw [hR, Finset.mem_toList, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hj⟩
    set e := List.Nodup.getEquivOfForallMemList ℓ hnd hall
    have hlen : ℓ.length = M := by simpa using Fintype.card_congr e
    set σ : Equiv.Perm (Fin M) := (finCongr hlen.symm).trans e with hσ
    have hσt : ∀ t : Fin M, σ t = ℓ[t.1]'(by rw [hlen]; exact t.2) := by
      intro t
      simp [hσ, e]
    have hkℓ : L.length ≤ ℓ.length := by simp [hℓ]
    have hσL : ∀ (t : Fin M) (h : t.1 < L.length), σ t = (L[t.1]'h).2 := by
      intro t h
      rw [hσt]
      simp only [hℓ]
      rw [List.getElem_append_left (by simpa using h)]
      simp
    have hσR : ∀ t : Fin M, L.length ≤ t.1 → σ t ∉ X.image Prod.snd := by
      intro t h hmem
      obtain ⟨q, hq, hqt⟩ := Finset.mem_image.1 hmem
      obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem ((hLmem q).2 hq)
      have hsM : s < M := by omega
      have h1 : σ ⟨s, hsM⟩ = σ t := by rw [hσL ⟨s, hsM⟩ hs, hqt]
      have h2 := congrArg Fin.val (σ.injective h1)
      simp only at h2
      omega
    have hgetX : ∀ (s : ℕ) (h : s < L.length), L[s] ∈ X := fun s h => (hLmem _).1 (List.getElem_mem h)
    refine ⟨σ, fun t => if h : t.1 < L.length then some (L[t.1]'h).1 else none, ?_, ?_⟩
    · intro t
      by_cases ht : t.1 < L.length
      · simp only [dif_pos ht]
        refine ⟨?_, ?_⟩
        · intro s hst hs
          have hs' : s.1 < L.length := lt_trans hst ht
          rw [dif_pos hs'] at hs
          have h1 := Option.some_injective _ hs
          have h2 := hX1 _ (hgetX s.1 hs') _ (hgetX t.1 ht) h1
          have h3 := (List.Nodup.getElem_inj_iff hLnd).1 h2
          exact absurd h3 (Nat.ne_of_lt hst)
        · intro i hi
          rw [hσL t ht]
          apply hL t.1 ht i (hsdiff i)
          intro q hq
          obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hq
          have hs1 : s < t.1 := by simp at hs; omega
          have hs2 : s < L.length := lt_trans hs1 ht
          intro hqi
          apply hi ⟨s, lt_of_lt_of_le hs1 (Nat.le_of_lt t.2)⟩ hs1
          rw [dif_pos hs2]
          simp [List.getElem_take, ← hqi]
      · simp only [dif_neg ht]
        intro i
        rcases hsat with hb | hj
        · obtain ⟨q, hq, rfl⟩ := hb i
          obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem ((hLmem q).2 hq)
          have hsM : s < M := by omega
          refine ⟨⟨s, hsM⟩, Fin.lt_def.2 (by show s < t.1; omega), ?_⟩
          exact dif_pos hs
        · exfalso
          obtain ⟨q, hq, hqt⟩ := hj (σ t)
          exact hσR t (by omega) (Finset.mem_image.2 ⟨q, hq, hqt⟩)
    · -- the revenue of this run is the weight of `X`
      unfold auctionRevenue matchingWeight
      beta_reduce
      refine (Finset.sum_congr rfl (g := fun t : Fin M =>
          (fun n : ℕ => if h : n < L.length then v (L[n]'h).1 (L[n]'h).2 else 0) t.1)
          (fun t _ => ?_)).trans ?_
      · by_cases ht : t.1 < L.length
        · simp only [dif_pos ht, hσL t ht]
        · simp only [dif_neg ht]
      rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => if h : n < L.length then v (L[n]'h).1 (L[n]'h).2 else 0) M]
      have hkM : L.length ≤ M := le_of_le_of_eq hkℓ hlen
      rw [← Finset.sum_subset (Finset.range_subset_range.2 hkM) (fun n _ hn => by
        simp only [Finset.mem_range] at hn
        simp [hn])]
      rw [← Fin.sum_univ_eq_sum_range (fun n : ℕ => if h : n < L.length then v (L[n]'h).1 (L[n]'h).2 else 0) L.length]
      simp only [Fin.is_lt, dif_pos]
      rw [Fin.sum_univ_fun_getElem L (fun q => v q.1 q.2), ← hLX, List.sum_toFinset _ hLnd]
