import OMAStatements.S_mo_118135

open Finset OMA.S_mo_118135 in
theorem OMA.solution : type_of% @OMA.S_mo_118135.main := by
  classical
  have ceq (n d m : ℕ) (B : Finset (V n)) : exactCount n d m B =
      (((flats n d).powersetCard m).filter fun H => univ \ H.biUnion id = B).card := by
    let T := (flats n d).powersetCard m
    have hexp (C : Finset (V n)) : ((avoid n d (B ∪ C)).card.choose m : ℤ) =
        ∑ H ∈ T, if Disjoint (H.biUnion id) (B ∪ C) then (1 : ℤ) else 0 := by
      have hsub : (avoid n d (B ∪ C)).powersetCard m = T.filter (fun H => Disjoint (H.biUnion id) (B ∪ C)) := by
        ext H; simp only [avoid, T, mem_powersetCard, mem_filter, subset_iff, disjoint_left, mem_biUnion, id_eq]
        exact ⟨fun ⟨h, hc⟩ => ⟨⟨fun F hF => (h hF).1, hc⟩, fun x ⟨F, hF, hx⟩ => (h hF).2 hx⟩,
          fun ⟨⟨h, hc⟩, hd⟩ => ⟨fun F hF => ⟨h hF, fun x hx => hd ⟨F, hF, hx⟩⟩, hc⟩⟩
      rw [← card_powersetCard, hsub, ← sum_filter]; simp
    have hin (H : Finset (Finset (V n))) :
        (∑ C ∈ (univ \ B).powerset, if Disjoint (H.biUnion id) (B ∪ C) then (-1 : ℤ) ^ C.card else 0) =
          if univ \ H.biUnion id = B then 1 else 0 := by
      let S := H.biUnion id
      change (∑ C ∈ (univ \ B).powerset, if Disjoint S (B ∪ C) then (-1 : ℤ) ^ C.card else 0) =
        if univ \ S = B then 1 else 0
      by_cases hd : Disjoint S B
      · have hf : ((univ \ B).powerset.filter fun C => Disjoint S (B ∪ C)) = ((univ \ B) \ S).powerset := by
          ext C; simp only [mem_filter, mem_powerset, disjoint_union_right, and_iff_right hd]
          exact ⟨fun ⟨hC, hS⟩ x hx => mem_sdiff.2 ⟨hC hx, fun hxs => disjoint_left.1 hS hxs hx⟩,
            fun hC => ⟨fun x hx => (mem_sdiff.1 (hC hx)).1, disjoint_left.2 fun x hxs hx => (mem_sdiff.1 (hC hx)).2 hxs⟩⟩
        have heq : (univ \ B) \ S = ∅ ↔ univ \ S = B := by
          rw [eq_empty_iff_forall_notMem]
          refine ⟨fun h => by ext x; simp only [mem_sdiff, mem_univ, true_and]; exact ⟨fun hx => by by_contra hb; exact h x (by simp [hx, hb]), fun hb hs => disjoint_left.1 hd hs hb⟩,
            fun h x hx => (mem_sdiff.1 (mem_sdiff.1 hx).1).2 (h ▸ mem_sdiff.2 ⟨mem_univ x, (mem_sdiff.1 hx).2⟩)⟩
        rw [← sum_filter, hf, sum_powerset_neg_one_pow_card]; simp only [heq]
      · simp [show ∀ C, ¬ Disjoint S (B ∪ C) from fun _ h => hd (h.mono_right subset_union_left),
          show univ \ S ≠ B from fun h => hd (h ▸ disjoint_sdiff)]
    calc exactCount n d m B = ∑ C ∈ (univ \ B).powerset, ∑ H ∈ T,
            if Disjoint (H.biUnion id) (B ∪ C) then (-1 : ℤ) ^ C.card else 0 := by
          unfold exactCount; simp_rw [hexp, mul_sum, mul_ite, mul_one, mul_zero]
      _ = ∑ H ∈ T, ∑ C ∈ (univ \ B).powerset,
            if Disjoint (H.biUnion id) (B ∪ C) then (-1 : ℤ) ^ C.card else 0 := sum_comm
      _ = _ := by simp_rw [hin, ← sum_filter]; simp [T]
  intro n d k m _ _
  refine ⟨fun ⟨H, hH, hm, hk⟩ => ⟨univ \ H.biUnion id, hk, by
      rw [ceq, Int.natCast_pos, card_pos]
      exact ⟨H, mem_filter.2 ⟨mem_powersetCard.2 ⟨hH, hm⟩, rfl⟩⟩⟩,
    fun ⟨B, hk, hB⟩ => by
      rw [ceq, Int.natCast_pos, card_pos] at hB
      obtain ⟨H, hH⟩ := hB; obtain ⟨hHm, hHB⟩ := mem_filter.1 hH; obtain ⟨hHf, hm⟩ := mem_powersetCard.1 hHm
      exact ⟨H, hHf, hm, hHB ▸ hk⟩⟩
