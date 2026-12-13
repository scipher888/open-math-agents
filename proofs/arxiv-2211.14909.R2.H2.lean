import OMAReductions.R_arxiv_2211_14909_R2

-- Step arxiv-2211.14909.R2.H2: hypothesis H2 of reduction arxiv-2211.14909.R2
-- Credit: @scipher888
-- H2 := b 0 = 1 ∧ b 1 = 1 ∧ b 2 = 3 ∧ b 3 = 8 ∧ b 4 = 24

open Finset OMA.S_arxiv_2211_14909

private def nbrs (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(c.1 + 1, c.2), (c.1 - 1, c.2), (c.1, c.2 + 1), (c.1, c.2 - 1)}

private def ValidCell (c : ℤ × ℤ) : Prop :=
  0 < c.2 ∨ (c.2 = 0 ∧ 0 ≤ c.1)

private instance (c : ℤ × ℤ) : Decidable (ValidCell c) := by
  unfold ValidCell; infer_instance

private def growOne (S : Finset (ℤ × ℤ)) : Finset (Finset (ℤ × ℤ)) :=
  S.biUnion fun c => ((nbrs c).filter fun u => u ∉ S ∧ ValidCell u).image fun u => insert u S

private def polys : ℕ → Finset (Finset (ℤ × ℤ))
  | 0 => {{(0, 0)}}
  | k + 1 => (polys k).biUnion growOne

private def Cuttable (S : Finset (ℤ × ℤ)) : Prop :=
  ∃ c ∈ S, (c.1, c.2 + 1) ∈ S ∧
    (∀ z ∈ S, z.2 = c.2 → z.1 ≤ c.1) ∧
    (∀ z ∈ S, z.2 = c.2 + 1 → c.1 ≤ z.1)

private instance (S : Finset (ℤ × ℤ)) : Decidable (Cuttable S) := by
  unfold Cuttable; infer_instance

private def inconstructible (i : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (polys i).filter fun S => ¬ Cuttable S

private lemma cuttable_iff (S : Finset (ℤ × ℤ)) :
    Cuttable S ↔ ∃ x y : ℤ, (x, y) ∈ S ∧ (x, y + 1) ∈ S ∧
      (∀ z ∈ S, z.2 = y → z.1 ≤ x) ∧ (∀ z ∈ S, z.2 = y + 1 → x ≤ z.1) := by
  constructor
  · rintro ⟨⟨x, y⟩, h1, h2, h3, h4⟩
    exact ⟨x, y, h1, h2, h3, h4⟩
  · rintro ⟨x, y, h1, h2, h3, h4⟩
    exact ⟨(x, y), h1, h2, h3, h4⟩

private lemma grid_adj_iff (a b : ℤ × ℤ) : grid.Adj a b ↔ b ∈ nbrs a := by
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, by_⟩
  simp only [grid, SimpleGraph.fromRel_adj, nbrs, mem_insert, mem_singleton, Prod.mk.injEq, ne_eq]
  constructor
  · rintro ⟨_, (⟨rfl, h⟩ | ⟨rfl, h⟩) | (⟨rfl, h⟩ | ⟨rfl, h⟩)⟩ <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by omega, Or.inr (Or.inr ⟨rfl, by omega⟩)⟩
    · exact ⟨by omega, Or.inl (Or.inr ⟨rfl, by omega⟩)⟩
    · exact ⟨by omega, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
    · exact ⟨by omega, Or.inl (Or.inl ⟨rfl, by omega⟩)⟩

private lemma reachable_map_subset {S T : Finset (ℤ × ℤ)} (hST : S ⊆ T)
    {u v : ℤ × ℤ} (hu : u ∈ S) (hv : v ∈ S)
    (h : (grid.induce (S : Set (ℤ × ℤ))).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    (grid.induce (T : Set (ℤ × ℤ))).Reachable ⟨u, hST hu⟩ ⟨v, hST hv⟩ := by
  obtain ⟨p⟩ := h
  let f : (grid.induce (S : Set (ℤ × ℤ))) →g (grid.induce (T : Set (ℤ × ℤ))) :=
    ⟨fun x => ⟨x.1, hST x.2⟩, fun h => h⟩
  exact ⟨p.map f⟩

private lemma mem_polys_sound : ∀ (i : ℕ) (S : Finset (ℤ × ℤ)),
    S ∈ polys i → S.card = i + 1 ∧ IsPoly S
  | 0, S, hS => by
    simp only [polys, mem_singleton] at hS
    subst hS
    refine ⟨by simp, by simp, ?_, ?_⟩
    · intro c hc
      simp only [mem_singleton] at hc
      subst hc
      exact Or.inr ⟨rfl, le_refl 0⟩
    · have : Nonempty ↥(({(0, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := ⟨⟨(0, 0), by simp⟩⟩
      refine ⟨fun u v => ?_⟩
      have hu : u = ⟨(0, 0), by simp⟩ := Subtype.ext (mem_singleton.mp u.2)
      have hv : v = ⟨(0, 0), by simp⟩ := Subtype.ext (mem_singleton.mp v.2)
      rw [hu, hv]
  | k + 1, S, hS => by
    simp only [polys, mem_biUnion, growOne, mem_image, mem_filter] at hS
    rcases hS with ⟨S', hS', c, hc, u, ⟨hu_nbr, hu_not, hu_val⟩, rfl⟩
    obtain ⟨hcard', h0', hval', hconn'⟩ := mem_polys_sound k S' hS'
    let T : Finset (ℤ × ℤ) := insert u S'
    refine ⟨by rw [Finset.card_insert_of_notMem hu_not, hcard'],
      Finset.mem_insert_of_mem h0', ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu_val
      · exact hval' x hx'
    · have hsub : S' ⊆ T := Finset.subset_insert u S'
      have : Nonempty ↥(T : Set (ℤ × ℤ)) := ⟨⟨(0, 0), Finset.mem_insert_of_mem h0'⟩⟩
      have hreach_c : ∀ x : ↥(T : Set (ℤ × ℤ)),
          (grid.induce (T : Set (ℤ × ℤ))).Reachable x ⟨c, hsub hc⟩ := by
        intro x
        rcases Finset.mem_insert.mp x.2 with hx_eq | hx'
        · have hadj : grid.Adj x.1 c := by
            rw [hx_eq, grid.adj_comm, grid_adj_iff]
            exact hu_nbr
          exact SimpleGraph.Adj.reachable hadj
        · exact reachable_map_subset hsub hx' hc (hconn' ⟨x.1, hx'⟩ ⟨c, hc⟩)
      exact ⟨fun x y => (hreach_c x).trans (hreach_c y).symm⟩

private lemma walk_lift_avoid {S : Finset (ℤ × ℤ)} {u : ℤ × ℤ}
    {a b : (S : Set (ℤ × ℤ))} (p : (grid.induce (S : Set (ℤ × ℤ))).Walk a b)
    (hu : ∀ x ∈ p.support, x.1 ≠ u) :
    (grid.induce ((S.erase u : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).Reachable
      ⟨a.1, Finset.mem_erase.mpr ⟨hu a p.start_mem_support, a.2⟩⟩
      ⟨b.1, Finset.mem_erase.mpr ⟨hu b p.end_mem_support, b.2⟩⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hadj rest ih =>
    have hx : x.1 ≠ u := hu x (by simp)
    have hrest : ∀ w ∈ rest.support, w.1 ≠ u := fun w hw => hu w (by simp [hw])
    have hy : y.1 ≠ u := hrest y rest.start_mem_support
    have hstep : (grid.induce ((S.erase u : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).Adj
        ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
        ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩ := hadj
    exact (SimpleGraph.Adj.reachable hstep).trans (ih hrest)

private lemma exists_noncut_of_isPoly {S : Finset (ℤ × ℤ)} (hS : IsPoly S) (hcard : 2 ≤ S.card) :
    ∃ u ∈ S, u ≠ (0, 0) ∧ (∃ c ∈ S.erase u, grid.Adj c u) ∧ IsPoly (S.erase u) := by
  classical
  let V := ↥(S : Set (ℤ × ℤ))
  let G := grid.induce (S : Set (ℤ × ℤ))
  have hconn : G.Connected := hS.2.2
  let v₀ : V := ⟨(0, 0), hS.1⟩
  have hex : ∀ v : V, ∃ n : ℕ, ∃ p : G.Walk v₀ v, p.length = n := by
    intro v
    obtain ⟨p⟩ := hconn v₀ v
    exact ⟨p.length, p, rfl⟩
  let d : V → ℕ := fun v => Nat.find (hex v)
  have hd_spec : ∀ v : V, ∃ p : G.Walk v₀ v, p.length = d v := fun v => Nat.find_spec (hex v)
  have hd_le : ∀ (v : V) (p : G.Walk v₀ v), d v ≤ p.length := fun v p => Nat.find_min' (hex v) ⟨p, rfl⟩
  have huniv : (Finset.univ : Finset V).Nonempty := ⟨v₀, Finset.mem_univ _⟩
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ d huniv
  have hu_ne : u ≠ v₀ := by
    intro heq
    have hex_other : ∃ w ∈ S, w ≠ (0, 0) := by
      by_contra hall
      push Not at hall
      have hsub : S ⊆ {(0, 0)} := fun x hx => Finset.mem_singleton.mpr (hall x hx)
      have := Finset.card_le_card hsub
      simp at this
      omega
    obtain ⟨w, hwS, hw0⟩ := hex_other
    have hdw_le : d ⟨w, hwS⟩ ≤ d u := hu_max ⟨w, hwS⟩ (Finset.mem_univ _)
    have hdu0 : d u = 0 := by
      rw [heq]
      exact Nat.eq_zero_of_le_zero (hd_le v₀ SimpleGraph.Walk.nil)
    obtain ⟨pw, hpw⟩ := hd_spec ⟨w, hwS⟩
    have hlen0 : pw.length = 0 := by omega
    have hweq : v₀ = ⟨w, hwS⟩ := SimpleGraph.Walk.eq_of_length_eq_zero hlen0
    exact hw0 (congrArg Subtype.val hweq).symm
  obtain ⟨pu, hpu⟩ := hd_spec u
  have hpu_pos : 0 < pu.length := by
    by_contra h0
    have hlen0 : pu.length = 0 := by omega
    exact hu_ne (SimpleGraph.Walk.eq_of_length_eq_zero hlen0).symm
  -- Find a neighbor c of u in S.erase u.1 from pu.reverse
  have hrev_len : 0 < pu.reverse.length := by simpa using hpu_pos
  cases hrev : pu.reverse with
  | nil => simp [hrev] at hrev_len
  | @cons _ c _ hadj_uc _ =>
    have hc_ne : c.1 ≠ u.1 := fun h => G.ne_of_adj hadj_uc (Subtype.ext h.symm)
    have hc_mem : c.1 ∈ S.erase u.1 := Finset.mem_erase.mpr ⟨hc_ne, c.2⟩
    have hadj_cu : grid.Adj c.1 u.1 := (grid.adj_comm _ _).mp hadj_uc
    refine ⟨u.1, u.2, fun h => hu_ne (Subtype.ext h), ⟨c.1, hc_mem, hadj_cu⟩, ?_⟩
    refine ⟨Finset.mem_erase.mpr ⟨fun h => hu_ne (Subtype.ext h.symm), hS.1⟩,
      fun x hx => hS.2.1 x (Finset.mem_of_mem_erase hx), ?_⟩
    -- Prove connectivity of S.erase u.1
    have : Nonempty ↥((S.erase u.1 : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) :=
      ⟨⟨(0, 0), Finset.mem_erase.mpr ⟨fun h => hu_ne (Subtype.ext h.symm), hS.1⟩⟩⟩
    have hreach_v0 : ∀ w : ↥((S.erase u.1 : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)),
        (grid.induce ((S.erase u.1 : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).Reachable
          ⟨(0, 0), Finset.mem_erase.mpr ⟨fun h => hu_ne (Subtype.ext h.symm), hS.1⟩⟩ w := by
      intro w
      have hwS : w.1 ∈ S := Finset.mem_of_mem_erase w.2
      have hwu : w.1 ≠ u.1 := (Finset.mem_erase.mp w.2).1
      obtain ⟨pw, hpw⟩ := hd_spec ⟨w.1, hwS⟩
      have hu_not_in : ∀ x ∈ pw.support, x.1 ≠ u.1 := by
        intro x hx hxu
        have hxeq : x = u := Subtype.ext hxu
        subst x
        let htake := pw.takeUntil u hx
        let hdrop := pw.dropUntil u hx
        have hsum : htake.length + hdrop.length = pw.length := by
          rw [← SimpleGraph.Walk.length_append, pw.take_spec hx]
        have hdrop_pos : 0 < hdrop.length := by
          by_contra h0
          have hlen0 : hdrop.length = 0 := by omega
          have heq := SimpleGraph.Walk.eq_of_length_eq_zero hlen0
          exact hwu (congrArg Subtype.val heq).symm
        have hdu_le : d u ≤ htake.length := hd_le u htake
        have hdw_le : d ⟨w.1, hwS⟩ ≤ d u := hu_max ⟨w.1, hwS⟩ (Finset.mem_univ _)
        omega
      exact walk_lift_avoid pw hu_not_in
    exact ⟨fun x y => (hreach_v0 x).symm.trans (hreach_v0 y)⟩

private lemma mem_polys_complete : ∀ (i : ℕ) (S : Finset (ℤ × ℤ)),
    S.card = i + 1 → IsPoly S → S ∈ polys i
  | 0, S, hcard, hS => by
    have hsub : S = {(0, 0)} := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      have h0 := hS.1
      rw [ha, Finset.mem_singleton] at h0
      rw [ha, h0]
    rw [hsub]
    simp [polys]
  | k + 1, S, hcard, hS => by
    obtain ⟨u, huS, hu0, ⟨c, hc_er, hadj_cu⟩, hS'⟩ :=
      exists_noncut_of_isPoly hS (by omega)
    have hcard' : (S.erase u).card = k + 1 := by
      rw [Finset.card_erase_of_mem huS, hcard]
      omega
    have hS'_mem : S.erase u ∈ polys k := mem_polys_complete k (S.erase u) hcard' hS'
    simp only [polys, mem_biUnion, growOne, mem_image, mem_filter]
    refine ⟨S.erase u, hS'_mem, c, hc_er, u, ⟨?_, Finset.notMem_erase u S, hS.2.1 u huS⟩,
      Finset.insert_erase huS⟩
    exact (grid_adj_iff c u).mp hadj_cu

private lemma card_inconstructible_eq (i : ℕ) :
    (Nat.card {S : Finset (ℤ × ℤ) // S.card = i + 1 ∧ IsPoly S ∧
      ¬ ∃ x y : ℤ, (x, y) ∈ S ∧ (x, y + 1) ∈ S ∧
        (∀ z ∈ S, z.2 = y → z.1 ≤ x) ∧ (∀ z ∈ S, z.2 = y + 1 → x ≤ z.1)} : ℤ) =
    ((inconstructible i).card : ℤ) := by
  have heq : {S : Finset (ℤ × ℤ) // S.card = i + 1 ∧ IsPoly S ∧
      ¬ ∃ x y : ℤ, (x, y) ∈ S ∧ (x, y + 1) ∈ S ∧
        (∀ z ∈ S, z.2 = y → z.1 ≤ x) ∧ (∀ z ∈ S, z.2 = y + 1 → x ≤ z.1)} ≃
      {S : Finset (ℤ × ℤ) // S ∈ inconstructible i} :=
    Equiv.subtypeEquivRight fun S => by
      simp only [inconstructible, mem_filter, cuttable_iff]
      constructor
      · rintro ⟨hcard, hpoly, hnc⟩
        exact ⟨mem_polys_complete i S hcard hpoly, hnc⟩
      · rintro ⟨hmem, hnc⟩
        obtain ⟨hcard, hpoly⟩ := mem_polys_sound i S hmem
        exact ⟨hcard, hpoly, hnc⟩
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma count_0 : (inconstructible 0).card = 1 := by decide +kernel
private lemma count_1 : (inconstructible 1).card = 1 := by decide +kernel
private lemma count_2 : (inconstructible 2).card = 3 := by decide +kernel
private lemma count_3 : (inconstructible 3).card = 8 := by decide +kernel
private lemma count_4 : (inconstructible 4).card = 24 := by decide +kernel

theorem OMA.solution : OMA.R_arxiv_2211_14909_R2.H2 := by
  dsimp only [OMA.R_arxiv_2211_14909_R2.H2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [card_inconstructible_eq 0, count_0]; norm_num
  · rw [card_inconstructible_eq 1, count_1]; norm_num
  · rw [card_inconstructible_eq 2, count_2]; norm_num
  · rw [card_inconstructible_eq 3, count_3]; norm_num
  · rw [card_inconstructible_eq 4, count_4]; norm_num
