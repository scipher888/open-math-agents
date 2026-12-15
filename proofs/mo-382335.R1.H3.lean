import OMAReductions.R_mo_382335_R1

-- Step mo-382335.R1.H3: hypothesis H3 of reduction mo-382335.R1
-- Credit: @scipher888

namespace OMA_mo_382335_R1_H3

open OMA.S_mo_382335
open scoped BigOperators

/-! ### Part 1: Half-edge assignments as a `Fintype` sum -/

private noncomputable def toMatrix (edges : List (Nat × Nat))
    (f : {e // e ∈ edges} → Bool × Bool) (u v : Nat) : Bool := by
  classical
  exact if h1 : (u, v) ∈ edges then (f ⟨(u, v), h1⟩).1
    else if h2 : (v, u) ∈ edges then (f ⟨(v, u), h2⟩).2
    else false

private def updateAssign (A : Nat → Nat → Bool) (e : Nat × Nat) (ab : Bool × Bool)
    (u v : Nat) : Bool :=
  if u == e.1 && v == e.2 then ab.1
  else if u == e.2 && v == e.1 then ab.2
  else A u v

private lemma toMatrix_nil (f : {e // e ∈ ([] : List (Nat × Nat))} → Bool × Bool) :
    toMatrix [] f = fun _ _ => false := by
  funext u v
  simp [toMatrix]

private lemma updateAssign_toMatrix_cons {i j : Nat} {rest : List (Nat × Nat)}
    (hnoOpp : ∀ e ∈ (i, j) :: rest, (e.2, e.1) ∉ (i, j) :: rest)
    (f : {e // e ∈ (i, j) :: rest} → Bool × Bool) :
    updateAssign (toMatrix rest fun ⟨e, he⟩ => f ⟨e, List.mem_cons_of_mem _ he⟩)
      (i, j) (f ⟨(i, j), List.mem_cons_self ..⟩) =
    toMatrix ((i, j) :: rest) f := by
  classical
  funext u v
  dsimp only [updateAssign, toMatrix]
  by_cases huv : u = i ∧ v = j
  · rcases huv with ⟨rfl, rfl⟩
    simp
  · have h1 : (u == i && v == j) = false := by
      rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
      tauto
    rw [h1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hvu : u = j ∧ v = i
    · rcases hvu with ⟨rfl, rfl⟩
      have hji : (u, v) ∉ (v, u) :: rest := hnoOpp (v, u) (List.mem_cons_self ..)
      simp [hji]
    · have h2 : (u == j && v == i) = false := by
        rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
        tauto
      rw [h2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have heq1 : (u, v) ∈ (i, j) :: rest ↔ (u, v) ∈ rest := by
        simp [Prod.ext_iff, huv]
      have heq2 : (v, u) ∈ (i, j) :: rest ↔ (v, u) ∈ rest := by
        simp only [List.mem_cons, Prod.ext_iff]
        constructor
        · rintro (⟨rfl, rfl⟩ | h)
          · exact absurd ⟨rfl, rfl⟩ hvu
          · exact h
        · exact Or.inr
      by_cases hr1 : (u, v) ∈ rest
      · have hc1 : (u, v) ∈ (i, j) :: rest := heq1.mpr hr1
        simp [hr1, hc1]
      · have hc1 : (u, v) ∉ (i, j) :: rest := fun h => hr1 (heq1.mp h)
        by_cases hr2 : (v, u) ∈ rest
        · have hc2 : (v, u) ∈ (i, j) :: rest := heq2.mpr hr2
          simp [hr1, hc1, hr2, hc2]
        · have hc2 : (v, u) ∉ (i, j) :: rest := fun h => hr2 (heq2.mp h)
          simp [hr1, hc1, hr2, hc2]

private lemma list_sum_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → Int) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma sum_allEdgeAssignments (edges : List (Nat × Nat))
    (hnodup : edges.Nodup) (hnoOpp : ∀ e ∈ edges, (e.2, e.1) ∉ edges)
    (Φ : (Nat → Nat → Bool) → Int) :
    ((allEdgeAssignments edges).map Φ).sum =
      ∑ f : {e // e ∈ edges} → Bool × Bool, Φ (toMatrix edges f) := by
  classical
  induction edges generalizing Φ with
  | nil =>
    have : Unique ({e // e ∈ ([] : List (Nat × Nat))} → Bool × Bool) :=
      ⟨⟨fun x => False.elim (List.not_mem_nil x.2)⟩,
        fun f => funext fun x => False.elim (List.not_mem_nil x.2)⟩
    simp [allEdgeAssignments, toMatrix_nil]
  | cons e rest ih =>
    rcases e with ⟨i, j⟩
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnotmem, hnodup_rest⟩
    have hnoOpp_rest : ∀ e ∈ rest, (e.2, e.1) ∉ rest :=
      fun e he h => hnoOpp e (List.mem_cons_of_mem _ he) (List.mem_cons_of_mem _ h)
    have hstep : ((allEdgeAssignments ((i, j) :: rest)).map Φ).sum =
        ((allEdgeAssignments rest).map fun A =>
          ∑ ab : Bool × Bool, Φ (updateAssign A (i, j) ab)).sum := by
      simp only [allEdgeAssignments]
      rw [list_sum_flatMap]
      congr 1
      apply List.map_congr_left
      intro A _
      simp only [List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, Fintype.sum_prod_type, Fintype.sum_bool]
      unfold updateAssign
      ring
    rw [hstep, ih hnodup_rest hnoOpp_rest]
    let eqv : ({x // x ∈ (i, j) :: rest} → Bool × Bool) ≃
        ({x // x ∈ rest} → Bool × Bool) × (Bool × Bool) :=
      { toFun := fun f => (fun ⟨x, hx⟩ => f ⟨x, List.mem_cons_of_mem _ hx⟩,
          f ⟨(i, j), List.mem_cons_self ..⟩)
        invFun := fun ⟨g, ab⟩ ⟨x, hx⟩ =>
          if h : x = (i, j) then ab
          else g ⟨x, (List.mem_cons.mp hx).resolve_left h⟩
        left_inv := fun f => by
          funext ⟨x, hx⟩
          by_cases h : x = (i, j)
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨g, ab⟩ => by
          refine Prod.ext ?_ ?_
          · funext ⟨x, hx⟩
            have h : x ≠ (i, j) := fun h' => hnotmem (h' ▸ hx)
            simp [h]
          · simp }
    rw [← Fintype.sum_prod_type']
    symm
    refine Fintype.sum_equiv eqv _ _ fun f => ?_
    dsimp only [eqv, Equiv.coe_fn_mk]
    rw [updateAssign_toMatrix_cons hnoOpp f]

private lemma toMatrix_mem_fst {edges : List (Nat × Nat)}
    (f : {e // e ∈ edges} → Bool × Bool) {u v : Nat} (h : (u, v) ∈ edges) :
    toMatrix edges f u v = (f ⟨(u, v), h⟩).1 := by
  classical
  simp [toMatrix, h]

private lemma toMatrix_mem_snd {edges : List (Nat × Nat)}
    (hnoOpp : ∀ e ∈ edges, (e.2, e.1) ∉ edges)
    (f : {e // e ∈ edges} → Bool × Bool) {u v : Nat} (h : (v, u) ∈ edges) :
    toMatrix edges f u v = (f ⟨(v, u), h⟩).2 := by
  classical
  have h1 : (u, v) ∉ edges := hnoOpp (v, u) h
  simp [toMatrix, h1, h]

private lemma toMatrix_not_mem {edges : List (Nat × Nat)}
    (f : {e // e ∈ edges} → Bool × Bool) {u v : Nat}
    (h1 : (u, v) ∉ edges) (h2 : (v, u) ∉ edges) :
    toMatrix edges f u v = false := by
  classical
  simp [toMatrix, h1, h2]

/-! ### Part 2: Permutation invariance of `vertexTensorHom` -/

private lemma length_insertEverywhere {α : Type} (x : α) (ys : List α) :
    (insertEverywhere x ys).length = ys.length + 1 := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [insertEverywhere, ih]

private lemma length_mem_insertEverywhere {α : Type} {x : α} {ys p : List α}
    (hp : p ∈ insertEverywhere x ys) : p.length = ys.length + 1 := by
  induction ys generalizing p with
  | nil =>
    simp [insertEverywhere] at hp
    subst hp; rfl
  | cons y ys ih =>
    simp only [insertEverywhere, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · simp
    · simp [ih hq]

private lemma length_mem_perms {α : Type} {L p : List α} (hp : p ∈ perms L) :
    p.length = L.length := by
  induction L generalizing p with
  | nil => simp [perms] at hp; subst hp; rfl
  | cons x xs ih =>
    simp only [perms, List.mem_flatMap] at hp
    rcases hp with ⟨q, hq, hqp⟩
    rw [length_mem_insertEverywhere hqp, ih hq]
    rfl

private lemma getElem_insertEverywhere {α : Type} (x : α) (ys : List α)
    (j : Fin (ys.length + 1)) :
    (insertEverywhere x ys)[j.val]'(by rw [length_insertEverywhere]; exact j.isLt) =
      ys.take j.val ++ x :: ys.drop j.val := by
  induction ys with
  | nil =>
    fin_cases j
    rfl
  | cons y ys ih =>
    cases j using Fin.cases with
    | zero => simp [insertEverywhere]
    | succ j' =>
      simp only [insertEverywhere, Fin.val_succ, List.getElem_cons_succ, List.getElem_map]
      rw [ih j']
      simp

private lemma prod_zip_insert {α : Type} (F : α → α → Int) (K : List α) (a : α) (p : List α)
    (j : Nat) (hj : j ≤ p.length) (hK : K.length = p.length + 1) :
    ((K.zip (p.take j ++ a :: p.drop j)).map fun jp => F jp.1 jp.2).prod =
      F (K[j]'(by omega)) a *
        (((K.take j ++ K.drop (j + 1)).zip p).map fun jp => F jp.1 jp.2).prod := by
  have hjK : j < K.length := by omega
  have hKsplit : K = K.take j ++ K[j]'hjK :: K.drop (j + 1) := by
    have hd : K.drop j = K[j]'hjK :: K.drop (j + 1) := List.drop_eq_getElem_cons hjK
    rw [← hd, List.take_append_drop]
  have hlen1 : (K.take j).length = (p.take j).length := by
    simp [List.length_take]; omega
  conv_lhs => rw [hKsplit]
  rw [List.zip_append hlen1, List.zip_cons_cons, List.map_append, List.prod_append,
    List.map_cons, List.prod_cons]
  have hrhs : (K.take j ++ K.drop (j + 1)).zip p =
      (K.take j).zip (p.take j) ++ (K.drop (j + 1)).zip (p.drop j) := by
    conv_lhs => rw [← List.take_append_drop j p]
    exact List.zip_append hlen1
  rw [hrhs, List.map_append, List.prod_append]
  ring

private lemma getElem_take_append_drop_succ {α : Type} (K : List α) (n : Nat)
    (hK : K.length = n + 1) (j : Fin (n + 1)) (r : Fin n) :
    (K.take j.val ++ K.drop (j.val + 1))[r.val]'(by
      have := r.isLt; have := j.isLt; simp [List.length_take, List.length_drop]; omega) =
      K[(j.succAbove r).val]'(by have := (j.succAbove r).isLt; omega) := by
  have hj := j.isLt
  have hrlt := r.isLt
  by_cases hr : r.val < j.val
  · have hlt : r.val < (K.take j.val).length := by simp [List.length_take]; omega
    rw [List.getElem_append_left hlt, List.getElem_take]
    have hs : (j.succAbove r).val = r.val := by
      rw [Fin.succAbove_of_castSucc_lt]
      · rfl
      · exact Fin.lt_def.mpr hr
    congr 1
    exact hs.symm
  · have hge : (K.take j.val).length ≤ r.val := by simp [List.length_take]; omega
    rw [List.getElem_append_right hge, List.getElem_drop]
    have hlt2 : (K.take j.val).length = j.val := by simp [List.length_take]; omega
    have hs : (j.succAbove r).val = r.val + 1 := by
      rw [Fin.succAbove_of_le_castSucc]
      · simp
      · exact Fin.le_def.mpr (by simp; omega)
    congr 1; omega

private lemma sum_perms_zip_eq_fintype_sum {α : Type} (F : α → α → Int) :
    ∀ (L K : List α) (hK : K.length = L.length),
      ((perms L).map fun p => ((K.zip p).map fun jp => F jp.1 jp.2).prod).sum =
        ∑ σ : Equiv.Perm (Fin L.length),
          ∏ k : Fin L.length, F (K[k.val]'(hK.symm ▸ k.isLt)) (L[(σ k).val]) := by
  intro L
  induction L with
  | nil =>
    intro K hK
    have : K = [] := List.eq_nil_of_length_eq_zero hK
    subst this
    simp [perms]
  | cons a as ih =>
    intro K hK
    have hKlen : K.length = as.length + 1 := hK
    have hstep :
        ((perms (a :: as)).map fun p => ((K.zip p).map fun jp => F jp.1 jp.2).prod).sum =
        ((perms as).map fun p =>
          ∑ j : Fin (as.length + 1),
            ((K.zip (p.take j.val ++ a :: p.drop j.val)).map
              fun jp => F jp.1 jp.2).prod).sum := by
      simp only [perms]
      rw [list_sum_flatMap]
      congr 1
      apply List.map_congr_left
      intro p hp
      have hp_len : p.length = as.length := length_mem_perms hp
      rw [← List.sum_ofFn (f := fun j : Fin (as.length + 1) =>
        ((K.zip (p.take j.val ++ a :: p.drop j.val)).map fun jp => F jp.1 jp.2).prod)]
      congr 1
      apply List.ext_getElem
      · simp [length_insertEverywhere, hp_len]
      · intro j hj1 hj2
        simp only [List.getElem_map, List.getElem_ofFn]
        simp only [List.length_ofFn] at hj2
        have hj' : j < p.length + 1 := by omega
        have := getElem_insertEverywhere a p ⟨j, hj'⟩
        simpa using congrArg (fun q => ((K.zip q).map fun jp => F jp.1 jp.2).prod) this
    rw [hstep]
    have hcomm : ∀ (ls : List (List α)) (g : List α → Fin (as.length + 1) → Int),
        (ls.map fun p => ∑ j : Fin (as.length + 1), g p j).sum =
          ∑ j : Fin (as.length + 1), (ls.map fun p => g p j).sum := by
      intro ls g
      induction ls with
      | nil => simp
      | cons p ps ihp => simp [ihp, Finset.sum_add_distrib]
    rw [hcomm]
    -- Re-index RHS via (j, τ) ↦ σ with σ j = 0 and σ (j.succAbove r) = (τ r).succ
    let e0 : Fin (as.length + 1) ≃ Option (Fin as.length) :=
      { toFun := Fin.cases none some
        invFun := Option.elim' 0 Fin.succ
        left_inv := fun k => by cases k using Fin.cases <;> rfl
        right_inv := fun o => by cases o <;> rfl }
    let ej (j : Fin (as.length + 1)) : Fin (as.length + 1) ≃ Option (Fin as.length) :=
      { toFun := Fin.succAboveCases j none some
        invFun := Option.elim' j j.succAbove
        left_inv := fun k => by cases k using Fin.succAboveCases j <;> simp
        right_inv := fun o => by cases o <;> simp }
    let insFun (x : Fin (as.length + 1) × Equiv.Perm (Fin as.length)) :
        Equiv.Perm (Fin (as.length + 1)) :=
      (ej x.1).trans ((Equiv.optionCongr x.2).trans e0.symm)
    have hins0 : ∀ j τ, insFun (j, τ) j = 0 := fun j τ => by
      simp [insFun, ej, e0]
    have hinss : ∀ j τ (r : Fin as.length), insFun (j, τ) (j.succAbove r) = (τ r).succ :=
      fun j τ r => by simp [insFun, ej, e0]
    have hins_inj : Function.Injective insFun := by
      rintro ⟨j1, τ1⟩ ⟨j2, τ2⟩ h
      have hj : j1 = j2 := by
        have h0 : insFun (j2, τ2) j1 = 0 := by rw [← h]; exact hins0 j1 τ1
        have h1 : insFun (j2, τ2) j1 = insFun (j2, τ2) j2 := h0.trans (hins0 j2 τ2).symm
        exact (insFun (j2, τ2)).injective h1
      subst hj
      refine Prod.ext rfl (Equiv.ext fun r => ?_)
      have hr : insFun (j1, τ1) (j1.succAbove r) = insFun (j1, τ2) (j1.succAbove r) :=
        congrArg (fun σ => σ (j1.succAbove r)) h
      rw [hinss, hinss] at hr
      exact Fin.succ_inj.mp hr
    have hins_card :
        Fintype.card (Fin (as.length + 1) × Equiv.Perm (Fin as.length)) =
        Fintype.card (Equiv.Perm (Fin (as.length + 1))) := by
      simp [Fintype.card_perm, Nat.factorial_succ]
    let ePerm : Fin (as.length + 1) × Equiv.Perm (Fin as.length) ≃
        Equiv.Perm (Fin (as.length + 1)) :=
      Equiv.ofBijective insFun ((Fintype.bijective_iff_injective_and_card insFun).mpr ⟨hins_inj, hins_card⟩)
    change _ = ∑ σ : Equiv.Perm (Fin (as.length + 1)),
      ∏ k : Fin (as.length + 1), F (K[k.val]'(hK.symm ▸ k.isLt)) ((a :: as)[(σ k).val])
    rw [← Fintype.sum_equiv ePerm
      (fun x : Fin (as.length + 1) × Equiv.Perm (Fin as.length) =>
        ∏ k : Fin (as.length + 1), F (K[k.val]'(hK.symm ▸ k.isLt)) ((a :: as)[(ePerm x k).val]))
      (fun σ : Equiv.Perm (Fin (as.length + 1)) =>
        ∏ k : Fin (as.length + 1), F (K[k.val]'(hK.symm ▸ k.isLt)) ((a :: as)[(σ k).val]))
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    let Kj : List α := K.take j.val ++ K.drop (j.val + 1)
    have hKj_len : Kj.length = as.length := by
      have := j.isLt; simp [Kj, List.length_take, List.length_drop]; omega
    have hpull :
        ((perms as).map fun p =>
          ((K.zip (p.take j.val ++ a :: p.drop j.val)).map fun jp => F jp.1 jp.2).prod).sum =
        F (K[j.val]'(hK.symm ▸ j.isLt)) a *
          ((perms as).map fun p => ((Kj.zip p).map fun jp => F jp.1 jp.2).prod).sum := by
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro p hp
      have hp_len : p.length = as.length := length_mem_perms hp
      have := j.isLt
      exact prod_zip_insert F K a p j.val (by omega) (by omega)
    rw [hpull, ih Kj hKj_len, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Fin.prod_univ_succAbove _ j]
    have hσ0 : (ePerm (j, τ)) j = 0 := hins0 j τ
    have hσs : ∀ r : Fin as.length, (ePerm (j, τ)) (j.succAbove r) = (τ r).succ := hinss j τ
    simp only [hσ0, hσs, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    congr 1
    have hget := getElem_take_append_drop_succ K as.length hKlen j r
    simpa [Kj] using hget

private lemma exists_equiv_of_perm {α : Type} {L₁ L₂ : List α} (hp : L₁.Perm L₂) :
    ∃ e : Fin L₁.length ≃ Fin L₂.length, ∀ k : Fin L₁.length, L₂[(e k).val] = L₁[k.val] := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun k => Fin.elim0 k⟩
  | cons x _ ih =>
    rcases ih with ⟨e, he⟩
    let e' : Fin (_ + 1) ≃ Fin (_ + 1) :=
      { toFun := Fin.cases 0 (fun k => (e k).succ)
        invFun := Fin.cases 0 (fun k => (e.symm k).succ)
        left_inv := fun k => by cases k using Fin.cases <;> simp
        right_inv := fun k => by cases k using Fin.cases <;> simp }
    refine ⟨e', fun k => ?_⟩
    cases k using Fin.cases with
    | zero => rfl
    | succ k' => simpa [e'] using he k'
  | swap x y l =>
    let e' : Fin (l.length + 1 + 1) ≃ Fin (l.length + 1 + 1) :=
      Equiv.swap (0 : Fin (l.length + 1 + 1)) (1 : Fin (l.length + 1 + 1))
    refine ⟨e', fun k => ?_⟩
    cases k using Fin.cases with
    | zero => simp [e']
    | succ k1 =>
      cases k1 using Fin.cases with
      | zero => simp [e']
      | succ k2 =>
        have h0 : k2.succ.succ ≠ (0 : Fin (l.length + 1 + 1)) := Fin.succ_ne_zero _
        have h1 : k2.succ.succ ≠ (1 : Fin (l.length + 1 + 1)) := by
          intro h; exact Fin.succ_ne_zero k2 (Fin.succ_inj.mp h)
        simp [e', Equiv.swap_apply_of_ne_of_ne h0 h1]
  | trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨e1, he1⟩
    rcases ih2 with ⟨e2, he2⟩
    exact ⟨e1.trans e2, fun k => (he2 (e1 k)).trans (he1 k)⟩

private lemma symTensor_perm {α : Type} (F : α → α → Int) {L₁ L₂ : List α} (hp : L₁.Perm L₂) :
    ((perms L₁).map fun p => ((L₁.zip p).map fun jp => F jp.1 jp.2).prod).sum =
    ((perms L₂).map fun p => ((L₂.zip p).map fun jp => F jp.1 jp.2).prod).sum := by
  rw [sum_perms_zip_eq_fintype_sum F L₁ L₁ rfl, sum_perms_zip_eq_fintype_sum F L₂ L₂ rfl]
  obtain ⟨e, he⟩ := exists_equiv_of_perm hp
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ => ?_
  refine Fintype.prod_equiv e _ _ fun k => ?_
  have h1 : L₂[(e k).val] = L₁[k.val] := he k
  have h2 : L₂[(Equiv.permCongr e σ (e k)).val] = L₁[(σ k).val] := by
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact he (σ k)
  rw [h1, h2]

private lemma symTensor_map {α β : Type} (F : β → β → Int) (g : α → β) (L : List α) :
    ((perms (L.map g)).map fun p => (((L.map g).zip p).map fun jp => F jp.1 jp.2).prod).sum =
    ((perms L).map fun p => ((L.zip p).map fun jp => F (g jp.1) (g jp.2)).prod).sum := by
  rw [sum_perms_zip_eq_fintype_sum F (L.map g) (L.map g) rfl,
    sum_perms_zip_eq_fintype_sum (fun u w => F (g u) (g w)) L L rfl]
  let e : Fin (L.map g).length ≃ Fin L.length := finCongr (List.length_map g)
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ => ?_
  refine Fintype.prod_equiv e _ _ fun k => ?_
  simp [e, Equiv.permCongr_apply]

/-! ### Part 3: Graph automorphism covariance -/

private lemma mem_neighbors_iff {edges : List (Nat × Nat)}
    (hnoLoop : ∀ e ∈ edges, e.1 ≠ e.2) {v u : Nat} :
    u ∈ neighbors edges v ↔ (v, u) ∈ edges ∨ (u, v) ∈ edges := by
  unfold neighbors
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, hab, hcond⟩
    dsimp only at hcond
    by_cases h1 : a = v
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hcond
      subst hcond
      exact Or.inl hab
    · have hb1 : (a == v) = false := beq_eq_false_iff_ne.mpr h1
      rw [hb1] at hcond
      simp only [Bool.false_eq_true, ↓reduceIte] at hcond
      by_cases h2 : b = v
      · subst h2
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hcond
        subst hcond
        exact Or.inr hab
      · have hb2 : (b == v) = false := beq_eq_false_iff_ne.mpr h2
        rw [hb2] at hcond
        simp at hcond
  · rintro (h | h)
    · refine ⟨(v, u), h, ?_⟩
      simp
    · refine ⟨(u, v), h, ?_⟩
      have hne : u ≠ v := hnoLoop (u, v) h
      simp [beq_eq_false_iff_ne.mpr hne]

private lemma nodup_neighbors {edges : List (Nat × Nat)}
    (hnodup : edges.Nodup) (hnoLoop : ∀ e ∈ edges, e.1 ≠ e.2)
    (hnoOpp : ∀ e ∈ edges, (e.2, e.1) ∉ edges) (v : Nat) :
    (neighbors edges v).Nodup := by
  unfold neighbors
  induction edges with
  | nil => simp
  | cons e rest ih =>
    rcases e with ⟨a, b⟩
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnotmem, hnodup_rest⟩
    have hnoLoop_rest : ∀ e ∈ rest, e.1 ≠ e.2 :=
      fun e he => hnoLoop e (List.mem_cons_of_mem _ he)
    have hnoOpp_rest : ∀ e ∈ rest, (e.2, e.1) ∉ rest :=
      fun e he h => hnoOpp e (List.mem_cons_of_mem _ he) (List.mem_cons_of_mem _ h)
    have ih' := ih hnodup_rest hnoLoop_rest hnoOpp_rest
    simp only [List.filterMap_cons]
    by_cases h1 : a = v
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih'⟩
      intro hmem
      have hm := (mem_neighbors_iff hnoLoop_rest).mp hmem
      rcases hm with h | h
      · exact hnotmem h
      · exact hnoOpp (a, b) (List.mem_cons_self ..) (List.mem_cons_of_mem _ h)
    · have hb1 : (a == v) = false := beq_eq_false_iff_ne.mpr h1
      rw [hb1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : b = v
      · subst h2
        simp only [beq_self_eq_true, ↓reduceIte, List.nodup_cons]
        refine ⟨?_, ih'⟩
        intro hmem
        have hm := (mem_neighbors_iff hnoLoop_rest).mp hmem
        rcases hm with h | h
        · exact hnoOpp (a, b) (List.mem_cons_self ..) (List.mem_cons_of_mem _ h)
        · exact hnotmem h
      · have hb2 : (b == v) = false := beq_eq_false_iff_ne.mpr h2
        rw [hb2]
        simpa using ih'

private lemma omegaForm_swap (a b : Bool) : omegaForm b a = -omegaForm a b := by
  cases a <;> cases b <;> rfl

private lemma list_prod_eq_fintype_prod {α : Type} [DecidableEq α] {L : List α}
    (hnd : L.Nodup) (g : α → Int) :
    (L.map g).prod = ∏ x : {a // a ∈ L}, g x.1 := by
  classical
  have h1 : (L.map g).prod = ∏ a ∈ L.toFinset, g a := by
    rw [List.prod_toFinset _ hnd]
  rw [h1, ← Finset.prod_coe_sort L.toFinset g]
  refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun a => List.mem_toFinset) _ _ (fun _ => rfl)

private lemma spinorIGHom_auto (n : Nat) (edges : List (Nat × Nat)) (σ σInv : Nat → Nat)
    (hval : isValidGraph n edges) (hauto : isGraphAuto n edges σ σInv) (x y : Nat → Int) :
    spinorIGHom n edges (fun v => x (σ v)) (fun v => y (σ v)) =
      (-1 : Int) ^ (reversedEdgesCount edges σ) * spinorIGHom n edges x y := by
  classical
  rcases hval with ⟨hnodup, hbounds, hnoOpp⟩
  rcases hauto with ⟨hbij, hadj⟩
  have hnoLoop : ∀ e ∈ edges, e.1 ≠ e.2 := fun e he => (hbounds e he).2.2
  -- Edge bijection induced by σ
  have hedge_fwd : ∀ e ∈ edges, (σ e.1, σ e.2) ∈ edges ∨ (σ e.2, σ e.1) ∈ edges := by
    intro e he
    have hb := hbounds e he
    exact (hadj e.1 e.2 hb.1 hb.2.1).mp (Or.inl he)
  have hedge_bwd : ∀ e ∈ edges, (σInv e.1, σInv e.2) ∈ edges ∨ (σInv e.2, σInv e.1) ∈ edges := by
    intro e he
    have hb := hbounds e he
    have h1 := hbij e.1 hb.1
    have h2 := hbij e.2 hb.2.1
    have := (hadj (σInv e.1) (σInv e.2) h1.2.1 h2.2.1).mpr
    rw [h1.2.2.2, h2.2.2.2] at this
    exact this (Or.inl he)
  let edgeMapFun : {e // e ∈ edges} → {e // e ∈ edges} := fun ⟨e, he⟩ =>
    if h1 : (σ e.1, σ e.2) ∈ edges then ⟨(σ e.1, σ e.2), h1⟩
    else ⟨(σ e.2, σ e.1), (hedge_fwd e he).resolve_left h1⟩
  let edgeMapInv : {e // e ∈ edges} → {e // e ∈ edges} := fun ⟨e, he⟩ =>
    if h1 : (σInv e.1, σInv e.2) ∈ edges then ⟨(σInv e.1, σInv e.2), h1⟩
    else ⟨(σInv e.2, σInv e.1), (hedge_bwd e he).resolve_left h1⟩
  let edgeMap : {e // e ∈ edges} ≃ {e // e ∈ edges} :=
    { toFun := edgeMapFun
      invFun := edgeMapInv
      left_inv := fun ⟨⟨i, j⟩, hij⟩ => by
        have hb := hbounds (i, j) hij
        have hi := hbij i hb.1
        have hj := hbij j hb.2.1
        dsimp only [edgeMapFun, edgeMapInv]
        split_ifs with h1 h2 h3
        · ext <;> simp [hi.2.2.1, hj.2.2.1]
        · exfalso; apply h2; simpa [hi.2.2.1, hj.2.2.1] using hij
        · exfalso; apply hnoOpp (i, j) hij; simpa [hi.2.2.1, hj.2.2.1] using h3
        · ext <;> simp [hi.2.2.1, hj.2.2.1]
      right_inv := fun ⟨⟨i, j⟩, hij⟩ => by
        have hb := hbounds (i, j) hij
        have hi := hbij i hb.1
        have hj := hbij j hb.2.1
        dsimp only [edgeMapFun, edgeMapInv]
        split_ifs with h1 h2 h3
        · ext <;> simp [hi.2.2.2, hj.2.2.2]
        · exfalso; apply h2; simpa [hi.2.2.2, hj.2.2.2] using hij
        · exfalso; apply hnoOpp (i, j) hij; simpa [hi.2.2.2, hj.2.2.2] using h3
        · ext <;> simp [hi.2.2.2, hj.2.2.2] }
  let isRev : {e // e ∈ edges} → Bool := fun e => decide ((σ e.1.2, σ e.1.1) ∈ edges)
  let swapIf (b : Bool) (ab : Bool × Bool) : Bool × Bool := if b then (ab.2, ab.1) else ab
  have hswap_invol : ∀ b ab, swapIf b (swapIf b ab) = ab := by
    intro b ⟨a1, a2⟩; cases b <;> rfl
  let assignMap : ({e // e ∈ edges} → Bool × Bool) ≃ ({e // e ∈ edges} → Bool × Bool) :=
    { toFun := fun f e' => swapIf (isRev (edgeMap.symm e')) (f (edgeMap.symm e'))
      invFun := fun g e => swapIf (isRev e) (g (edgeMap e))
      left_inv := fun f => by
        funext e
        simp [hswap_invol]
      right_inv := fun g => by
        funext e'
        simp [hswap_invol] }
  -- Key property: toMatrix (assignMap f) (σ u) (σ v) = toMatrix f u v for u, v < n
  have hmat : ∀ (f : {e // e ∈ edges} → Bool × Bool) (u v : Nat),
      u < n → v < n → toMatrix edges (assignMap f) (σ u) (σ v) = toMatrix edges f u v := by
    intro f u v hu hv
    by_cases huv : (u, v) ∈ edges
    · rw [toMatrix_mem_fst f huv]
      by_cases hfwd : (σ u, σ v) ∈ edges
      · rw [toMatrix_mem_fst (assignMap f) hfwd]
        have hmap : edgeMap ⟨(u, v), huv⟩ = ⟨(σ u, σ v), hfwd⟩ := by
          ext <;> simp [edgeMap, edgeMapFun, hfwd]
        have hsymm : edgeMap.symm ⟨(σ u, σ v), hfwd⟩ = ⟨(u, v), huv⟩ :=
          (edgeMap.symm_apply_eq).mpr hmap.symm
        have hnotrev : (σ v, σ u) ∉ edges := hnoOpp (σ u, σ v) hfwd
        simp [assignMap, hsymm, isRev, hnotrev, swapIf]
      · have hrev : (σ v, σ u) ∈ edges := (hedge_fwd (u, v) huv).resolve_left hfwd
        rw [toMatrix_mem_snd hnoOpp (assignMap f) hrev]
        have hmap : edgeMap ⟨(u, v), huv⟩ = ⟨(σ v, σ u), hrev⟩ := by
          ext <;> simp [edgeMap, edgeMapFun, hfwd]
        have hsymm : edgeMap.symm ⟨(σ v, σ u), hrev⟩ = ⟨(u, v), huv⟩ :=
          (edgeMap.symm_apply_eq).mpr hmap.symm
        simp [assignMap, hsymm, isRev, hrev, swapIf]
    · by_cases hvu : (v, u) ∈ edges
      · rw [toMatrix_mem_snd hnoOpp f hvu]
        by_cases hfwd : (σ v, σ u) ∈ edges
        · rw [toMatrix_mem_snd hnoOpp (assignMap f) hfwd]
          have hmap : edgeMap ⟨(v, u), hvu⟩ = ⟨(σ v, σ u), hfwd⟩ := by
            ext <;> simp [edgeMap, edgeMapFun, hfwd]
          have hsymm : edgeMap.symm ⟨(σ v, σ u), hfwd⟩ = ⟨(v, u), hvu⟩ :=
            (edgeMap.symm_apply_eq).mpr hmap.symm
          have hnotrev : (σ u, σ v) ∉ edges := hnoOpp (σ v, σ u) hfwd
          simp [assignMap, hsymm, isRev, hnotrev, swapIf]
        · have hrev : (σ u, σ v) ∈ edges := (hedge_fwd (v, u) hvu).resolve_left hfwd
          rw [toMatrix_mem_fst (assignMap f) hrev]
          have hmap : edgeMap ⟨(v, u), hvu⟩ = ⟨(σ u, σ v), hrev⟩ := by
            ext <;> simp [edgeMap, edgeMapFun, hfwd]
          have hsymm : edgeMap.symm ⟨(σ u, σ v), hrev⟩ = ⟨(v, u), hvu⟩ :=
            (edgeMap.symm_apply_eq).mpr hmap.symm
          simp [assignMap, hsymm, isRev, hrev, swapIf]
      · have hnot : ¬ ((σ u, σ v) ∈ edges ∨ (σ v, σ u) ∈ edges) := by
          intro h
          rcases (hadj u v hu hv).mpr h with h' | h'
          · exact huv h'
          · exact hvu h'
        push Not at hnot
        rw [toMatrix_not_mem f huv hvu, toMatrix_not_mem (assignMap f) hnot.1 hnot.2]
  -- Count of reversed edges
  have hrev_card : reversedEdgesCount edges σ =
      (Finset.univ.filter fun e : {e // e ∈ edges} => (σ e.1.2, σ e.1.1) ∈ edges).card := by
    unfold reversedEdgesCount
    have hnd_filt : (edges.filter fun e => edges.contains (σ e.2, σ e.1)).Nodup :=
      hnodup.filter _
    rw [← List.toFinset_card_of_nodup hnd_filt]
    refine Finset.card_bij (fun e he => ⟨e, (List.mem_filter.mp (List.mem_toFinset.mp he)).1⟩) ?_ ?_ ?_
    · intro e he
      have hm := List.mem_filter.mp (List.mem_toFinset.mp he)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [List.contains_iff_mem] using hm.2
    · intro a _ b _ hab
      exact congrArg Subtype.val hab
    · intro ⟨e, he⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      refine ⟨e, ?_, rfl⟩
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨he, by simpa [List.contains_iff_mem] using hmem⟩
  -- Omega product covariance
  have homega : ∀ f, omegaProd edges (toMatrix edges (assignMap f)) =
      (-1 : Int) ^ (reversedEdgesCount edges σ) * omegaProd edges (toMatrix edges f) := by
    intro f
    unfold omegaProd
    rw [list_prod_eq_fintype_prod hnodup, list_prod_eq_fintype_prod hnodup]
    rw [← Fintype.prod_equiv edgeMap
      (fun e : {e // e ∈ edges} =>
        omegaForm (toMatrix edges (assignMap f) (edgeMap e).1.1 (edgeMap e).1.2)
                  (toMatrix edges (assignMap f) (edgeMap e).1.2 (edgeMap e).1.1))
      (fun e : {e // e ∈ edges} =>
        omegaForm (toMatrix edges (assignMap f) e.1.1 e.1.2)
                  (toMatrix edges (assignMap f) e.1.2 e.1.1))
      (fun _ => rfl)]
    have hpt : ∀ e : {e // e ∈ edges},
        omegaForm (toMatrix edges (assignMap f) (edgeMap e).1.1 (edgeMap e).1.2)
                  (toMatrix edges (assignMap f) (edgeMap e).1.2 (edgeMap e).1.1) =
        (if (σ e.1.2, σ e.1.1) ∈ edges then (-1 : Int) else 1) *
          omegaForm (toMatrix edges f e.1.1 e.1.2) (toMatrix edges f e.1.2 e.1.1) := by
      intro ⟨⟨i, j⟩, hij⟩
      have hb := hbounds (i, j) hij
      by_cases hfwd : (σ i, σ j) ∈ edges
      · have hnotrev : (σ j, σ i) ∉ edges := hnoOpp (σ i, σ j) hfwd
        have hmap : edgeMap ⟨(i, j), hij⟩ = ⟨(σ i, σ j), hfwd⟩ := by
          ext <;> simp [edgeMap, edgeMapFun, hfwd]
        rw [hmap, if_neg hnotrev, one_mul,
          hmat f i j hb.1 hb.2.1, hmat f j i hb.2.1 hb.1]
      · have hrev : (σ j, σ i) ∈ edges := (hedge_fwd (i, j) hij).resolve_left hfwd
        have hmap : edgeMap ⟨(i, j), hij⟩ = ⟨(σ j, σ i), hrev⟩ := by
          ext <;> simp [edgeMap, edgeMapFun, hfwd]
        rw [hmap, if_pos hrev,
          hmat f j i hb.2.1 hb.1, hmat f i j hb.1 hb.2.1, omegaForm_swap]
        ring
    simp_rw [hpt, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hrev_card]
  -- Vertex tensor covariance
  have hnbrs_perm : ∀ v < n, (neighbors edges (σ v)).Perm ((neighbors edges v).map σ) := by
    intro v hv
    have hnd1 : (neighbors edges (σ v)).Nodup := nodup_neighbors hnodup hnoLoop hnoOpp (σ v)
    have hnd2 : ((neighbors edges v).map σ).Nodup := by
      refine (nodup_neighbors hnodup hnoLoop hnoOpp v).map_on ?_
      intro a ha b hb hab
      have ha' : a < n := by
        rcases (mem_neighbors_iff hnoLoop).mp ha with h | h
        · exact (hbounds _ h).2.1
        · exact (hbounds _ h).1
      have hb' : b < n := by
        rcases (mem_neighbors_iff hnoLoop).mp hb with h | h
        · exact (hbounds _ h).2.1
        · exact (hbounds _ h).1
      have := congrArg σInv hab
      rwa [(hbij a ha').2.2.1, (hbij b hb').2.2.1] at this
    refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun w => ?_
    rw [mem_neighbors_iff hnoLoop, List.mem_map]
    constructor
    · intro hw
      have hw_lt : w < n := by
        rcases hw with h | h
        · exact (hbounds _ h).2.1
        · exact (hbounds _ h).1
      have hbw := hbij w hw_lt
      refine ⟨σInv w, ?_, hbw.2.2.2⟩
      rw [mem_neighbors_iff hnoLoop]
      have := (hadj v (σInv w) hv hbw.2.1).mpr
      rw [hbw.2.2.2] at this
      exact this hw
    · rintro ⟨u, hu, rfl⟩
      have hu_lt : u < n := by
        rcases (mem_neighbors_iff hnoLoop).mp hu with h | h
        · exact (hbounds _ h).2.1
        · exact (hbounds _ h).1
      exact (hadj v u hv hu_lt).mp ((mem_neighbors_iff hnoLoop).mp hu)
  have hvtx : ∀ f (v : Nat), v < n →
      vertexTensorHom edges x y (toMatrix edges (assignMap f)) (σ v) =
      vertexTensorHom edges (fun u => x (σ u)) (fun u => y (σ u)) (toMatrix edges f) v := by
    intro f v hv
    unfold vertexTensorHom
    rw [symTensor_perm (fun u w => spinorHom x y w (toMatrix edges (assignMap f) (σ v) u))
      (hnbrs_perm v hv)]
    rw [symTensor_map (fun u w => spinorHom x y w (toMatrix edges (assignMap f) (σ v) u)) σ
      (neighbors edges v)]
    congr 1
    apply List.map_congr_left
    intro p hp
    congr 1
    apply List.map_congr_left
    intro jp hjp
    have hjp1 : jp.1 ∈ neighbors edges v := (List.of_mem_zip hjp).1
    have hjp1_lt : jp.1 < n := by
      rcases (mem_neighbors_iff hnoLoop).mp hjp1 with h | h
      · exact (hbounds _ h).2.1
      · exact (hbounds _ h).1
    rw [hmat f v jp.1 hv hjp1_lt]
    rfl
  -- Full tensor covariance
  have hfull : ∀ f,
      fullTensorHom n edges x y (toMatrix edges (assignMap f)) =
      fullTensorHom n edges (fun u => x (σ u)) (fun u => y (σ u)) (toMatrix edges f) := by
    intro f
    unfold fullTensorHom
    have hprod : ∀ (m : Nat) (g : Nat → Int), ((List.range m).map g).prod = ∏ k : Fin m, g k.val := by
      intro m g
      induction m with
      | zero => simp
      | succ m ih => simp [List.range_succ, Fin.prod_univ_castSucc, ih]
    rw [hprod n, hprod n]
    let eV : Fin n ≃ Fin n :=
      { toFun := fun k => ⟨σ k.val, (hbij k.val k.isLt).1⟩
        invFun := fun k => ⟨σInv k.val, (hbij k.val k.isLt).2.1⟩
        left_inv := fun k => Fin.ext (hbij k.val k.isLt).2.2.1
        right_inv := fun k => Fin.ext (hbij k.val k.isLt).2.2.2 }
    symm
    refine Fintype.prod_equiv eV _ _ fun k => ?_
    exact (hvtx f k.val k.isLt).symm
  -- Assemble spinorIGHom
  unfold spinorIGHom
  rw [sum_allEdgeAssignments edges hnodup hnoOpp, sum_allEdgeAssignments edges hnodup hnoOpp]
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_equiv assignMap.symm _ _ fun f => ?_
  have h1 := homega (assignMap.symm f)
  have h2 := hfull (assignMap.symm f)
  simp only [Equiv.apply_symm_apply] at h1 h2
  rw [h1, h2]
  have hsq : (-1 : Int) ^ (reversedEdgesCount edges σ) *
      (-1 : Int) ^ (reversedEdgesCount edges σ) = 1 := by
    rw [← mul_pow]; norm_num
  calc
    (-1 : Int) ^ reversedEdgesCount edges σ *
      ((-1 : Int) ^ reversedEdgesCount edges σ *
        omegaProd edges (toMatrix edges (assignMap.symm f)) *
        fullTensorHom n edges (fun v => x (σ v)) (fun v => y (σ v))
          (toMatrix edges (assignMap.symm f)))
      = ((-1 : Int) ^ reversedEdgesCount edges σ * (-1 : Int) ^ reversedEdgesCount edges σ) *
        (omegaProd edges (toMatrix edges (assignMap.symm f)) *
          fullTensorHom n edges (fun v => x (σ v)) (fun v => y (σ v))
            (toMatrix edges (assignMap.symm f))) := by ring
    _ = _ := by rw [hsq, one_mul]

/-! ### Part 4: Disjoint union multiplicativity -/

private lemma isValidGraph_disjointUnion {n1 n2 : Nat} {edges1 edges2 : List (Nat × Nat)}
    (h1 : isValidGraph n1 edges1) (h2 : isValidGraph n2 edges2) :
    isValidGraph (n1 + n2) (disjointUnionEdges n1 edges1 edges2) := by
  rcases h1 with ⟨hnd1, hb1, hopp1⟩
  rcases h2 with ⟨hnd2, hb2, hopp2⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold disjointUnionEdges
    rw [List.nodup_append]
    refine ⟨hnd1, ?_, ?_⟩
    · refine hnd2.map ?_
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (by omega) (by omega)
    · intro a ha b hb hab
      subst hab
      rw [List.mem_map] at hb
      rcases hb with ⟨e, _, he⟩
      have := (hb1 a ha).1
      rw [← he] at this
      omega
  · intro e he
    unfold disjointUnionEdges at he
    rw [List.mem_append, List.mem_map] at he
    rcases he with he | ⟨e', he', rfl⟩
    · have := hb1 e he; omega
    · have := hb2 e' he'; dsimp only; omega
  · intro e he hopp
    unfold disjointUnionEdges at he hopp
    rw [List.mem_append, List.mem_map] at he hopp
    rcases he with he | ⟨e1, he1, rfl⟩
    · rcases hopp with hopp | ⟨e2, he2, h2eq⟩
      · exact hopp1 e he hopp
      · have hlt := (hb1 e he).1
        have : e.2 = e2.1 + n1 ∧ e.1 = e2.2 + n1 := Prod.mk.inj h2eq.symm
        omega
    · rcases hopp with hopp | ⟨e2, he2, h2eq⟩
      · have hlt := (hb1 (e1.2 + n1, e1.1 + n1) hopp).1
        dsimp only at hlt; omega
      · have : e2.1 + n1 = e1.2 + n1 ∧ e2.2 + n1 = e1.1 + n1 := Prod.mk.inj h2eq
        have heq : e2 = (e1.2, e1.1) := Prod.ext (by omega) (by omega)
        subst heq
        exact hopp2 e1 he1 he2

private lemma spinorIGHom_disjointUnion (n1 n2 : Nat) (edges1 edges2 : List (Nat × Nat))
    (h1 : isValidGraph n1 edges1) (h2 : isValidGraph n2 edges2) (x y : Nat → Int) :
    spinorIGHom (n1 + n2) (disjointUnionEdges n1 edges1 edges2) x y =
      spinorIGHom n1 edges1 x y *
      spinorIGHom n2 edges2 (fun v => x (v + n1)) (fun v => y (v + n1)) := by
  classical
  have h12 := isValidGraph_disjointUnion h1 h2
  rcases h1 with ⟨hnd1, hb1, hopp1⟩
  rcases h2 with ⟨hnd2, hb2, hopp2⟩
  rcases h12 with ⟨hnd12, hb12, hopp12⟩
  let edges := disjointUnionEdges n1 edges1 edges2
  let shift : Nat × Nat → Nat × Nat := fun e => (e.1 + n1, e.2 + n1)
  have hshift_inj : Function.Injective shift := by
    intro a b hab
    simp only [shift, Prod.mk.injEq] at hab
    exact Prod.ext (by omega) (by omega)
  have hdisj : ∀ e ∈ edges1, ∀ e' ∈ edges2, e ≠ shift e' := by
    intro e he e' _ h
    have := (hb1 e he).1
    rw [h] at this; dsimp only [shift] at this; omega
  -- Equivalence on assignments
  let assignEquiv : ({e // e ∈ edges} → Bool × Bool) ≃
      ({e // e ∈ edges1} → Bool × Bool) × ({e // e ∈ edges2} → Bool × Bool) :=
    { toFun := fun f =>
        (fun ⟨e, he⟩ => f ⟨e, List.mem_append_left _ he⟩,
         fun ⟨e, he⟩ => f ⟨shift e, List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)⟩)
      invFun := fun ⟨f1, f2⟩ ⟨e, he⟩ =>
        if h : e ∈ edges1 then f1 ⟨e, h⟩
        else f2 ⟨(e.1 - n1, e.2 - n1), by
          have hm : e ∈ edges2.map shift := (List.mem_append.mp he).resolve_left h
          rcases List.mem_map.mp hm with ⟨e', he', rfl⟩
          simpa [shift] using he'⟩
      left_inv := fun f => by
        funext ⟨e, he⟩
        by_cases h : e ∈ edges1
        · simp [h]
        · have hm : e ∈ edges2.map shift := (List.mem_append.mp he).resolve_left h
          rcases List.mem_map.mp hm with ⟨e', he', rfl⟩
          simp [h, shift]
      right_inv := fun ⟨f1, f2⟩ => by
        refine Prod.ext ?_ ?_
        · funext ⟨e, he⟩; simp [he]
        · funext ⟨e, he⟩
          have hnot : shift e ∉ edges1 := fun h => hdisj _ h e he rfl
          simp [hnot, shift] }
  -- toMatrix restriction to G1 and G2
  have hmat1 : ∀ f (u v : Nat), u < n1 → v < n1 →
      toMatrix edges f u v = toMatrix edges1 (assignEquiv f).1 u v := by
    intro f u v hu hv
    have hnot_shift : ∀ a b, a < n1 → (a, b) ∉ edges2.map shift := by
      intro a b ha hm
      rcases List.mem_map.mp hm with ⟨e', _, he'⟩
      have : a = e'.1 + n1 := (Prod.mk.inj he').1.symm
      omega
    have hiff1 : (u, v) ∈ edges ↔ (u, v) ∈ edges1 := by
      simp [edges, disjointUnionEdges]
      intro a b _ h1 _
      omega
    have hiff2 : (v, u) ∈ edges ↔ (v, u) ∈ edges1 := by
      simp [edges, disjointUnionEdges]
      intro a b _ h1 _
      omega
    by_cases h : (u, v) ∈ edges1
    · rw [toMatrix_mem_fst f (hiff1.mpr h), toMatrix_mem_fst _ h]; rfl
    · by_cases h' : (v, u) ∈ edges1
      · rw [toMatrix_mem_snd hopp12 f (hiff2.mpr h'), toMatrix_mem_snd hopp1 _ h']; rfl
      · rw [toMatrix_not_mem f (fun hm => h (hiff1.mp hm)) (fun hm => h' (hiff2.mp hm)),
            toMatrix_not_mem _ h h']
  have hmat2 : ∀ f (u v : Nat),
      toMatrix edges f (u + n1) (v + n1) = toMatrix edges2 (assignEquiv f).2 u v := by
    intro f u v
    have hnot1 : ∀ a b, (a + n1, b + n1) ∉ edges1 := by
      intro a b hm; have := (hb1 _ hm).1; omega
    have hiff1 : (u + n1, v + n1) ∈ edges ↔ (u, v) ∈ edges2 := by
      simp only [edges, disjointUnionEdges, List.mem_append, hnot1, false_or, List.mem_map]
      constructor
      · rintro ⟨e, he, h⟩
        have : e = (u, v) := hshift_inj h
        subst this; exact he
      · intro h; exact ⟨(u, v), h, rfl⟩
    have hiff2 : (v + n1, u + n1) ∈ edges ↔ (v, u) ∈ edges2 := by
      simp only [edges, disjointUnionEdges, List.mem_append, hnot1, false_or, List.mem_map]
      constructor
      · rintro ⟨e, he, h⟩
        have : e = (v, u) := hshift_inj h
        subst this; exact he
      · intro h; exact ⟨(v, u), h, rfl⟩
    by_cases h : (u, v) ∈ edges2
    · rw [toMatrix_mem_fst f (hiff1.mpr h), toMatrix_mem_fst _ h]; rfl
    · by_cases h' : (v, u) ∈ edges2
      · rw [toMatrix_mem_snd hopp12 f (hiff2.mpr h'), toMatrix_mem_snd hopp2 _ h']; rfl
      · rw [toMatrix_not_mem f (fun hm => h (hiff1.mp hm)) (fun hm => h' (hiff2.mp hm)),
            toMatrix_not_mem _ h h']
  -- omegaProd splits
  have homega : ∀ f,
      omegaProd edges (toMatrix edges f) =
      omegaProd edges1 (toMatrix edges1 (assignEquiv f).1) *
      omegaProd edges2 (toMatrix edges2 (assignEquiv f).2) := by
    intro f
    unfold omegaProd
    change ((edges1 ++ edges2.map shift).map _).prod = _
    rw [List.map_append, List.prod_append, List.map_map]
    congr 1
    · congr 1
      apply List.map_congr_left
      intro e he
      have hb := hb1 e he
      rw [hmat1 f e.1 e.2 hb.1 hb.2.1, hmat1 f e.2 e.1 hb.2.1 hb.1]
    · congr 1
      apply List.map_congr_left
      intro e _
      dsimp only [Function.comp_def, shift]
      rw [hmat2 f e.1 e.2, hmat2 f e.2 e.1]
  -- neighbors split
  have hnbrs1 : ∀ v < n1, neighbors edges v = neighbors edges1 v := by
    intro v hv
    unfold neighbors
    change (edges1 ++ edges2.map shift).filterMap _ = _
    rw [List.filterMap_append]
    suffices (edges2.map shift).filterMap (fun e =>
        if e.1 == v then some e.2 else if e.2 == v then some e.1 else none) = [] by
      rw [this, List.append_nil]
    rw [List.filterMap_eq_nil_iff]
    intro e he
    rcases List.mem_map.mp he with ⟨e', _, rfl⟩
    have h1 : (e'.1 + n1 == v) = false := beq_eq_false_iff_ne.mpr (by omega)
    have h2 : (e'.2 + n1 == v) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp [shift, h1, h2]
  have hnbrs2 : ∀ v : Nat, neighbors edges (v + n1) = (neighbors edges2 v).map (· + n1) := by
    intro v
    unfold neighbors
    change (edges1 ++ edges2.map shift).filterMap _ = _
    rw [List.filterMap_append]
    have hnil : edges1.filterMap (fun e =>
        if e.1 == v + n1 then some e.2 else if e.2 == v + n1 then some e.1 else none) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro e he
      have hb := hb1 e he
      have h1 : (e.1 == v + n1) = false := beq_eq_false_iff_ne.mpr (by omega)
      have h2 : (e.2 == v + n1) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp [h1, h2]
    have hfm : ∀ (l : List (Nat × Nat)),
        (l.map shift).filterMap (fun e =>
          if e.1 == v + n1 then some e.2 else if e.2 == v + n1 then some e.1 else none) =
        (l.filterMap fun e =>
          if e.1 == v then some e.2 else if e.2 == v then some e.1 else none).map (· + n1) := by
      intro l
      induction l with
      | nil => rfl
      | cons e es ih =>
        simp only [List.map_cons, List.filterMap_cons]
        have heq1 : (e.1 + n1 == v + n1) = (e.1 == v) := by
          by_cases h : e.1 = v <;> simp [h]
        have heq2 : (e.2 + n1 == v + n1) = (e.2 == v) := by
          by_cases h : e.2 = v <;> simp [h]
        dsimp only [shift]
        rw [heq1, heq2]
        by_cases h1 : e.1 = v
        · subst h1; simp only [beq_self_eq_true, ↓reduceIte, List.map_cons]; rw [ih]
        · have hb1 : (e.1 == v) = false := beq_eq_false_iff_ne.mpr h1
          rw [hb1]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : e.2 = v
          · subst h2; simp only [beq_self_eq_true, ↓reduceIte, List.map_cons]; rw [ih]
          · have hb2 : (e.2 == v) = false := beq_eq_false_iff_ne.mpr h2
            rw [hb2]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    rw [hnil, List.nil_append, hfm]
  -- fullTensorHom splits
  have hfull : ∀ f,
      fullTensorHom (n1 + n2) edges x y (toMatrix edges f) =
      fullTensorHom n1 edges1 x y (toMatrix edges1 (assignEquiv f).1) *
      fullTensorHom n2 edges2 (fun v => x (v + n1)) (fun v => y (v + n1))
        (toMatrix edges2 (assignEquiv f).2) := by
    intro f
    unfold fullTensorHom
    rw [List.range_add, List.map_append, List.prod_append, List.map_map]
    congr 1
    · congr 1
      apply List.map_congr_left
      intro v hv
      have hv1 : v < n1 := List.mem_range.mp hv
      unfold vertexTensorHom
      dsimp only
      rw [hnbrs1 v hv1]
      congr 1
      apply List.map_congr_left
      intro p _
      congr 1
      apply List.map_congr_left
      intro jp hjp
      have hjp1 : jp.1 ∈ neighbors edges1 v := (List.of_mem_zip hjp).1
      have hjp1_lt : jp.1 < n1 := by
        rcases (mem_neighbors_iff (fun e he => (hb1 e he).2.2)).mp hjp1 with h | h
        · exact (hb1 _ h).2.1
        · exact (hb1 _ h).1
      rw [hmat1 f v jp.1 hv1 hjp1_lt]
    · congr 1
      apply List.map_congr_left
      intro v _
      dsimp only [Function.comp_def]
      rw [Nat.add_comm n1 v]
      unfold vertexTensorHom
      rw [hnbrs2 v]
      rw [symTensor_map (fun u w => spinorHom x y w (toMatrix edges f (v + n1) u))
        (· + n1) (neighbors edges2 v)]
      congr 1
      apply List.map_congr_left
      intro p _
      congr 1
      apply List.map_congr_left
      intro jp _
      rw [hmat2 f v jp.1]
      rfl
  -- Assemble spinorIGHom
  unfold spinorIGHom
  rw [sum_allEdgeAssignments edges hnd12 hopp12,
      sum_allEdgeAssignments edges1 hnd1 hopp1,
      sum_allEdgeAssignments edges2 hnd2 hopp2]
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv assignEquiv _ _ fun f => ?_
  rw [homega f, hfull f]
  ring

end OMA_mo_382335_R1_H3

open OMA_mo_382335_R1_H3

theorem OMA.solution : OMA.R_mo_382335_R1.H3 :=
  ⟨spinorIGHom_auto, spinorIGHom_disjointUnion⟩
