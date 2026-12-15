import OMAReductions.R_opg_p_vs_np_R3

namespace OMA.P_opg_p_vs_np_R3_H3

open Computability Turing StateTransition OMA.S_opg_p_vs_np OMA.R_opg_p_vs_np_R3

section PadMachine

variable (p : Polynomial ℕ) {D : List Bool → Bool}
variable (cD : TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool D)

/-- Labels for the padding and encoding front-end. -/
private inductive PadLab (d : ℕ) where
  | copyLen
  | addConst (j : Fin (d + 1))
  | mulOuter (j : Fin d)
  | mulInner (j : Fin d)
  | mulRestoreLen (j : Fin d)
  | mulRestoreAcc (j : Fin d)
  | clearLen
  | powOuter
  | powDouble
  | powRestore
  | emitPad
  | emitX
  deriving DecidableEq

private instance instFintypePadLab (d : ℕ) : Fintype (PadLab d) := by
  let e : PadLab d ≃
      (Unit ⊕ Fin (d + 1) ⊕ Fin d ⊕ Fin d ⊕ Fin d ⊕ Fin d ⊕
        Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit) :=
    { toFun := fun
        | .copyLen => Sum.inl ()
        | .addConst j => Sum.inr (Sum.inl j)
        | .mulOuter j => Sum.inr (Sum.inr (Sum.inl j))
        | .mulInner j => Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
        | .mulRestoreLen j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
        | .mulRestoreAcc j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))
        | .clearLen => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))
        | .powOuter => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))
        | .powDouble => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))
        | .powRestore => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))
        | .emitPad => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))))
        | .emitX => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))))
      invFun := fun
        | Sum.inl () => .copyLen
        | Sum.inr (Sum.inl j) => .addConst j
        | Sum.inr (Sum.inr (Sum.inl j)) => .mulOuter j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => .mulInner j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => .mulRestoreLen j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) => .mulRestoreAcc j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))) => .clearLen
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))) => .powOuter
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))) => .powDouble
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) => .powRestore
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))) => .emitPad
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))) => .emitX
      left_inv := by intro x; cases x <;> rfl
      right_inv := by
        intro x
        rcases x with ⟨⟩ | j | j | j | j | j | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

private abbrev K' := Sum (Fin 6) cD.tm.K
private abbrev Λ' := Sum (PadLab p.natDegree) cD.tm.Λ
private abbrev σ' := cD.tm.σ × Option Bool

private abbrev Γ' : K' cD → Type
  | Sum.inl ⟨0, _⟩ => Bool
  | Sum.inl ⟨1, _⟩ => Bool
  | Sum.inl ⟨_, _⟩ => Unit
  | Sum.inr k => cD.tm.Γ k

private abbrev kInp : K' cD := Sum.inl ⟨0, by decide⟩
private abbrev kXRev : K' cD := Sum.inl ⟨1, by decide⟩
private abbrev kLen : K' cD := Sum.inl ⟨2, by decide⟩
private abbrev kLenTmp : K' cD := Sum.inl ⟨3, by decide⟩
private abbrev kAcc : K' cD := Sum.inl ⟨4, by decide⟩
private abbrev kTmp : K' cD := Sum.inl ⟨5, by decide⟩

private def pushUnits {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) (h : Γ k = Unit) :
    ℕ → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | 0, q => q
  | m + 1, q => TM2.Stmt.push k (fun _ => h ▸ ()) (pushUnits k h m q)

private def liftStmt : TM2.Stmt cD.tm.Γ cD.tm.Λ cD.tm.σ → TM2.Stmt (Γ' cD) (Λ' p cD) (σ' cD)
  | .push k f q => .push (Sum.inr k) (fun s => f s.1) (liftStmt q)
  | .peek k f q => .peek (Sum.inr k) (fun s o => (f s.1 o, s.2)) (liftStmt q)
  | .pop k f q => .pop (Sum.inr k) (fun s o => (f s.1 o, s.2)) (liftStmt q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftStmt q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftStmt q₁) (liftStmt q₂)
  | .goto f => .goto (fun s => Sum.inr (f s.1))
  | .halt => .halt

private def padStmt : PadLab p.natDegree → TM2.Stmt (Γ' cD) (Λ' p cD) (σ' cD)
  | .copyLen =>
    .pop (kInp cD) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.push (kXRev cD) (fun s => s.2.getD false)
          (.push (kLen cD) (fun _ => ())
            (.goto (fun _ => Sum.inl .copyLen))))
        (.goto (fun _ => Sum.inl (.addConst ⟨0, Nat.zero_lt_succ _⟩))))
  | .addConst j =>
    pushUnits (kAcc cD) rfl (p.coeff (p.natDegree - j.1))
      (if h : j.1 < p.natDegree then
        .goto (fun _ => Sum.inl (.mulOuter ⟨j.1, h⟩))
      else
        .goto (fun _ => Sum.inl .clearLen))
  | .mulOuter j =>
    .pop (kAcc cD) (fun s o => (s.1, o.map fun _ => true))
      (.branch (fun s => s.2.isSome)
        (.goto (fun _ => Sum.inl (.mulInner j)))
        (.goto (fun _ => Sum.inl (.mulRestoreAcc j))))
  | .mulInner j =>
    .pop (kLen cD) (fun s o => (s.1, o.map fun _ => true))
      (.branch (fun s => s.2.isSome)
        (.push (kTmp cD) (fun _ => ())
          (.push (kLenTmp cD) (fun _ => ())
            (.goto (fun _ => Sum.inl (.mulInner j)))))
        (.goto (fun _ => Sum.inl (.mulRestoreLen j))))
  | .mulRestoreLen j =>
    .pop (kLenTmp cD) (fun s o => (s.1, o.map fun _ => true))
      (.branch (fun s => s.2.isSome)
        (.push (kLen cD) (fun _ => ())
          (.goto (fun _ => Sum.inl (.mulRestoreLen j))))
        (.goto (fun _ => Sum.inl (.mulOuter j))))
  | .mulRestoreAcc j =>
    .pop (kTmp cD) (fun s o => (s.1, o.map fun _ => true))
      (.branch (fun s => s.2.isSome)
        (.push (kAcc cD) (fun _ => ())
          (.goto (fun _ => Sum.inl (.mulRestoreAcc j))))
        (.goto (fun _ => Sum.inl (.addConst j.succ))))
  | .clearLen =>
    .pop (kLen cD) (fun s o => (s.1, o.map fun _ => true))
      (.branch (fun s => s.2.isSome)
        (.goto (fun _ => Sum.inl .clearLen))
        (.push (kLen cD) (fun _ => ())
          (.goto (fun _ => Sum.inl .powOuter))))
  | .powOuter =>
    .pop (kAcc cD) (fun s o => (s.1, o.map fun _ => true))
      (.branch (fun s => s.2.isSome)
        (.goto (fun _ => Sum.inl .powDouble))
        (.goto (fun _ => Sum.inl .emitPad)))
  | .powDouble =>
    .pop (kLen cD) (fun s o => (s.1, o.map fun _ => true))
      (.branch (fun s => s.2.isSome)
        (.push (kLenTmp cD) (fun _ => ())
          (.push (kLenTmp cD) (fun _ => ())
            (.goto (fun _ => Sum.inl .powDouble))))
        (.goto (fun _ => Sum.inl .powRestore)))
  | .powRestore =>
    .pop (kLenTmp cD) (fun s o => (s.1, o.map fun _ => true))
      (.branch (fun s => s.2.isSome)
        (.push (kLen cD) (fun _ => ())
          (.goto (fun _ => Sum.inl .powRestore)))
        (.goto (fun _ => Sum.inl .powOuter)))
  | .emitPad =>
    .pop (kLen cD) (fun s o => (s.1, o.map fun _ => true))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr cD.tm.k₀) (fun _ => cD.inputAlphabet.invFun true)
          (.goto (fun _ => Sum.inl .emitPad)))
        (.push (Sum.inr cD.tm.k₀) (fun _ => cD.inputAlphabet.invFun false)
          (.goto (fun _ => Sum.inl .emitX))))
  | .emitX =>
    .pop (kXRev cD) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr cD.tm.k₀) (fun s => cD.inputAlphabet.invFun (s.2.getD false))
          (.push (Sum.inr cD.tm.k₀) (fun _ => cD.inputAlphabet.invFun true)
            (.goto (fun _ => Sum.inl .emitX))))
        (.goto (fun _ => Sum.inr cD.tm.main)))

private def padAndRun : FinTM2 where
  K := K' cD
  kDecidableEq := @instDecidableEqSum _ _ _ cD.tm.kDecidableEq
  kFin := @instFintypeSum _ _ _ cD.tm.kFin
  k₀ := kInp cD
  k₁ := Sum.inr cD.tm.k₁
  Γ := Γ' cD
  Λ := Λ' p cD
  main := Sum.inl .copyLen
  ΛFin := @instFintypeSum _ _ (instFintypePadLab _) cD.tm.ΛFin
  σ := σ' cD
  initialState := (cD.tm.initialState, none)
  σFin := @instFintypeProd _ _ cD.tm.σFin _
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := Sum.elim (padStmt p cD) (fun l => liftStmt p cD (cD.tm.m l))

/-! ### Helper for constructing configurations during the padding phase -/

private def mkStk (inp xRev : List Bool) (len lenTmp acc tmp : List Unit)
    (out0 : List (cD.tm.Γ cD.tm.k₀)) : ∀ k : K' cD, List (Γ' cD k)
  | Sum.inl ⟨0, _⟩ => inp
  | Sum.inl ⟨1, _⟩ => xRev
  | Sum.inl ⟨2, _⟩ => len
  | Sum.inl ⟨3, _⟩ => lenTmp
  | Sum.inl ⟨4, _⟩ => acc
  | Sum.inl ⟨5, _⟩ => tmp
  | Sum.inr k =>
    @dite (List (cD.tm.Γ k)) (k = cD.tm.k₀) (cD.tm.kDecidableEq k cD.tm.k₀)
      (fun h => by rw [h]; exact out0) (fun _ => [])

private def mkCfg (l : Option (Λ' p cD)) (b : Option Bool)
    (inp xRev : List Bool) (len lenTmp acc tmp : List Unit)
    (out0 : List (cD.tm.Γ cD.tm.k₀)) : (padAndRun p cD).Cfg :=
  ⟨l, (cD.tm.initialState, b), mkStk cD inp xRev len lenTmp acc tmp out0⟩

private lemma step_mkCfg (l : PadLab p.natDegree) (b : Option Bool)
    (inp xRev : List Bool) (len lenTmp acc tmp : List Unit)
    (out0 : List (cD.tm.Γ cD.tm.k₀)) :
    (padAndRun p cD).step (mkCfg p cD (some (Sum.inl l)) b inp xRev len lenTmp acc tmp out0) =
      some (TM2.stepAux (padStmt p cD l) (cD.tm.initialState, b)
        (mkStk cD inp xRev len lenTmp acc tmp out0)) := rfl

private def evals_step {α : Type*} (f : α → Option α) {a b : α} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by simpa [flip] using h⟩, le_refl 1⟩

private def evals_mono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

private lemma update_mkStk_inp (inp inp' xRev : List Bool) (len lenTmp acc tmp : List Unit)
    (out0 : List (cD.tm.Γ cD.tm.k₀)) :
    Function.update (mkStk cD inp xRev len lenTmp acc tmp out0) (kInp cD) inp' =
      mkStk cD inp' xRev len lenTmp acc tmp out0 := by
  funext k
  rcases k with ⟨i, hi⟩ | k
  · interval_cases i <;> rfl
  · rfl

private lemma update_mkStk_xRev (inp xRev xRev' : List Bool) (len lenTmp acc tmp : List Unit)
    (out0 : List (cD.tm.Γ cD.tm.k₀)) :
    Function.update (mkStk cD inp xRev len lenTmp acc tmp out0) (kXRev cD) xRev' =
      mkStk cD inp xRev' len lenTmp acc tmp out0 := by
  funext k
  rcases k with ⟨i, hi⟩ | k
  · interval_cases i <;> rfl
  · rfl

private lemma update_mkStk_len (inp xRev : List Bool) (len len' lenTmp acc tmp : List Unit)
    (out0 : List (cD.tm.Γ cD.tm.k₀)) :
    Function.update (mkStk cD inp xRev len lenTmp acc tmp out0) (kLen cD) len' =
      mkStk cD inp xRev len' lenTmp acc tmp out0 := by
  funext k
  rcases k with ⟨i, hi⟩ | k
  · interval_cases i <;> rfl
  · rfl

private lemma update_mkStk_lenTmp (inp xRev : List Bool) (len lenTmp lenTmp' acc tmp : List Unit)
    (out0 : List (cD.tm.Γ cD.tm.k₀)) :
    Function.update (mkStk cD inp xRev len lenTmp acc tmp out0) (kLenTmp cD) lenTmp' =
      mkStk cD inp xRev len lenTmp' acc tmp out0 := by
  funext k
  rcases k with ⟨i, hi⟩ | k
  · interval_cases i <;> rfl
  · rfl

private lemma update_mkStk_acc (inp xRev : List Bool) (len lenTmp acc acc' tmp : List Unit)
    (out0 : List (cD.tm.Γ cD.tm.k₀)) :
    Function.update (mkStk cD inp xRev len lenTmp acc tmp out0) (kAcc cD) acc' =
      mkStk cD inp xRev len lenTmp acc' tmp out0 := by
  funext k
  rcases k with ⟨i, hi⟩ | k
  · interval_cases i <;> rfl
  · rfl

private lemma update_mkStk_tmp (inp xRev : List Bool) (len lenTmp acc tmp tmp' : List Unit)
    (out0 : List (cD.tm.Γ cD.tm.k₀)) :
    Function.update (mkStk cD inp xRev len lenTmp acc tmp out0) (kTmp cD) tmp' =
      mkStk cD inp xRev len lenTmp acc tmp' out0 := by
  funext k
  rcases k with ⟨i, hi⟩ | k
  · interval_cases i <;> rfl
  · rfl

private lemma update_mkStk_out0 (inp xRev : List Bool) (len lenTmp acc tmp : List Unit)
    (out0 out0' : List (cD.tm.Γ cD.tm.k₀)) :
    Function.update (mkStk cD inp xRev len lenTmp acc tmp out0) (Sum.inr cD.tm.k₀) out0' =
      mkStk cD inp xRev len lenTmp acc tmp out0' := by
  funext k
  rcases k with ⟨i, hi⟩ | k
  · interval_cases i <;> rfl
  · by_cases hk : k = cD.tm.k₀
    · subst hk; simp [mkStk]
    · simp [mkStk, hk]

private lemma initList_eq_mkCfg (x : List Bool) :
    initList (padAndRun p cD) x =
      mkCfg p cD (some (Sum.inl .copyLen)) none x [] [] [] [] [] [] := by
  unfold initList mkCfg padAndRun
  congr 1
  funext k
  rcases k with ⟨i, hi⟩ | k
  · interval_cases i <;> rfl
  · by_cases hk : k = cD.tm.k₀
    · subst hk; simp [mkStk]
    · simp [mkStk, hk]

/-! ### Phase 1: `copyLen` -/

private def run_copyLen (inp xRev : List Bool) (len : List Unit) (b : Option Bool) :
    EvalsToInTime (padAndRun p cD).step
      (mkCfg p cD (some (Sum.inl .copyLen)) b inp xRev len [] [] [] [])
      (some (mkCfg p cD (some (Sum.inl (.addConst ⟨0, Nat.zero_lt_succ _⟩))) none
        [] (inp.reverse ++ xRev) (List.replicate inp.length () ++ len) [] [] [] []))
      (inp.length + 1) := by
  induction inp generalizing xRev len b with
  | nil =>
    apply evals_step
    rw [step_mkCfg]; simp [padStmt, mkCfg, mkStk, update_mkStk_inp]; rfl
  | cons a xs ih =>
    have h1 : (padAndRun p cD).step
        (mkCfg p cD (some (Sum.inl .copyLen)) b (a :: xs) xRev len [] [] [] []) =
        some (mkCfg p cD (some (Sum.inl .copyLen)) (some a) xs (a :: xRev) (() :: len) [] [] [] []) := by
      rw [step_mkCfg]; simp [padStmt, mkCfg, mkStk,
        update_mkStk_inp, update_mkStk_xRev, update_mkStk_len]; rfl
    have hrest := ih (a :: xRev) (() :: len) (some a)
    have htr := EvalsToInTime.trans _ _ _ _ _ _ (evals_step _ h1) hrest
    simpa [List.reverse_cons, List.append_assoc, List.replicate_succ', Nat.add_comm, Nat.add_left_comm] using
      evals_mono htr (by omega)

/-! ### Phase 2: Horner evaluation of `p.eval n` -/

private lemma stepAux_pushUnits_acc (m : ℕ) (q : TM2.Stmt (Γ' cD) (Λ' p cD) (σ' cD))
    (v : σ' cD) (inp xRev : List Bool) (len lenTmp acc tmp : List Unit)
    (out0 : List (cD.tm.Γ cD.tm.k₀)) :
    TM2.stepAux (pushUnits (kAcc cD) rfl m q) v
        (mkStk cD inp xRev len lenTmp acc tmp out0) =
      TM2.stepAux q v
        (mkStk cD inp xRev len lenTmp (List.replicate m () ++ acc) tmp out0) := by
  induction m generalizing acc with
  | zero => simp [pushUnits]
  | succ m ih =>
    simp only [pushUnits, TM2.stepAux, mkStk, update_mkStk_acc]
    rw [ih (() :: acc)]
    simp [List.replicate_succ', List.append_assoc]

private def run_mulRestoreLen (j : Fin p.natDegree) (xRev : List Bool)
    (len lenTmp acc tmp : List Unit) (b : Option Bool) :
    EvalsToInTime (padAndRun p cD).step
      (mkCfg p cD (some (Sum.inl (.mulRestoreLen j))) b [] xRev len lenTmp acc tmp [])
      (some (mkCfg p cD (some (Sum.inl (.mulOuter j))) none [] xRev
        (List.replicate lenTmp.length () ++ len) [] acc tmp []))
      (lenTmp.length + 1) := by
  induction lenTmp generalizing len b with
  | nil =>
    apply evals_step
    rw [step_mkCfg]; simp [padStmt, mkCfg, mkStk, update_mkStk_lenTmp]; rfl
  | cons u us ih =>
    have h1 : (padAndRun p cD).step
        (mkCfg p cD (some (Sum.inl (.mulRestoreLen j))) b [] xRev len (u :: us) acc tmp []) =
        some (mkCfg p cD (some (Sum.inl (.mulRestoreLen j))) (some true) [] xRev (() :: len) us acc tmp []) := by
      rw [step_mkCfg]; simp [padStmt, mkCfg, mkStk, update_mkStk_lenTmp, update_mkStk_len]; rfl
    have htr := EvalsToInTime.trans _ _ _ _ _ _ (evals_step _ h1) (ih (() :: len) (some true))
    simpa [List.replicate_succ', List.append_assoc, Nat.add_comm, Nat.add_left_comm] using
      evals_mono htr (by omega)

private def run_mulInner (j : Fin p.natDegree) (xRev : List Bool)
    (len lenTmp acc tmp : List Unit) (b : Option Bool) :
    EvalsToInTime (padAndRun p cD).step
      (mkCfg p cD (some (Sum.inl (.mulInner j))) b [] xRev len lenTmp acc tmp [])
      (some (mkCfg p cD (some (Sum.inl (.mulRestoreLen j))) none [] xRev []
        (List.replicate len.length () ++ lenTmp) acc (List.replicate len.length () ++ tmp) []))
      (len.length + 1) := by
  induction len generalizing lenTmp tmp b with
  | nil =>
    apply evals_step
    rw [step_mkCfg]; simp [padStmt, mkCfg, mkStk, update_mkStk_len]; rfl
  | cons u us ih =>
    have h1 : (padAndRun p cD).step
        (mkCfg p cD (some (Sum.inl (.mulInner j))) b [] xRev (u :: us) lenTmp acc tmp []) =
        some (mkCfg p cD (some (Sum.inl (.mulInner j))) (some true) [] xRev us (() :: lenTmp) acc (() :: tmp) []) := by
      rw [step_mkCfg]; simp [padStmt, mkCfg, mkStk, update_mkStk_len, update_mkStk_tmp, update_mkStk_lenTmp]; rfl
    have htr := EvalsToInTime.trans _ _ _ _ _ _ (evals_step _ h1) (ih (() :: lenTmp) (() :: tmp) (some true))
    simpa [List.replicate_succ', List.append_assoc, Nat.add_comm, Nat.add_left_comm] using
      evals_mono htr (by omega)

private def run_mulRestoreAcc (j : Fin p.natDegree) (xRev : List Bool)
    (len acc tmp : List Unit) (b : Option Bool) :
    EvalsToInTime (padAndRun p cD).step
      (mkCfg p cD (some (Sum.inl (.mulRestoreAcc j))) b [] xRev len [] acc tmp [])
      (some (mkCfg p cD (some (Sum.inl (.addConst j.succ))) none [] xRev len []
        (List.replicate tmp.length () ++ acc) [] []))
      (tmp.length + 1) := by
  induction tmp generalizing acc b with
  | nil =>
    apply evals_step
    rw [step_mkCfg]; simp [padStmt, mkCfg, mkStk, update_mkStk_tmp]; rfl
  | cons u us ih =>
    have h1 : (padAndRun p cD).step
        (mkCfg p cD (some (Sum.inl (.mulRestoreAcc j))) b [] xRev len [] acc (u :: us) []) =
        some (mkCfg p cD (some (Sum.inl (.mulRestoreAcc j))) (some true) [] xRev len [] (() :: acc) us []) := by
      rw [step_mkCfg]; simp [padStmt, mkCfg, mkStk, update_mkStk_tmp, update_mkStk_acc]; rfl
    have htr := EvalsToInTime.trans _ _ _ _ _ _ (evals_step _ h1) (ih (() :: acc) (some true))
    simpa [List.replicate_succ', List.append_assoc, Nat.add_comm, Nat.add_left_comm] using
      evals_mono htr (by omega)

private def run_mulOuter (j : Fin p.natDegree) (xRev : List Bool)
    (n a t : ℕ) (b : Option Bool) :
    EvalsToInTime (padAndRun p cD).step
      (mkCfg p cD (some (Sum.inl (.mulOuter j))) b [] xRev
        (List.replicate n ()) [] (List.replicate a ()) (List.replicate t ()) [])
      (some (mkCfg p cD (some (Sum.inl (.addConst j.succ))) none [] xRev
        (List.replicate n ()) [] (List.replicate (a * n + t) ()) [] []))
      (a * (2 * n + 3) + (a * n + t) + 2) := by
  induction a generalizing t b with
  | zero =>
    have h1 : (padAndRun p cD).step
        (mkCfg p cD (some (Sum.inl (.mulOuter j))) b [] xRev
          (List.replicate n ()) [] [] (List.replicate t ()) []) =
        some (mkCfg p cD (some (Sum.inl (.mulRestoreAcc j))) none [] xRev
          (List.replicate n ()) [] [] (List.replicate t ()) []) := by
      rw [step_mkCfg]; simp [padStmt, mkCfg, mkStk, update_mkStk_acc]; rfl
    have h2 := run_mulRestoreAcc p cD j xRev (List.replicate n ()) [] (List.replicate t ()) none
    have htr := EvalsToInTime.trans _ _ _ _ _ _ (evals_step _ h1) h2
    simpa [List.length_replicate] using evals_mono htr (by simp [List.length_replicate])
  | succ a ih =>
    have h1 : (padAndRun p cD).step
        (mkCfg p cD (some (Sum.inl (.mulOuter j))) b [] xRev
          (List.replicate n ()) [] (() :: List.replicate a ()) (List.replicate t ()) []) =
        some (mkCfg p cD (some (Sum.inl (.mulInner j))) (some true) [] xRev
          (List.replicate n ()) [] (List.replicate a ()) (List.replicate t ()) []) := by
      rw [step_mkCfg]; simp [padStmt, mkCfg, mkStk, update_mkStk_acc]; rfl
    have h2 := run_mulInner p cD j xRev (List.replicate n ()) [] (List.replicate a ()) (List.replicate t ()) (some true)
    have h3 := run_mulRestoreLen p cD j xRev [] (List.replicate n ()) (List.replicate a ())
      (List.replicate (n + t) ()) none
    have h4 := ih (n + t) none
    simp only [List.length_replicate, List.append_nil, ← List.replicate_add] at h2 h3
    have h12 := EvalsToInTime.trans _ _ _ _ _ _ (evals_step _ h1) h2
    have h123 := EvalsToInTime.trans _ _ _ _ _ _ h12 h3
    have h1234 := EvalsToInTime.trans _ _ _ _ _ _ h123 h4
    have hmul : a * n + (n + t) = (a + 1) * n + t := by ring
    rw [hmul] at h1234
    exact evals_mono h1234 (by nlinarith)

private def hornerVal (p : Polynomial ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => hornerVal p n j * n + p.coeff (p.natDegree - j)

private lemma hornerVal_eq_sum (p : Polynomial ℕ) (n k : ℕ) (hk : k ≤ p.natDegree + 1) :
    hornerVal p n k = ∑ i ∈ Finset.range k, p.coeff (p.natDegree - i) * n ^ (k - 1 - i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [hornerVal, ih (by omega), Finset.sum_range_succ, Finset.sum_mul]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [mul_assoc, ← pow_succ]
    congr 2
    omega

private lemma hornerVal_full (p : Polynomial ℕ) (n : ℕ) :
    hornerVal p n (p.natDegree + 1) = p.eval n := by
  rw [hornerVal_eq_sum p n (p.natDegree + 1) le_rfl, Polynomial.eval_eq_sum_range]
  refine Finset.sum_bij (fun i _ => p.natDegree - i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
  · intro b hb; rw [Finset.mem_range] at hb; exact ⟨p.natDegree - b, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi; rfl

private lemma hornerVal_le_eval_succ (p : Polynomial ℕ) (n k : ℕ) (hk : k ≤ p.natDegree + 1) :
    hornerVal p n k ≤ p.eval (n + 1) := by
  rw [hornerVal_eq_sum p n k hk, Polynomial.eval_eq_sum_range]
  calc ∑ i ∈ Finset.range k, p.coeff (p.natDegree - i) * n ^ (k - 1 - i)
      ≤ ∑ i ∈ Finset.range k, p.coeff (p.natDegree - i) * (n + 1) ^ (p.natDegree - i) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        apply Nat.mul_le_mul_left
        calc n ^ (k - 1 - i) ≤ (n + 1) ^ (k - 1 - i) := Nat.pow_le_pow_left (Nat.le_succ n) _
          _ ≤ (n + 1) ^ (p.natDegree - i) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff (p.natDegree - i) * (n + 1) ^ (p.natDegree - i) := by
        exact Finset.sum_le_sum_of_subset (Finset.range_mono hk)
    _ = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (n + 1) ^ i := by
        refine Finset.sum_bij (fun i _ => p.natDegree - i) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
        · intro b hb; rw [Finset.mem_range] at hb; exact ⟨p.natDegree - b, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i _; rfl

private def run_horner_from (xRev : List Bool) (n : ℕ) (j : ℕ) (hj : j ≤ p.natDegree) :
    EvalsToInTime (padAndRun p cD).step
      (mkCfg p cD (some (Sum.inl (.addConst ⟨j, by omega⟩))) none [] xRev
        (List.replicate n ()) [] (List.replicate (hornerVal p n j * n) ()) [] [])
      (some (mkCfg p cD (some (Sum.inl .clearLen)) none [] xRev
        (List.replicate n ()) [] (List.replicate (p.eval n) ()) [] []))
      ((p.natDegree + 1 - j) * (p.eval (n + 1) * (3 * n + 3) + 3)) := by
  induction hj' : p.natDegree - j generalizing j with
  | zero =>
    have hjd : j = p.natDegree := by omega
    subst hjd
    have h1 : (padAndRun p cD).step
        (mkCfg p cD (some (Sum.inl (.addConst ⟨p.natDegree, by omega⟩))) none [] xRev
          (List.replicate n ()) [] (List.replicate (hornerVal p n p.natDegree * n) ()) [] []) =
        some (mkCfg p cD (some (Sum.inl .clearLen)) none [] xRev
          (List.replicate n ()) [] (List.replicate (p.eval n) ()) [] []) := by
      rw [step_mkCfg]; simp only [padStmt, mkCfg, lt_irrefl, ↓reduceDIte]
      rw [stepAux_pushUnits_acc]
      simp only [TM2.stepAux, ← List.replicate_add]
      congr 1
      have : p.coeff (p.natDegree - p.natDegree) + hornerVal p n p.natDegree * n = p.eval n := by
        rw [← hornerVal_full p n, hornerVal, add_comm]
      rw [this]; rfl
    exact evals_mono (evals_step _ h1) (by simp only [Nat.add_sub_cancel_left, one_mul]; omega)
  | succ r ih =>
    have hlt : j < p.natDegree := by omega
    have hstep1 : (padAndRun p cD).step
        (mkCfg p cD (some (Sum.inl (.addConst ⟨j, by omega⟩))) none [] xRev
          (List.replicate n ()) [] (List.replicate (hornerVal p n j * n) ()) [] []) =
        some (mkCfg p cD (some (Sum.inl (.mulOuter ⟨j, hlt⟩))) none [] xRev
          (List.replicate n ()) [] (List.replicate (hornerVal p n (j + 1)) ()) [] []) := by
      rw [step_mkCfg]; simp only [padStmt, mkCfg, hlt, ↓reduceDIte]
      rw [stepAux_pushUnits_acc]
      simp only [TM2.stepAux, ← List.replicate_add, hornerVal, add_comm]
      rfl
    have hmul := run_mulOuter p cD ⟨j, hlt⟩ xRev n (hornerVal p n (j + 1)) 0 none
    simp only [Nat.add_zero] at hmul
    have hrest := ih (j + 1) (by omega) (by omega)
    have h12 := EvalsToInTime.trans _ _ _ _ _ _ (evals_step _ hstep1) hmul
    have h123 := EvalsToInTime.trans _ _ _ _ _ _ h12 hrest
    have hle : hornerVal p n (j + 1) ≤ p.eval (n + 1) := hornerVal_le_eval_succ p n (j + 1) (by omega)
    have hbound :
        (p.natDegree + 1 - (j + 1)) * (p.eval (n + 1) * (3 * n + 3) + 3) +
          (hornerVal p n (j + 1) * (2 * n + 3) + hornerVal p n (j + 1) * n + 2 + 1) ≤
        (p.natDegree + 1 - j) * (p.eval (n + 1) * (3 * n + 3) + 3) := by
      have h1 : p.natDegree + 1 - j = (p.natDegree + 1 - (j + 1)) + 1 := by omega
      rw [h1, add_mul, one_mul]
      nlinarith
    exact evals_mono h123 hbound

/-! ### Phase 3: `clearLen` and `pow2` -/

private def run_clearLen (xRev : List Bool) (len acc : List Unit) (b : Option Bool) :
    EvalsToInTime (padAndRun p cD).step
      (mkCfg p cD (some (Sum.inl .clearLen)) b [] xRev len [] acc [] [])
      (some (mkCfg p cD (some (Sum.inl .powOuter)) none [] xRev [()] [] acc [] []))
      (len.length + 1) := by
  induction len generalizing b with
  | nil =>
    apply evals_step
    rw [step_mkCfg]; simp [padStmt, mkCfg, mkStk, update_mkStk_len]; rfl
  | cons u us ih =>
    have h1 : (padAndRun p cD).step
        (mkCfg p cD (some (Sum.inl .clearLen)) b [] xRev (u :: us) [] acc [] []) =
        some (mkCfg p cD (some (Sum.inl .clearLen)) (some true) [] xRev us [] acc [] []) := by
      rw [step_mkCfg]; simp [padStmt, mkCfg, mkStk, update_mkStk_len]; rfl
    have htr := EvalsToInTime.trans _ _ _ _ _ _ (evals_step _ h1) (ih (some true))
    exact evals_mono htr (by simp)

private def run_powDouble (xRev : List Bool) (len lenTmp acc : List Unit) (b : Option Bool) :
    EvalsToInTime (padAndRun p cD).step
      (mkCfg p cD (some (Sum.inl .powDouble)) b [] xRev len lenTmp acc [] [])
      (some (mkCfg p cD (some (Sum.inl .powRestore)) none [] xRev []
        (List.replicate (2 * len.length) () ++ lenTmp) acc [] []))
      (len.length + 1) := by
  induction len generalizing lenTmp b with
  | nil =>
    apply evals_step
    rw [step_mkCfg]; simp [padStmt, mkCfg, mkStk, update_mkStk_len]; rfl
  | cons u us ih =>
    have h1 : (padAndRun p cD).step
        (mkCfg p cD (some (Sum.inl .powDouble)) b [] xRev (u :: us) lenTmp acc [] []) =
        some (mkCfg p cD (some (Sum.inl .powDouble)) (some true) [] xRev us (() :: () :: lenTmp) acc [] []) := by
      rw [step_mkCfg]; simp [padStmt, mkCfg, mkStk, update_mkStk_len, update_mkStk_lenTmp]; rfl
    have htr := EvalsToInTime.trans _ _ _ _ _ _ (evals_step _ h1) (ih (() :: () :: lenTmp) (some true))
    have hrep : List.replicate (2 * us.length) () ++ () :: () :: lenTmp =
        List.replicate (2 * (us.length + 1)) () ++ lenTmp := by
      rw [show 2 * (us.length + 1) = 2 * us.length + 2 by omega, List.replicate_add]
      simp [List.append_assoc]
    rw [hrep] at htr
    exact evals_mono htr (by simp)

private def run_powRestore (xRev : List Bool) (len lenTmp acc : List Unit) (b : Option Bool) :
    EvalsToInTime (padAndRun p cD).step
      (mkCfg p cD (some (Sum.inl .powRestore)) b [] xRev len lenTmp acc [] [])
      (some (mkCfg p cD (some (Sum.inl .powOuter)) none [] xRev
        (List.replicate lenTmp.length () ++ len) [] acc [] []))
      (lenTmp.length + 1) := by
  induction lenTmp generalizing len b with
  | nil =>
    apply evals_step
    rw [step_mkCfg]; simp [padStmt, mkCfg, mkStk, update_mkStk_lenTmp]; rfl
  | cons u us ih =>
    have h1 : (padAndRun p cD).step
        (mkCfg p cD (some (Sum.inl .powRestore)) b [] xRev len (u :: us) acc [] []) =
        some (mkCfg p cD (some (Sum.inl .powRestore)) (some true) [] xRev (() :: len) us acc [] []) := by
      rw [step_mkCfg]; simp [padStmt, mkCfg, mkStk, update_mkStk_lenTmp, update_mkStk_len]; rfl
    have htr := EvalsToInTime.trans _ _ _ _ _ _ (evals_step _ h1) (ih (() :: len) (some true))
    simpa [List.replicate_succ', List.append_assoc, Nat.add_comm, Nat.add_left_comm] using
      evals_mono htr (by omega)

private def run_powOuter (xRev : List Bool) (k j : ℕ) (b : Option Bool) :
    EvalsToInTime (padAndRun p cD).step
      (mkCfg p cD (some (Sum.inl .powOuter)) b [] xRev
        (List.replicate (2 ^ j) ()) [] (List.replicate k ()) [] [])
      (some (mkCfg p cD (some (Sum.inl .emitPad)) none [] xRev
        (List.replicate (2 ^ (j + k)) ()) [] [] [] []))
      (6 * (2 ^ (j + k) - 2 ^ j) + 1) := by
  induction k generalizing j b with
  | zero =>
    have h1 : (padAndRun p cD).step
        (mkCfg p cD (some (Sum.inl .powOuter)) b [] xRev
          (List.replicate (2 ^ j) ()) [] [] [] []) =
        some (mkCfg p cD (some (Sum.inl .emitPad)) none [] xRev
          (List.replicate (2 ^ j) ()) [] [] [] []) := by
      rw [step_mkCfg]; simp [padStmt, mkCfg, mkStk, update_mkStk_acc]; rfl
    simpa using evals_step _ h1
  | succ k ih =>
    have h1 : (padAndRun p cD).step
        (mkCfg p cD (some (Sum.inl .powOuter)) b [] xRev
          (List.replicate (2 ^ j) ()) [] (() :: List.replicate k ()) [] []) =
        some (mkCfg p cD (some (Sum.inl .powDouble)) (some true) [] xRev
          (List.replicate (2 ^ j) ()) [] (List.replicate k ()) [] []) := by
      rw [step_mkCfg]; simp [padStmt, mkCfg, mkStk, update_mkStk_acc]; rfl
    have h2 := run_powDouble p cD xRev (List.replicate (2 ^ j) ()) [] (List.replicate k ()) (some true)
    have h3 := run_powRestore p cD xRev [] (List.replicate (2 * 2 ^ j) ()) (List.replicate k ()) none
    simp only [List.length_replicate, List.append_nil] at h2 h3
    have h2p : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ, mul_comm]
    rw [h2p] at h2 h3
    have h4 := ih (j + 1) none
    have h12 := EvalsToInTime.trans _ _ _ _ _ _ (evals_step _ h1) h2
    have h123 := EvalsToInTime.trans _ _ _ _ _ _ h12 h3
    have h1234 := EvalsToInTime.trans _ _ _ _ _ _ h123 h4
    have hjk : j + 1 + k = j + (k + 1) := by omega
    rw [hjk] at h1234
    have hpow1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
    have hpow2 : 2 ^ (j + 1) ≤ 2 ^ (j + (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow3 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
    exact evals_mono h1234 (by omega)

/-! ### Phase 4: `emitPad` and `emitX` -/

private def encodeBitsBody : List Bool → List Bool
  | [] => []
  | b :: l => true :: b :: encodeBitsBody l

private lemma encodeBitsWithEnd_eq_body (x : List Bool) :
    encodeBitsWithEnd x = encodeBitsBody x ++ [false] := by
  induction x with
  | nil => rfl
  | cons a xs ih => simp [encodeBitsWithEnd, encodeBitsBody, ih]

private lemma encodeBitsBody_append (x y : List Bool) :
    encodeBitsBody (x ++ y) = encodeBitsBody x ++ encodeBitsBody y := by
  induction x with
  | nil => rfl
  | cons a xs ih => simp [encodeBitsBody, ih]

private def run_emitPad (xRev : List Bool) (len : List Unit)
    (out0 : List (cD.tm.Γ cD.tm.k₀)) (b : Option Bool) :
    EvalsToInTime (padAndRun p cD).step
      (mkCfg p cD (some (Sum.inl .emitPad)) b [] xRev len [] [] [] out0)
      (some (mkCfg p cD (some (Sum.inl .emitX)) none [] xRev [] [] [] []
        (cD.inputAlphabet.invFun false ::
          List.replicate len.length (cD.inputAlphabet.invFun true) ++ out0)))
      (len.length + 1) := by
  induction len generalizing out0 b with
  | nil =>
    apply evals_step
    rw [step_mkCfg]; simp [padStmt, mkCfg, mkStk, update_mkStk_len, update_mkStk_out0]; rfl
  | cons u us ih =>
    have h1 : (padAndRun p cD).step
        (mkCfg p cD (some (Sum.inl .emitPad)) b [] xRev (u :: us) [] [] [] out0) =
        some (mkCfg p cD (some (Sum.inl .emitPad)) (some true) [] xRev us [] [] []
          (cD.inputAlphabet.invFun true :: out0)) := by
      rw [step_mkCfg]; simp [padStmt, mkCfg, mkStk, update_mkStk_len, update_mkStk_out0]; rfl
    have htr := EvalsToInTime.trans _ _ _ _ _ _ (evals_step _ h1)
      (ih (cD.inputAlphabet.invFun true :: out0) (some true))
    simpa [List.replicate_succ', List.append_assoc, Nat.add_comm, Nat.add_left_comm] using
      evals_mono htr (by omega)

private def run_emitX (xRev : List Bool) (out0 : List (cD.tm.Γ cD.tm.k₀)) (b : Option Bool) :
    EvalsToInTime (padAndRun p cD).step
      (mkCfg p cD (some (Sum.inl .emitX)) b [] xRev [] [] [] [] out0)
      (some (mkCfg p cD (some (Sum.inr cD.tm.main)) none [] [] [] [] [] []
        (List.map cD.inputAlphabet.invFun (encodeBitsBody xRev.reverse) ++ out0)))
      (xRev.length + 1) := by
  induction xRev generalizing out0 b with
  | nil =>
    apply evals_step
    rw [step_mkCfg]; simp [padStmt, mkCfg, mkStk, update_mkStk_xRev, encodeBitsBody]; rfl
  | cons a xs ih =>
    have h1 : (padAndRun p cD).step
        (mkCfg p cD (some (Sum.inl .emitX)) b [] (a :: xs) [] [] [] [] out0) =
        some (mkCfg p cD (some (Sum.inl .emitX)) (some a) [] xs [] [] [] []
          (cD.inputAlphabet.invFun true :: cD.inputAlphabet.invFun a :: out0)) := by
      rw [step_mkCfg]; simp [padStmt, mkCfg, mkStk, update_mkStk_xRev, update_mkStk_out0]; rfl
    have htr := EvalsToInTime.trans _ _ _ _ _ _ (evals_step _ h1)
      (ih (cD.inputAlphabet.invFun true :: cD.inputAlphabet.invFun a :: out0) (some a))
    have hbody : List.map cD.inputAlphabet.invFun (encodeBitsBody (a :: xs).reverse) ++ out0 =
        List.map cD.inputAlphabet.invFun (encodeBitsBody xs.reverse) ++
          (cD.inputAlphabet.invFun true :: cD.inputAlphabet.invFun a :: out0) := by
      simp [List.reverse_cons, encodeBitsBody_append, encodeBitsBody, List.append_assoc]
    rw [hbody]
    exact evals_mono htr (by simp)

/-! ### Phase 5: Lifting `cD.tm` into `padAndRun` -/

private def liftStk (S : ∀ k : cD.tm.K, List (cD.tm.Γ k)) : ∀ k : K' cD, List (Γ' cD k)
  | Sum.inl ⟨0, _⟩ => []
  | Sum.inl ⟨1, _⟩ => []
  | Sum.inl ⟨2, _⟩ => []
  | Sum.inl ⟨3, _⟩ => []
  | Sum.inl ⟨4, _⟩ => []
  | Sum.inl ⟨5, _⟩ => []
  | Sum.inr k => S k

private def liftCfg (c : cD.tm.Cfg) : (padAndRun p cD).Cfg :=
  ⟨c.l.map Sum.inr, (c.var, none), liftStk cD c.stk⟩

private lemma update_liftStk (S : ∀ k : cD.tm.K, List (cD.tm.Γ k)) (k : cD.tm.K)
    (v : List (cD.tm.Γ k)) :
    Function.update (liftStk cD S) (Sum.inr k) v = liftStk cD (Function.update S k v) := by
  funext k'
  rcases k' with ⟨i, hi⟩ | k'
  · interval_cases i <;> rfl
  · by_cases hk : k' = k
    · subst hk
      change (if h : Sum.inr k' = Sum.inr k' then _ else _) = _
      simp [liftStk]
    · have hne : (Sum.inr k' : K' cD) ≠ Sum.inr k := fun h => hk (Sum.inr.inj h)
      rw [Function.update_of_ne hne]
      simp [liftStk, Function.update_of_ne hk]

private lemma stepAux_liftStmt (q : TM2.Stmt cD.tm.Γ cD.tm.Λ cD.tm.σ)
    (v : cD.tm.σ) (S : ∀ k : cD.tm.K, List (cD.tm.Γ k)) :
    TM2.stepAux (liftStmt p cD q) (v, none) (liftStk cD S) =
      liftCfg p cD (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux, liftStk]
    rw [update_liftStk]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux, liftStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, liftStk]
    rw [update_liftStk]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f =>
    rfl
  | halt =>
    rfl

private lemma step_liftCfg (c : cD.tm.Cfg) :
    (padAndRun p cD).step (liftCfg p cD c) = (cD.tm.step c).map (liftCfg p cD) := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => rfl
  | some l =>
    simp only [FinTM2.step, liftCfg, Option.map_some, TM2.step, padAndRun, Sum.elim_inr]
    exact congrArg some (stepAux_liftStmt p cD (cD.tm.m l) v S)

private def evals_liftCfg {c₁ c₂ : cD.tm.Cfg} {m : ℕ}
    (h : EvalsToInTime cD.tm.step c₁ (some c₂) m) :
    EvalsToInTime (padAndRun p cD).step (liftCfg p cD c₁) (some (liftCfg p cD c₂)) m := by
  rcases h with ⟨⟨steps, hev⟩, hle⟩
  refine ⟨⟨steps, ?_⟩, hle⟩
  have hiter : ∀ k (o : Option cD.tm.Cfg),
      (flip bind (padAndRun p cD).step)^[k] (o.map (liftCfg p cD)) =
        ((flip bind cD.tm.step)^[k] o).map (liftCfg p cD) := by
    intro k
    induction k with
    | zero => intro o; rfl
    | succ k ih =>
      intro o
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      cases h' : (flip bind cD.tm.step)^[k] o with
      | none => rfl
      | some c =>
        simp only [Option.map_some, flip, Option.bind_eq_bind, Option.bind_some]
        exact step_liftCfg p cD c
  have hst := hiter steps (some c₁)
  rw [hev] at hst
  exact hst

private lemma mkCfg_eq_lift_initList (out0 : List (cD.tm.Γ cD.tm.k₀)) :
    mkCfg p cD (some (Sum.inr cD.tm.main)) none [] [] [] [] [] [] out0 =
      liftCfg p cD (initList cD.tm out0) := by
  unfold mkCfg liftCfg initList
  congr 1

private lemma liftCfg_haltList (out1 : List (cD.tm.Γ cD.tm.k₁)) :
    liftCfg p cD (haltList cD.tm out1) = haltList (padAndRun p cD) out1 := by
  unfold liftCfg haltList padAndRun
  congr 1
  funext k
  rcases k with ⟨i, hi⟩ | k
  · interval_cases i <;> rfl
  · by_cases hk : k = cD.tm.k₁
    · subst hk; simp [liftStk]
    · simp [liftStk, hk]

/-! ### Putting all phases together and bounding the time -/

private def padTime (n : ℕ) : ℕ :=
  (n + 1) +
  (p.natDegree + 1) * (p.eval (n + 1) * (3 * n + 3) + 3) +
  (n + 1) +
  (6 * (2 ^ (p.eval n) - 1) + 1) +
  (2 ^ (p.eval n) + 1) +
  (n + 1) +
  cD.time.eval (2 * n + 1 + 2 ^ (p.eval n))

private lemma length_encodeBitsWithEnd (x : List Bool) :
    (encodeBitsWithEnd x).length = 2 * x.length + 1 := by
  induction x with
  | nil => rfl
  | cons a xs ih => simp [encodeBitsWithEnd, ih]; omega

private def run_all (x : List Bool) :
    TM2OutputsInTime (padAndRun p cD) x
      (some (List.map cD.outputAlphabet.invFun
        (encodeBool (D (encodeBitsWithEnd x ++ List.replicate (2 ^ p.eval x.length) true)))))
      (padTime p cD x.length) := by
  unfold TM2OutputsInTime
  rw [initList_eq_mkCfg]
  let n := x.length
  have h1 := run_copyLen p cD x [] [] none
  simp only [List.append_nil] at h1
  have h2 := run_horner_from p cD x.reverse n 0 (Nat.zero_le _)
  simp only [hornerVal, zero_mul, Nat.sub_zero, List.replicate_zero] at h2
  have h3 := run_clearLen p cD x.reverse (List.replicate n ()) (List.replicate (p.eval n) ()) none
  simp only [List.length_replicate] at h3
  have h4 := run_powOuter p cD x.reverse (p.eval n) 0 none
  simp only [pow_zero, zero_add] at h4
  have h5 := run_emitPad p cD x.reverse (List.replicate (2 ^ p.eval n) ()) [] none
  simp only [List.length_replicate, List.append_nil] at h5
  have h6 := run_emitX p cD x.reverse
    (cD.inputAlphabet.invFun false :: List.replicate (2 ^ p.eval n) (cD.inputAlphabet.invFun true)) none
  simp only [List.length_reverse, List.reverse_reverse] at h6
  have hout :
      List.map cD.inputAlphabet.invFun (encodeBitsBody x) ++
        (cD.inputAlphabet.invFun false :: List.replicate (2 ^ p.eval n) (cD.inputAlphabet.invFun true)) =
      List.map cD.inputAlphabet.invFun (encodeBitsWithEnd x ++ List.replicate (2 ^ p.eval n) true) := by
    simp [encodeBitsWithEnd_eq_body, List.map_replicate]
  rw [hout, mkCfg_eq_lift_initList] at h6
  let y : List Bool := encodeBitsWithEnd x ++ List.replicate (2 ^ p.eval n) true
  have hy_len : y.length = 2 * n + 1 + 2 ^ p.eval n := by
    simp [y, length_encodeBitsWithEnd, n]
  have hD := evals_liftCfg p cD (cD.outputsFun y)
  simp only [id_eq, hy_len, liftCfg_haltList] at hD
  have h12 := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
  have h123 := EvalsToInTime.trans _ _ _ _ _ _ h12 h3
  have h1234 := EvalsToInTime.trans _ _ _ _ _ _ h123 h4
  have h12345 := EvalsToInTime.trans _ _ _ _ _ _ h1234 h5
  have h123456 := EvalsToInTime.trans _ _ _ _ _ _ h12345 h6
  have h1234567 := EvalsToInTime.trans _ _ _ _ _ _ h123456 hD
  exact evals_mono h1234567 (by dsimp only [padTime, n]; omega)

/-! ### Exponential polynomial upper bound on `padTime` -/

private lemma nat_le_two_pow (k : ℕ) : k ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    rw [pow_succ]
    omega

private lemma eval_le_sum_mul_pow (r : Polynomial ℕ) (m : ℕ) :
    r.eval m ≤ (∑ i ∈ Finset.range (r.natDegree + 1), r.coeff i) * (m + 1) ^ r.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mem_range] at hi
  apply Nat.mul_le_mul_left
  calc m ^ i ≤ (m + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ m) i
    _ ≤ (m + 1) ^ r.natDegree := Nat.pow_le_pow_right (by omega) (by omega)

private lemma exists_poly_exp_bound :
    ∃ q : Polynomial ℕ, ∀ n : ℕ, padTime p cD n ≤ 2 ^ q.eval n := by
  let S_p := ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i
  let S_D := ∑ i ∈ Finset.range (cD.time.natDegree + 1), cD.time.coeff i
  let d_p := p.natDegree
  let d_D := cD.time.natDegree
  -- Bound the non-cD part by 2 ^ (A1 * n + B1 + p.eval n)
  -- and the cD part by 2 ^ (d_D * p.eval n + d_D * n + S_D + 3 * d_D)
  let A : ℕ := max 1 d_D
  let B : ℕ := 3 * d_p + d_D + 6
  let C : ℕ := S_p + S_D + 3 * d_p + 3 * d_D + 12
  refine ⟨Polynomial.C A * p + Polynomial.C B * Polynomial.X + Polynomial.C C, fun n => ?_⟩
  have hq : (Polynomial.C A * p + Polynomial.C B * Polynomial.X + Polynomial.C C).eval n =
      A * p.eval n + B * n + C := by
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  rw [hq]
  -- Bound 1: p.eval (n + 1) ≤ S_p * (n + 2) ^ d_p ≤ 2 ^ (S_p + d_p * (n + 2))
  have hp_succ : p.eval (n + 1) ≤ 2 ^ (S_p + d_p * (n + 2)) := by
    calc p.eval (n + 1)
        ≤ S_p * (n + 2) ^ d_p := eval_le_sum_mul_pow p (n + 1)
      _ ≤ 2 ^ S_p * (2 ^ (n + 2)) ^ d_p :=
          Nat.mul_le_mul (nat_le_two_pow S_p) (Nat.pow_le_pow_left (nat_le_two_pow (n + 2)) d_p)
      _ = 2 ^ (S_p + d_p * (n + 2)) := by rw [← pow_mul, ← pow_add, mul_comm (n + 2) d_p]
  -- Bound 2: Horner term ≤ 2 ^ (S_p + (d_p + 1) + d_p * (n + 2) + (3 * n + 6))
  have hhorner : (d_p + 1) * (p.eval (n + 1) * (3 * n + 3) + 3) ≤
      2 ^ (S_p + 3 * d_p + (d_p + 3) * n + 7) := by
    have h3 : 3 * n + 3 ≤ 2 ^ (3 * n + 3) := nat_le_two_pow (3 * n + 3)
    have hd : d_p + 1 ≤ 2 ^ (d_p + 1) := nat_le_two_pow (d_p + 1)
    have hinner : p.eval (n + 1) * (3 * n + 3) + 3 ≤
        2 ^ (S_p + d_p * (n + 2) + 3 * n + 5) := by
      have hmul : p.eval (n + 1) * (3 * n + 3) ≤ 2 ^ (S_p + d_p * (n + 2) + (3 * n + 3)) := by
        rw [pow_add]
        exact Nat.mul_le_mul hp_succ h3
      have h3le : 3 ≤ 2 ^ (S_p + d_p * (n + 2) + (3 * n + 3) + 1) := by
        calc 3 ≤ 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (S_p + d_p * (n + 2) + (3 * n + 3) + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hstep : 2 ^ (S_p + d_p * (n + 2) + (3 * n + 3)) + 3 ≤
          2 ^ (S_p + d_p * (n + 2) + 3 * n + 5) := by
        have h1 : 2 ^ (S_p + d_p * (n + 2) + (3 * n + 3)) ≤
            2 ^ (S_p + d_p * (n + 2) + (3 * n + 3) + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ (S_p + d_p * (n + 2) + 3 * n + 5) =
            2 ^ (S_p + d_p * (n + 2) + (3 * n + 3) + 1) +
            2 ^ (S_p + d_p * (n + 2) + (3 * n + 3) + 1) := by
          rw [← two_mul, ← pow_succ']
          exact congrArg (2 ^ ·) (by omega)
        omega
      omega
    calc (d_p + 1) * (p.eval (n + 1) * (3 * n + 3) + 3)
        ≤ 2 ^ (d_p + 1) * 2 ^ (S_p + d_p * (n + 2) + 3 * n + 5) := Nat.mul_le_mul hd hinner
      _ = 2 ^ (d_p + 1 + (S_p + d_p * (n + 2) + 3 * n + 5)) := by rw [← pow_add]
      _ ≤ 2 ^ (S_p + 3 * d_p + (d_p + 3) * n + 7) := by
          apply Nat.pow_le_pow_right (by omega)
          nlinarith
  -- Bound 3: cD.time.eval (2 * n + 1 + 2 ^ p.eval n)
  have hcD : cD.time.eval (2 * n + 1 + 2 ^ p.eval n) ≤
      2 ^ (S_D + d_D * (p.eval n + n + 3)) := by
    have harg : (2 * n + 1 + 2 ^ p.eval n) + 1 ≤ 2 ^ (p.eval n + n + 3) := by
      have h2n : 2 * n + 2 ≤ 2 ^ (n + 2) := by
        have := nat_le_two_pow (n + 1)
        rw [pow_succ]; omega
      have h1 : 2 ^ (n + 2) ≤ 2 ^ (p.eval n + n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ p.eval n ≤ 2 ^ (p.eval n + n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 2 ^ (p.eval n + n + 3) = 2 ^ (p.eval n + n + 2) + 2 ^ (p.eval n + n + 2) := by
        rw [← two_mul, ← pow_succ']
      omega
    calc cD.time.eval (2 * n + 1 + 2 ^ p.eval n)
        ≤ S_D * ((2 * n + 1 + 2 ^ p.eval n) + 1) ^ d_D := eval_le_sum_mul_pow cD.time _
      _ ≤ 2 ^ S_D * (2 ^ (p.eval n + n + 3)) ^ d_D :=
          Nat.mul_le_mul (nat_le_two_pow S_D) (Nat.pow_le_pow_left harg d_D)
      _ = 2 ^ (S_D + d_D * (p.eval n + n + 3)) := by
          rw [← pow_mul, ← pow_add, mul_comm (p.eval n + n + 3) d_D]
  -- Combine all terms under 2 ^ (A * p.eval n + B * n + C)
  let E := A * p.eval n + B * n + C
  have hEsub : E - 2 = A * p.eval n + B * n + (S_p + S_D + 3 * d_p + 3 * d_D + 10) := by
    dsimp only [E, C]; omega
  have hBn : (3 * d_p + d_D + 6) * n = B * n := rfl
  have hE1 : S_p + 3 * d_p + (d_p + 3) * n + 7 ≤ E - 2 := by
    rw [hEsub, ← hBn]
    nlinarith
  have hE2 : S_D + d_D * (p.eval n + n + 3) ≤ E - 2 := by
    rw [hEsub, ← hBn]
    have hA : d_D * p.eval n ≤ A * p.eval n := Nat.mul_le_mul_right _ (le_max_right 1 d_D)
    nlinarith
  have hE3 : p.eval n + 3 ≤ E - 2 := by
    rw [hEsub]
    have hA : 1 * p.eval n ≤ A * p.eval n := Nat.mul_le_mul_right _ (le_max_left 1 d_D)
    omega
  have hE4 : 3 * n + 6 ≤ E - 2 := by
    rw [hEsub, ← hBn]
    nlinarith
  have hEge2 : 2 ≤ E := by dsimp only [E, C]; omega
  have hterm1 : (n + 1) + (n + 1) + (n + 1) + 2 ≤ 2 ^ (E - 2) := by
    calc (n + 1) + (n + 1) + (n + 1) + 2 = 3 * n + 5 := by omega
      _ ≤ 3 * n + 6 := by omega
      _ ≤ 2 ^ (3 * n + 6) := nat_le_two_pow _
      _ ≤ 2 ^ (E - 2) := Nat.pow_le_pow_right (by omega) hE4
  have hterm2 : (p.natDegree + 1) * (p.eval (n + 1) * (3 * n + 3) + 3) ≤ 2 ^ (E - 2) :=
    le_trans hhorner (Nat.pow_le_pow_right (by omega) hE1)
  have hterm3 : 6 * (2 ^ p.eval n - 1) + 2 ^ p.eval n ≤ 2 ^ (E - 2) := by
    calc 6 * (2 ^ p.eval n - 1) + 2 ^ p.eval n
        ≤ 8 * 2 ^ p.eval n := by omega
      _ = 2 ^ (p.eval n + 3) := by rw [pow_add]; ring
      _ ≤ 2 ^ (E - 2) := Nat.pow_le_pow_right (by omega) hE3
  have hterm4 : cD.time.eval (2 * n + 1 + 2 ^ p.eval n) ≤ 2 ^ (E - 2) :=
    le_trans hcD (Nat.pow_le_pow_right (by omega) hE2)
  have hsum4 : 4 * 2 ^ (E - 2) = 2 ^ E := by
    have : E = (E - 2) + 2 := by omega
    conv_rhs => rw [this, pow_add]
    ring
  change padTime p cD n ≤ 2 ^ E
  rw [← hsum4]
  unfold padTime
  omega

private def run_all_map (x : List Bool) :
    TM2OutputsInTime (padAndRun p cD) (List.map (Equiv.refl Bool).invFun x)
      (some (List.map cD.outputAlphabet.invFun
        (encodeBool (D (encodeBitsWithEnd x ++ List.replicate (2 ^ p.eval x.length) true)))))
      (padTime p cD x.length) := by
  have hmap : List.map (Equiv.refl Bool).invFun x = x := List.map_id x
  exact cast (congrArg (fun l => TM2OutputsInTime (padAndRun p cD) l _ _) hmap.symm)
    (run_all p cD x)

end PadMachine

end OMA.P_opg_p_vs_np_R3_H3

theorem OMA.solution : OMA.R_opg_p_vs_np_R3.H3 := by
  intro p D ⟨cD⟩
  obtain ⟨q, hq⟩ := OMA.P_opg_p_vs_np_R3_H3.exists_poly_exp_bound p cD
  refine ⟨q,
    { tm := OMA.P_opg_p_vs_np_R3_H3.padAndRun p cD
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := cD.outputAlphabet
      time := OMA.P_opg_p_vs_np_R3_H3.padTime p cD
      outputsFun := fun x => OMA.P_opg_p_vs_np_R3_H3.run_all_map p cD x },
    hq⟩
