import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-! Step BusyBeaver.BB_4.R1.H2.R1.H1.R1.H3.R1.H2.R1.H4.R1.H1.R1.H1.R1.H4: enumerate every machine in this case with a verified search tree
(simulation to step 107, repeat pruning via the loop hypothesis), then certify each
surviving table by a depth-at-most-20 backward search, a FAR reader pair, or membership
in the residual list.

Infrastructure (tables, positions, guarded-repeat checker, FAR DFA/NFA certificate
format) is adapted from the merged proof BusyBeaver.BB_4.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3
(pageman; certificates/checker from ubuwaits and hyprspacecoyote).
New here: the backward-reasoning verifier, the conversion of DFA/NFA certificates to the
reader-pair form, the coverage argument pinning the machine to its table, and the
certificates for this subtree. -/
-- Credit: @zacb03


namespace OMA.BB4L

open Turing Turing.BusyBeaver

abbrev Symbol := Fin 2
abbrev State := Fin 4
abbrev Key := State × Symbol
abbrev Machine4 := Machine Symbol State

structure Move where
  state : State
  write : Symbol
  left : Bool
  deriving DecidableEq

structure Table where
  t00 : Option Move
  t01 : Option Move
  t10 : Option Move
  t11 : Option Move
  t20 : Option Move
  t21 : Option Move
  t30 : Option Move
  t31 : Option Move

def Table.empty : Table := ⟨none, none, none, none, none, none, none, none⟩

def Table.get (tb : Table) (q : State) (a : Symbol) : Option Move :=
  match q.val, a.val with
  | 0, 0 => tb.t00
  | 0, _ => tb.t01
  | 1, 0 => tb.t10
  | 1, _ => tb.t11
  | 2, 0 => tb.t20
  | 2, _ => tb.t21
  | _, 0 => tb.t30
  | _, _ => tb.t31

def Table.set (tb : Table) (q : State) (a : Symbol) (m : Move) : Table :=
  match q.val, a.val with
  | 0, 0 => { tb with t00 := some m }
  | 0, _ => { tb with t01 := some m }
  | 1, 0 => { tb with t10 := some m }
  | 1, _ => { tb with t11 := some m }
  | 2, 0 => { tb with t20 := some m }
  | 2, _ => { tb with t21 := some m }
  | _, 0 => { tb with t30 := some m }
  | _, _ => { tb with t31 := some m }

def Move.flip (m : Move) : Move := { m with left := !m.left }

def Table.flip (tb : Table) : Table :=
  ⟨tb.t00.map Move.flip, tb.t01.map Move.flip,
   tb.t10.map Move.flip, tb.t11.map Move.flip,
   tb.t20.map Move.flip, tb.t21.map Move.flip,
   tb.t30.map Move.flip, tb.t31.map Move.flip⟩

theorem Table.get_set_self (tb : Table) (q : State) (a : Symbol) (m : Move) :
    (tb.set q a m).get q a = some m := by
  fin_cases q <;> fin_cases a <;> rfl

theorem Table.get_set_ne (tb : Table) {q q' : State} {a a' : Symbol} (m : Move)
    (h : (q', a') ≠ (q, a)) : (tb.set q a m).get q' a' = tb.get q' a' := by
  fin_cases q <;> fin_cases a <;> fin_cases q' <;> fin_cases a' <;>
    first | rfl | exact absurd rfl h

theorem Table.get_flip (tb : Table) (q : State) (a : Symbol) :
    tb.flip.get q a = (tb.get q a).map Move.flip := by
  fin_cases q <;> fin_cases a <;> rfl

structure Position where
  state : State
  ls : List Symbol
  head : Symbol
  rs : List Symbol
  deriving DecidableEq

def startPos : Position := ⟨0, [], 0, []⟩

def push (a : Symbol) (xs : List Symbol) : List Symbol :=
  match a.val, xs with
  | 0, [] => []
  | _, xs => a :: xs

def symHead : List Symbol → Symbol
  | [] => 0
  | x :: _ => x

theorem symHead_eq_headI (xs : List Symbol) : symHead xs = xs.headI := by
  cases xs <;> rfl

def listEq : List Symbol → List Symbol → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x.val y.val && listEq xs ys
  | _, _ => false

theorem listEq_eq_true {xs ys : List Symbol} (h : listEq xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [listEq] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [listEq] at h
    | cons y ys =>
      simp only [listEq, Bool.and_eq_true] at h
      rw [Fin.ext (Nat.eq_of_beq_eq_true h.1), ih h.2]

def Position.move (c : Position) (m : Move) : Position :=
  if m.left then ⟨m.state, c.ls.tail, symHead c.ls, push m.write c.rs⟩
  else ⟨m.state, push m.write c.ls, symHead c.rs, c.rs.tail⟩

def Position.flip (c : Position) : Position := ⟨c.state, c.rs, c.head, c.ls⟩

theorem flip_move (c : Position) (m : Move) :
    (c.move m).flip = c.flip.move m.flip := by
  cases m with | mk q a d => cases d <;> rfl

theorem mk_push (a : Symbol) (xs : List Symbol) :
    ListBlank.mk (push a xs) = (ListBlank.mk xs).cons a := by
  fin_cases a
  · cases xs with
    | nil => exact (ListBlank.cons_head_tail (ListBlank.mk ([] : List Symbol))).symm
    | cons x xs => exact (ListBlank.cons_mk 0 (x :: xs)).symm
  · exact (ListBlank.cons_mk 1 xs).symm

def Position.view (c : Position) : Cfg Symbol State :=
  ⟨some c.state, ⟨c.head, ListBlank.mk c.ls, ListBlank.mk c.rs⟩⟩

theorem view_start : startPos.view = Machine.init [] := rfl

def Move.command (m : Move) : Option (Option State × Stmt Symbol) :=
  some (some m.state, Stmt.write m.write (if m.left then Dir.left else Dir.right))

def Matches (M : Machine4) (tb : Table) : Prop :=
  ∀ q a m, tb.get q a = some m → M q a = m.command

theorem matches_set {M : Machine4} {tb : Table} {q : State} {a : Symbol} {m : Move}
    (hm : Matches M tb) (h : M q a = m.command) : Matches M (tb.set q a m) := by
  intro q' a' m' hh
  by_cases e : (q', a') = (q, a)
  · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
    rw [Table.get_set_self] at hh
    exact (Option.some.inj hh) ▸ h
  · rw [Table.get_set_ne tb m e] at hh
    exact hm q' a' m' hh

theorem step_move {M : Machine4} {tb : Table} (hm : Matches M tb) (c : Position) (m : Move)
    (h : tb.get c.state c.head = some m) :
    M.step c.view = some (c.move m).view := by
  have he := hm c.state c.head m h
  cases m with
  | mk q a d =>
    cases d <;> simp [Position.view, Machine.step, he, Move.command, Position.move,
      Tape.write, Tape.move, mk_push, symHead_eq_headI]

theorem multi_succ_front (M : Machine4) (c : Cfg Symbol State) (k : ℕ) :
    M.multiStep c (k + 1) = (M.step c).bind (fun c' => M.multiStep c' k) := by
  induction k with
  | zero => rw [Machine.multiStep_one]; cases M.step c <;> rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, ih]
    cases h : M.step c with
    | none => rfl
    | some d => simp [Machine.multiStep_succ]

-- ============================================================
-- Guarded repeatable-segment checker
-- ============================================================

def takePad : ℕ → List Symbol → List Symbol
  | 0, _ => []
  | k + 1, [] => 0 :: takePad k []
  | k + 1, x :: xs => x :: takePad k xs

theorem takePad_foldr_drop (k : ℕ) (xs : List Symbol) :
    (takePad k xs).foldr ListBlank.cons (ListBlank.mk (xs.drop k)) = ListBlank.mk xs := by
  induction k generalizing xs with
  | zero => simp [takePad]
  | succ k ih =>
    cases xs with
    | nil =>
      simp only [takePad, List.foldr_cons, List.drop_nil]
      have h0 := ih []
      simp only [List.drop_nil] at h0
      rw [h0]
      exact ListBlank.cons_head_tail (ListBlank.mk [])
    | cons x xs =>
      simp only [takePad, List.foldr_cons, List.drop_succ_cons]
      rw [ih xs, ListBlank.cons_mk]

def runGuardedLeft (tb : Table) : ℕ → State → Symbol → List Symbol → List Symbol →
    Option (State × Symbol × List Symbol × List Symbol)
  | 0, q, a, near, rs => some (q, a, near, rs)
  | k + 1, q, a, near, rs =>
    match tb.get q a with
    | none => none
    | some m =>
      if m.left then
        match near with
        | [] => none
        | a' :: near' => runGuardedLeft tb k m.state a' near' (push m.write rs)
      else
        runGuardedLeft tb k m.state (symHead rs) (m.write :: near) rs.tail

def checkGuardedLeft (tb : Table) (p : ℕ) (q : State) (a : Symbol)
    (near rs : List Symbol) : Bool :=
  match runGuardedLeft tb p q a near rs with
  | none => false
  | some (q', a', near', rs') =>
    Nat.beq q'.val q.val && Nat.beq a'.val a.val && listEq rs' rs &&
      listEq (near'.take near.length) near && Nat.ble near.length near'.length

theorem runGuardedLeft_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    (p : ℕ) (q : State) (a : Symbol) (near rs : List Symbol)
    {q' : State} {a' : Symbol} {near' rs' : List Symbol}
    (h : runGuardedLeft tb p q a near rs = some (q', a', near', rs'))
    (tail : ListBlank Symbol) :
    M.multiStep ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ p =
      some ⟨some q', ⟨a', near'.foldr ListBlank.cons tail, ListBlank.mk rs'⟩⟩ := by
  induction p generalizing q a near rs with
  | zero =>
    simp only [runGuardedLeft, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ p ih =>
    simp only [runGuardedLeft] at h
    cases ht : tb.get q a with
    | none => simp [ht] at h
    | some m =>
      simp only [ht] at h
      have hM := hm q a m ht
      rw [multi_succ_front]
      cases hd : m.left with
      | true =>
        simp only [hd, ↓reduceIte] at h
        cases near with
        | nil => simp at h
        | cons x xs =>
          simp only at h
          have hstep : M.step ⟨some q, ⟨a, (x :: xs).foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ =
              some ⟨some m.state, ⟨x, xs.foldr ListBlank.cons tail, ListBlank.mk (push m.write rs)⟩⟩ := by
            simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, mk_push]
          rw [hstep, Option.bind_some]
          exact ih m.state x xs (push m.write rs) h
      | false =>
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
        have hstep : M.step ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ =
            some ⟨some m.state, ⟨symHead rs, (m.write :: near).foldr ListBlank.cons tail, ListBlank.mk rs.tail⟩⟩ := by
          simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, symHead_eq_headI]
        rw [hstep, Option.bind_some]
        exact ih m.state (symHead rs) (m.write :: near) rs.tail h

theorem runGuardedRight_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    (p : ℕ) (q : State) (a : Symbol) (near ls : List Symbol)
    {q' : State} {a' : Symbol} {near' ls' : List Symbol}
    (h : runGuardedLeft tb.flip p q a near ls = some (q', a', near', ls'))
    (tail : ListBlank Symbol) :
    M.multiStep ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ p =
      some ⟨some q', ⟨a', ListBlank.mk ls', near'.foldr ListBlank.cons tail⟩⟩ := by
  induction p generalizing q a near ls with
  | zero =>
    simp only [runGuardedLeft, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ p ih =>
    simp only [runGuardedLeft] at h
    rw [Table.get_flip] at h
    cases ht : tb.get q a with
    | none => simp [ht] at h
    | some m =>
      simp only [ht, Option.map_some] at h
      have hM := hm q a m ht
      rw [multi_succ_front]
      cases hd : m.left with
      | false =>
        simp only [Move.flip, hd, Bool.not_false, ↓reduceIte] at h
        cases near with
        | nil => simp at h
        | cons x xs =>
          simp only at h
          have hstep : M.step ⟨some q, ⟨a, ListBlank.mk ls, (x :: xs).foldr ListBlank.cons tail⟩⟩ =
              some ⟨some m.state, ⟨x, ListBlank.mk (push m.write ls), xs.foldr ListBlank.cons tail⟩⟩ := by
            simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, mk_push]
          rw [hstep, Option.bind_some]
          exact ih m.state x xs (push m.write ls) h
      | true =>
        simp only [Move.flip, hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hstep : M.step ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ =
            some ⟨some m.state, ⟨symHead ls, ListBlank.mk ls.tail, (m.write :: near).foldr ListBlank.cons tail⟩⟩ := by
          simp [Machine.step, hM, Move.command, hd, Tape.write, Tape.move, symHead_eq_headI]
        rw [hstep, Option.bind_some]
        exact ih m.state (symHead ls) (m.write :: near) ls.tail h

theorem foldr_append (xs ys : List Symbol) (tail : ListBlank Symbol) :
    (xs ++ ys).foldr ListBlank.cons tail = xs.foldr ListBlank.cons (ys.foldr ListBlank.cons tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem checkGuardedLeft_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    {p : ℕ} {q : State} {a : Symbol} {near rs : List Symbol}
    (h : checkGuardedLeft tb p q a near rs = true) (tail : ListBlank Symbol) :
    ∃ tail', M.multiStep ⟨some q, ⟨a, near.foldr ListBlank.cons tail, ListBlank.mk rs⟩⟩ p =
      some ⟨some q, ⟨a, near.foldr ListBlank.cons tail', ListBlank.mk rs⟩⟩ := by
  unfold checkGuardedLeft at h
  cases hr : runGuardedLeft tb p q a near rs with
  | none => simp [hr] at h
  | some res =>
    rcases res with ⟨q', a', near', rs'⟩
    simp only [hr, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq, ha⟩, hrs⟩, htake⟩, _⟩ := h
    have hq' : q' = q := Fin.ext (Nat.eq_of_beq_eq_true hq)
    have ha' : a' = a := Fin.ext (Nat.eq_of_beq_eq_true ha)
    have hrs' : rs' = rs := listEq_eq_true hrs
    have htake' : near'.take near.length = near := listEq_eq_true htake
    subst hq'; subst ha'; subst hrs'
    refine ⟨(near'.drop near.length).foldr ListBlank.cons tail, ?_⟩
    rw [runGuardedLeft_sound hm p q' a' near rs' hr tail]
    congr 3
    rw [← foldr_append]
    congr 1
    conv_lhs => rw [← List.take_append_drop near.length near']
    rw [htake']

theorem checkGuardedRight_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    {p : ℕ} {q : State} {a : Symbol} {near ls : List Symbol}
    (h : checkGuardedLeft tb.flip p q a near ls = true) (tail : ListBlank Symbol) :
    ∃ tail', M.multiStep ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail⟩⟩ p =
      some ⟨some q, ⟨a, ListBlank.mk ls, near.foldr ListBlank.cons tail'⟩⟩ := by
  unfold checkGuardedLeft at h
  cases hr : runGuardedLeft tb.flip p q a near ls with
  | none => simp [hr] at h
  | some res =>
    rcases res with ⟨q', a', near', ls'⟩
    simp only [hr, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq, ha⟩, hls⟩, htake⟩, _⟩ := h
    have hq' : q' = q := Fin.ext (Nat.eq_of_beq_eq_true hq)
    have ha' : a' = a := Fin.ext (Nat.eq_of_beq_eq_true ha)
    have hls' : ls' = ls := listEq_eq_true hls
    have htake' : near'.take near.length = near := listEq_eq_true htake
    subst hq'; subst ha'; subst hls'
    refine ⟨(near'.drop near.length).foldr ListBlank.cons tail, ?_⟩
    rw [runGuardedRight_sound hm p q' a' near ls' hr tail]
    congr 3
    rw [← foldr_append]
    congr 1
    conv_lhs => rw [← List.take_append_drop near.length near']
    rw [htake']

structure HistItem where
  step : ℕ
  pos : ℕ
  c : Position

def findRepAux (tb : Table) (cur : HistItem) (minp maxp : ℕ) : List HistItem → Bool
  | [] => false
  | hi :: rest =>
    let minp' := if Nat.ble minp hi.pos then minp else hi.pos
    let maxp' := if Nat.ble maxp hi.pos then hi.pos else maxp
    let ok :=
      if Nat.ble (hi.step + 1) cur.step && Nat.beq hi.c.state.val cur.c.state.val && Nat.beq hi.c.head.val cur.c.head.val then
        let p := cur.step - hi.step
        let leftOk :=
          if Nat.ble hi.pos cur.pos && listEq hi.c.rs cur.c.rs then
            let dL := hi.pos - minp'
            let near := takePad dL hi.c.ls
            if listEq (takePad dL cur.c.ls) near then
              checkGuardedLeft tb p hi.c.state hi.c.head near hi.c.rs
            else false
          else false
        if leftOk then true
        else if Nat.ble cur.pos hi.pos && listEq hi.c.ls cur.c.ls then
          let dR := maxp' - hi.pos
          let near := takePad dR hi.c.rs
          if listEq (takePad dR cur.c.rs) near then
            checkGuardedLeft tb.flip p hi.c.state hi.c.head near hi.c.ls
          else false
        else false
      else false
    if ok then true else findRepAux tb cur minp' maxp' rest

def findRep (tb : Table) (cur : HistItem) (prev : List HistItem) : Bool :=
  findRepAux tb cur 1000 0 prev

def HistValid (M : Machine4) (hist : List HistItem) : Prop :=
  ∀ h ∈ hist, h.step ≤ 107 ∧ M.multiStep (Machine.init []) h.step = some h.c.view

def NoRepeatHyp (M : Machine4) : Prop :=
  ∀ (i p : ℕ) (q : State) (a : Symbol) (side : Bool)
      (near : List Symbol) (fixed : ListBlank Symbol), 0 < p → i + p ≤ 107 →
    let cfg := fun tail : ListBlank Symbol =>
      let free := near.foldr ListBlank.cons tail
      (⟨some q, if side then ⟨a, free, fixed⟩ else ⟨a, fixed, free⟩⟩ : Cfg Symbol State)
    (∃ tail, M.multiStep (Machine.init []) i = some (cfg tail)) →
    ¬ ∀ tail, ∃ tail', M.multiStep (cfg tail) p = some (cfg tail')

theorem findRepAux_sound {M : Machine4} {tb : Table} (hm : Matches M tb)
    (hLoop : NoRepeatHyp M) {cur : HistItem} {prev : List HistItem}
    (hcur : cur.step ≤ 107) (hvalid : HistValid M prev)
    {minp maxp : ℕ} (h : findRepAux tb cur minp maxp prev = true) : False := by
  induction prev generalizing minp maxp with
  | nil => simp [findRepAux] at h
  | cons hi rest ih =>
    unfold findRepAux at h
    dsimp only at h
    set minp' := if Nat.ble minp hi.pos then minp else hi.pos
    set maxp' := if Nat.ble maxp hi.pos then hi.pos else maxp
    by_cases hcond : (Nat.ble (hi.step + 1) cur.step && Nat.beq hi.c.state.val cur.c.state.val && Nat.beq hi.c.head.val cur.c.head.val) = true
    · simp only [hcond, ↓reduceIte] at h
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq_true_eq] at hcond
      have ⟨hstep_hi, hrun_hi⟩ := hvalid hi (List.mem_cons_self ..)
      have hp_pos : 0 < cur.step - hi.step := by omega
      have hp_le : hi.step + (cur.step - hi.step) ≤ 107 := by omega
      by_cases hleft : (if Nat.ble hi.pos cur.pos && listEq hi.c.rs cur.c.rs then
          if listEq (takePad (hi.pos - minp') cur.c.ls) (takePad (hi.pos - minp') hi.c.ls) then
            checkGuardedLeft tb (cur.step - hi.step) hi.c.state hi.c.head (takePad (hi.pos - minp') hi.c.ls) hi.c.rs
          else false else false) = true
      · split at hleft
        · split at hleft
          · exact hLoop hi.step (cur.step - hi.step) hi.c.state hi.c.head true
              (takePad (hi.pos - minp') hi.c.ls) (ListBlank.mk hi.c.rs)
              hp_pos hp_le
              ⟨ListBlank.mk (hi.c.ls.drop (hi.pos - minp')), by
                simpa [Position.view, takePad_foldr_drop] using hrun_hi⟩
              (checkGuardedLeft_sound hm hleft)
          · contradiction
        · contradiction
      · simp only [hleft, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hright : (if Nat.ble cur.pos hi.pos && listEq hi.c.ls cur.c.ls then
            if listEq (takePad (maxp' - hi.pos) cur.c.rs) (takePad (maxp' - hi.pos) hi.c.rs) then
              checkGuardedLeft tb.flip (cur.step - hi.step) hi.c.state hi.c.head (takePad (maxp' - hi.pos) hi.c.rs) hi.c.ls
            else false else false) = true
        · split at hright
          · split at hright
            · exact hLoop hi.step (cur.step - hi.step) hi.c.state hi.c.head false
                (takePad (maxp' - hi.pos) hi.c.rs) (ListBlank.mk hi.c.ls)
                hp_pos hp_le
                ⟨ListBlank.mk (hi.c.rs.drop (maxp' - hi.pos)), by
                  simpa [Position.view, takePad_foldr_drop] using hrun_hi⟩
                (checkGuardedRight_sound hm hright)
            · contradiction
          · contradiction
        · simp only [hright, Bool.false_eq_true, ↓reduceIte] at h
          exact ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      exact ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h


structure TapeDFA where
  extraStates : ℕ
  code : ℕ

abbrev TapeDFA.size (D : TapeDFA) : ℕ := D.extraStates + 1

def TapeDFA.next (D : TapeDFA) (a : Symbol) (l : Fin D.size) : Fin D.size :=
  ⟨(D.code * D.size / D.size ^ (2 * l.val + a.val)) % D.size,
    Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem TapeDFA.blank (D : TapeDFA) : D.next 0 0 = 0 := by
  apply Fin.ext
  simp [TapeDFA.next]

def TapeDFA.read (D : TapeDFA) (xs : List Symbol) : Fin D.size :=
  xs.foldr D.next 0

theorem TapeDFA.read_push (D : TapeDFA) (a : Symbol) (xs : List Symbol) :
    D.read (push a xs) = D.next a (D.read xs) := by
  fin_cases a
  · cases xs with
    | nil => exact D.blank.symm
    | cons x xs => rfl
  · rfl

theorem TapeDFA.read_pop (D : TapeDFA) (xs : List Symbol) :
    D.next xs.headI (D.read xs.tail) = D.read xs := by
  cases xs
  · exact D.blank
  · rfl

structure Certificate where
  mirror : Bool
  dfa : TapeDFA
  edges : ℕ
  blankReach : ℕ

abbrev Node (cert : Certificate) := Option (State × Fin cert.dfa.size)

def nodeId (cert : Certificate) : Node cert → ℕ
  | none => 4 * cert.dfa.size
  | some (q, l) => q.val * cert.dfa.size + l.val

def Certificate.edgeRow (cert : Certificate) (p : Node cert) (a : Symbol) : ℕ :=
  match p with
  | none => 2 ^ (4 * cert.dfa.size)
  | some _ => (cert.edges / 2 ^ ((2 * nodeId cert p + a.val) * (4 * cert.dfa.size + 1))) %
      2 ^ (4 * cert.dfa.size + 1)

def Certificate.edge (cert : Certificate) (p : Node cert) (a : Symbol)
    (q : Node cert) : Bool :=
  (cert.edgeRow p a).testBit (nodeId cert q)

theorem edge_none (cert : Certificate) (a : Symbol) (q : Node cert) :
    cert.edge none a q = q.isNone := by
  unfold Certificate.edge Certificate.edgeRow
  simp only [Nat.testBit_two_pow]
  rcases q with _ | ⟨q, l⟩
  · simp [nodeId]
  · have hq : q.val ≤ 3 := Nat.le_of_lt_succ q.isLt
    have hl : l.val < cert.dfa.size := l.isLt
    have hne : 4 * cert.dfa.size ≠ q.val * cert.dfa.size + l.val := by
      have : q.val * cert.dfa.size ≤ 3 * cert.dfa.size := Nat.mul_le_mul_right _ hq
      omega
    simp [nodeId, hne]

def Certificate.onBlank (cert : Certificate) (p : Node cert) : Bool :=
  cert.blankReach.testBit (nodeId cert p)

def unpack (val : ℕ) : Certificate :=
  let extra := val / 2 % 32
  let size := extra + 1
  let dfaBase := size ^ (2 * size - 1)
  let payload := val / 64 / dfaBase
  let width := 4 * size + 1
  let initialBase := 2 ^ width
  ⟨val % 2 == 1, ⟨extra, val / 64 % dfaBase⟩, payload / initialBase, payload % initialBase⟩

def nodes (cert : Certificate) : List (Node cert) :=
  none :: (List.finRange 4).flatMap fun q =>
    (List.finRange cert.dfa.size).map fun l => some (q, l)

theorem allFin {n : ℕ} {p : Fin n → Bool} (h : (List.finRange n).all p = true)
    (a : Fin n) : p a = true := (List.all_eq_true.mp h) a (by simp)

theorem allNodes {cert : Certificate} {p : Node cert → Bool}
    (h : (nodes cert).all p = true) (a : Node cert) : p a = true := by
  refine (List.all_eq_true.mp h) a ?_
  rcases a with _ | ⟨q, l⟩ <;> simp [nodes]

def checkBlank (cert : Certificate) : Bool :=
  cert.onBlank (some (0, 0)) && !cert.onBlank none &&
    (nodes cert).all fun p =>
      if cert.onBlank p then
        let row := cert.edgeRow p 0
        (nodes cert).all fun q => !row.testBit (nodeId cert q) || cert.onBlank q
      else true

def checkAt (tb : Table) (cert : Certificate) (q : State) (a : Symbol)
    (l : Fin cert.dfa.size) : Bool :=
  let p : Node cert := some (q, l)
  let pRow := cert.edgeRow p a
  match tb.get q a with
  | none => pRow.testBit (4 * cert.dfa.size)
  | some m =>
    if m.left then
      (List.finRange cert.dfa.size).all fun l' => (List.finRange 2).all fun a' =>
        if Nat.beq (cert.dfa.next a' l').val l.val then
          let sRow := cert.edgeRow (some (m.state, l')) a'
          (nodes cert).all fun s =>
            if sRow.testBit (nodeId cert s) then
              let swRow := cert.edgeRow s m.write
              (nodes cert).all fun t => !swRow.testBit (nodeId cert t) || pRow.testBit (nodeId cert t)
            else true
        else true
    else pRow.testBit (nodeId cert (some (m.state, cert.dfa.next m.write l)))

def checkMachine (tb : Table) (cert : Certificate) : Bool :=
  (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
    (List.finRange cert.dfa.size).all fun l => checkAt tb cert q a l

-- ============================================================
-- Machines determined by a table
-- ============================================================

def Table.toMachine (tb : Table) : Machine4 := fun q a =>
  match tb.get q a with
  | none => none
  | some m => m.command

def UsedHyp (M : Machine4) : Prop :=
  ∀ q a, (∃ i < 107, ∃ t : Tape Symbol,
    M.multiStep (Machine.init []) i = some ⟨some q, t⟩ ∧ t.head = a) ↔
    ∃ q' z, M q a = some (some q', z)

def FormHyp (M : Machine4) : Prop :=
  ∀ q a, M q a = none ∨ ∃ q' z, M q a = some (some q', z)

def Cov (M : Machine4) (tb : Table) (n : ℕ) : Prop :=
  ∀ i < n, ∃ p : Position, M.multiStep (Machine.init []) i = some p.view ∧
    tb.get p.state p.head ≠ none

theorem cov_set {M : Machine4} {tb : Table} {n : ℕ} (h : Cov M tb n)
    (q : State) (a : Symbol) (m : Move) : Cov M (tb.set q a m) n := by
  intro i hi
  obtain ⟨p, hp, hd⟩ := h i hi
  refine ⟨p, hp, ?_⟩
  by_cases e : (p.state, p.head) = (q, a)
  · rcases Prod.mk.inj e with ⟨h1, h2⟩
    rw [h1, h2, Table.get_set_self]; simp
  · rw [Table.get_set_ne tb m e]; exact hd

theorem eq_toMachine {M : Machine4} {tb : Table} (hm : Matches M tb) (hf : FormHyp M)
    (hn : ∀ q a, tb.get q a = none → ∀ q' z, M q a ≠ some (some q', z)) :
    M = tb.toMachine := by
  funext q a
  cases h : tb.get q a with
  | some m => simp [Table.toMachine, h, hm q a m h]
  | none =>
    simp only [Table.toMachine, h]
    rcases hf q a with h' | ⟨q', z, h'⟩
    · exact h'
    · exact absurd h' (hn q a h q' z)

theorem hn_of_cov {M : Machine4} {tb : Table} (hu : UsedHyp M) (hc : Cov M tb 107) :
    ∀ q a, tb.get q a = none → ∀ q' z, M q a ≠ some (some q', z) := by
  intro q a hq q' z hM
  obtain ⟨i, hi, t, ht, ha⟩ := (hu q a).mpr ⟨q', z, hM⟩
  obtain ⟨p, hp, hd⟩ := hc i hi
  rw [ht] at hp
  simp only [Position.view, Option.some.injEq, Cfg.mk.injEq] at hp
  obtain ⟨h1, h2⟩ := hp
  subst h1 h2
  have ha' : a = p.head := ha.symm
  subst ha'
  exact hd hq

def isTotal (tb : Table) : Bool :=
  (List.finRange 4).all fun q => (List.finRange 2).all fun a => (tb.get q a).isSome

theorem hn_of_total {M : Machine4} {tb : Table} (h : isTotal tb = true) :
    ∀ q a, tb.get q a = none → ∀ q' z, M q a ≠ some (some q', z) := by
  intro q a hq
  have := allFin (allFin h q) a
  simp [hq] at this

-- ============================================================
-- Target forms
-- ============================================================

def BackForm (M : Machine4) : Prop :=
  ∃ k ≤ 20, ∀ u v, M.multiStep u k = some v → (M.step v).isSome

def FARForm (M : Machine4) : Prop :=
  ∃ (n m : ℕ) (x : Fin n) (y : Fin m) (L : Symbol → Fin n → Fin n)
      (R : Symbol → Fin m → Fin m) (S : State → Symbol → Fin n → Fin m → Bool),
      L 0 x = x ∧ R 0 y = y ∧ S 0 0 x y = true ∧
      ∀ q a s t i j, S q a (L s i) (R t j) = true →
        ∃ r w d, M q a = some (some r, Stmt.write w d) ∧
          (match d with
           | .left => S r s i (R w (R t j))
           | .right => S r t (L w (L s i)) j) = true

-- ============================================================
-- Backward reasoning
-- ============================================================

structure Pat where
  q : State
  ls : List Symbol
  a : Symbol
  rs : List Symbol

def Pat.Match (p : Pat) (c : Cfg Symbol State) : Prop :=
  c.q = some p.q ∧ c.tape.head = p.a ∧ (∃ t, c.tape.left = p.ls.foldr ListBlank.cons t) ∧
    (∃ t, c.tape.right = p.rs.foldr ListBlank.cons t)

def compat (w : Symbol) : List Symbol → Option (List Symbol)
  | [] => some []
  | x :: xs => if Nat.beq x.val w.val then some xs else none

theorem compat_spec {w : Symbol} {l : List Symbol} {T t2 : ListBlank Symbol}
    (hT : T.cons w = l.foldr ListBlank.cons t2) :
    ∃ l', compat w l = some l' ∧ ∃ t, T = l'.foldr ListBlank.cons t := by
  cases l with
  | nil => exact ⟨[], rfl, T, rfl⟩
  | cons x xs =>
    have hh := congrArg ListBlank.head hT
    have htl := congrArg ListBlank.tail hT
    simp only [List.foldr_cons, ListBlank.head_cons, ListBlank.tail_cons] at hh htl
    refine ⟨xs, ?_, t2, htl⟩
    simp [compat, hh]

def keys : List Key := (List.finRange 4).flatMap fun q => (List.finRange 2).map fun a => (q, a)

theorem mem_keys (q : State) (a : Symbol) : (q, a) ∈ keys := by
  simp [keys]

def predsOf (tb : Table) (p : Pat) : List Pat :=
  keys.filterMap fun k =>
    match tb.get k.1 k.2 with
    | none => none
    | some m =>
      if Nat.beq m.state.val p.q.val then
        if m.left then (compat m.write p.rs).map fun rs' => ⟨k.1, p.a :: p.ls, k.2, rs'⟩
        else (compat m.write p.ls).map fun ls' => ⟨k.1, ls', k.2, p.a :: p.rs⟩
      else none

def front0 (tb : Table) : List Pat :=
  keys.filterMap fun k => match tb.get k.1 k.2 with
    | none => some ⟨k.1, [], k.2, []⟩
    | some _ => none

def front (tb : Table) : ℕ → List Pat
  | 0 => front0 tb
  | d + 1 => (front tb d).flatMap (predsOf tb)

theorem pred_sound {tb : Table} {u u' : Cfg Symbol State} {p : Pat}
    (hs : tb.toMachine.step u = some u') (hp : p.Match u') :
    ∃ p' ∈ predsOf tb p, p'.Match u := by
  obtain ⟨uq, T⟩ := u
  cases uq with
  | none => simp [Machine.step] at hs
  | some q0 =>
    cases hg : tb.get q0 T.head with
    | none => simp [Machine.step, Table.toMachine, hg] at hs
    | some m =>
      have hs' : u' = ⟨some m.state,
          (T.write m.write).move (if m.left then Dir.left else Dir.right)⟩ := by
        simp [Machine.step, Table.toMachine, hg, Move.command] at hs; exact hs.symm
      subst hs'
      obtain ⟨hq, ha, ⟨t1, hl⟩, ⟨t2, hr⟩⟩ := hp
      have hq' : m.state = p.q := by simpa using hq
      cases hd : m.left
      · simp only [hd, Bool.false_eq_true, ↓reduceIte, Tape.write, Tape.move] at ha hl hr
        obtain ⟨ls', hc, t, ht⟩ := compat_spec hl
        refine ⟨⟨q0, ls', T.head, p.a :: p.rs⟩, ?_, ?_⟩
        · refine List.mem_filterMap.mpr ⟨(q0, T.head), mem_keys _ _, ?_⟩
          simp [hg, hq', hd, hc]
        · refine ⟨rfl, rfl, ⟨t, ht⟩, ⟨t2, ?_⟩⟩
          rw [List.foldr_cons, ← ha, ← hr, ListBlank.cons_head_tail]
      · simp only [hd, ↓reduceIte, Tape.write, Tape.move] at ha hl hr
        obtain ⟨rs', hc, t, ht⟩ := compat_spec hr
        refine ⟨⟨q0, p.a :: p.ls, T.head, rs'⟩, ?_, ?_⟩
        · refine List.mem_filterMap.mpr ⟨(q0, T.head), mem_keys _ _, ?_⟩
          simp [hg, hq', hd, hc]
        · refine ⟨rfl, rfl, ⟨t1, ?_⟩, ⟨t, ht⟩⟩
          rw [List.foldr_cons, ← ha, ← hl, ListBlank.cons_head_tail]

theorem front_sound (tb : Table) : ∀ (d : ℕ) (u v : Cfg Symbol State),
    tb.toMachine.multiStep u d = some v → tb.toMachine.step v = none → v.q ≠ none →
    ∃ p ∈ front tb d, p.Match u := by
  intro d
  induction d with
  | zero =>
    intro u v huv hs hq
    simp only [Machine.multiStep_zero, Option.some.injEq] at huv
    subst huv
    obtain ⟨uq, T⟩ := u
    cases uq with
    | none => exact absurd rfl hq
    | some q =>
      have hg : tb.get q T.head = none := by
        cases hg : tb.get q T.head with
        | none => rfl
        | some m => simp [Machine.step, Table.toMachine, hg, Move.command] at hs
      refine ⟨⟨q, [], T.head, []⟩, ?_, rfl, rfl, ⟨T.left, rfl⟩, ⟨T.right, rfl⟩⟩
      exact List.mem_filterMap.mpr ⟨(q, T.head), mem_keys _ _, by simp [hg]⟩
  | succ d ih =>
    intro u v huv hs hq
    rw [multi_succ_front] at huv
    cases hu : tb.toMachine.step u with
    | none => simp [hu] at huv
    | some u' =>
      simp only [hu, Option.bind_some] at huv
      obtain ⟨p, hp, hm⟩ := ih u' v huv hs hq
      obtain ⟨p', hp', hm'⟩ := pred_sound hu hm
      exact ⟨p', List.mem_flatMap.mpr ⟨p, hp, hp'⟩, hm'⟩

theorem step_q {tb : Table} {w v : Cfg Symbol State} (h : tb.toMachine.step w = some v) :
    v.q ≠ none := by
  obtain ⟨wq, T⟩ := w
  cases wq with
  | none => simp [Machine.step] at h
  | some q =>
    cases hg : tb.get q T.head with
    | none => simp [Machine.step, Table.toMachine, hg] at h
    | some m =>
      simp [Machine.step, Table.toMachine, hg, Move.command] at h
      rw [← h]; simp

def backCheck (tb : Table) (d : ℕ) : Bool :=
  Nat.ble 1 d && Nat.ble d 20 && (front tb d).isEmpty

theorem back_sound {tb : Table} {d : ℕ} (h : backCheck tb d = true) : BackForm tb.toMachine := by
  simp only [backCheck, Bool.and_eq_true, Nat.ble_eq, List.isEmpty_iff] at h
  obtain ⟨⟨h1, h20⟩, he⟩ := h
  refine ⟨d, h20, ?_⟩
  intro u v huv
  cases hs : tb.toMachine.step v with
  | some _ => rfl
  | none =>
    exfalso
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hq : v.q ≠ none := by
      rw [Machine.multiStep_succ] at huv
      cases hw : tb.toMachine.multiStep u d' with
      | none => simp [hw] at huv
      | some w => simp only [hw, Option.bind_some] at huv; exact step_q huv
    obtain ⟨p, hp, _⟩ := front_sound tb _ u v huv hs hq
    rw [he] at hp
    simp at hp

-- ============================================================
-- FAR certificates in reader-pair form
-- ============================================================

def checkB (cert : Certificate) (b : ℕ) : Bool :=
  ((nodes cert).all fun x => b.testBit (nodeId cert x) ==
      (x.isNone || (nodes cert).any fun y => b.testBit (nodeId cert y) && cert.edge x 0 y)) &&
    !((nodes cert).any fun y => b.testBit (nodeId cert y) && cert.edge (some (0, 0)) 0 y)

theorem anyNodes {cert : Certificate} {p : Node cert → Bool} :
    (nodes cert).any p = true ↔ ∃ x, p x = true := by
  constructor
  · intro h
    obtain ⟨x, _, hx⟩ := List.any_eq_true.mp h
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    refine List.any_eq_true.mpr ⟨x, ?_, hx⟩
    rcases x with _ | ⟨q, l⟩ <;> simp [nodes]

def Fset (cert : Certificate) (t : Symbol) (X : Node cert → Bool) : Node cert → Bool :=
  fun x => x.isNone || (nodes cert).any fun y => X y && cert.edge x t y

theorem far_sound {tb : Table} {val b : ℕ} (h1 : checkMachine tb (unpack val) = true)
    (h2 : checkB (unpack val) b = true) : FARForm tb.toMachine := by
  classical
  set C := unpack val with hC
  let e := Fintype.equivFin (Node C → Bool)
  let B : Node C → Bool := fun x => b.testBit (nodeId C x)
  simp only [checkB, Bool.and_eq_true, Bool.not_eq_true'] at h2
  obtain ⟨hfix, hstart⟩ := h2
  have hB : Fset C 0 B = B := by
    funext x
    have := allNodes hfix x
    simp only [beq_iff_eq] at this
    exact this.symm
  let S : State → Symbol → Fin C.dfa.size → (Node C → Bool) → Bool := fun q a l X =>
    !((nodes C).any fun y => X y && C.edge (some (q, l)) a y)
  refine ⟨C.dfa.size, Fintype.card (Node C → Bool), 0, e B, C.dfa.next,
    fun t j => e (Fset C t (e.symm j)), fun q a l j => S q a l (e.symm j),
    C.dfa.blank, ?_, ?_, ?_⟩
  · simp [hB]
  · simpa [S, B] using hstart
  · intro q a s t i j hS
    simp only [Equiv.symm_apply_apply] at hS ⊢
    set r := Fset C t (e.symm j) with hr
    have hacc : ∀ y, r y = true → C.edge (some (q, C.dfa.next s i)) a y = true → False := by
      intro y hy he
      have : (nodes C).any (fun y => r y && C.edge (some (q, C.dfa.next s i)) a y) = true :=
        anyNodes.mpr ⟨y, by simp [hy, he]⟩
      simp [S, this] at hS
    have hnone : r none = true := by simp [hr, Fset]
    have hchk := allFin (allFin (allFin h1 q) a) (C.dfa.next s i)
    unfold checkAt at hchk
    cases hg : tb.get q a with
    | none =>
      simp only [hg] at hchk
      exact (hacc none hnone (by simpa [Certificate.edge, nodeId] using hchk)).elim
    | some m =>
      simp only [hg] at hchk
      refine ⟨m.state, m.write, if m.left then Dir.left else Dir.right, ?_, ?_⟩
      · simp [Table.toMachine, hg, Move.command]
      · cases hd : m.left
        · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
          simp only [S, Equiv.symm_apply_apply, Bool.not_eq_true', Bool.eq_false_iff]
          intro hany
          obtain ⟨y, hy⟩ := anyNodes.mp hany
          simp only [Bool.and_eq_true] at hy
          apply hacc (some (m.state, C.dfa.next m.write (C.dfa.next s i))) ?_ hchk
          simp only [hr, Fset, Option.isNone_some, Bool.false_or]
          exact anyNodes.mpr ⟨y, by simp [hy.1, hy.2]⟩
        · simp only [hd, ↓reduceIte] at hchk ⊢
          simp only [S, Equiv.symm_apply_apply, Bool.not_eq_true', Bool.eq_false_iff]
          intro hany
          obtain ⟨y, hy⟩ := anyNodes.mp hany
          simp only [Bool.and_eq_true] at hy
          obtain ⟨hyF, hye⟩ := hy
          have h' := allFin (allFin hchk i) s
          have hbeq : Nat.beq (C.dfa.next s i).val (C.dfa.next s i).val = true := by simp
          simp only [hbeq, ↓reduceIte] at h'
          have h'' := allNodes h' y
          have hye' : (C.edgeRow (some (m.state, i)) s).testBit (nodeId C y) = true := hye
          simp only [hye', ↓reduceIte] at h''
          simp only [Fset, Bool.or_eq_true] at hyF
          rcases hyF with hyn | hyany
          · cases y with
            | some _ => simp at hyn
            | none =>
              have h3 := allNodes h'' none
              have hen : (C.edgeRow none m.write).testBit (nodeId C none) = true := by
                have := edge_none C m.write none
                simpa [Certificate.edge] using this
              simp only [hen, Bool.not_true, Bool.false_or] at h3
              exact hacc none hnone h3
          · obtain ⟨z, hz⟩ := anyNodes.mp hyany
            simp only [Bool.and_eq_true] at hz
            have h3 := allNodes h'' z
            have hz2 : (C.edgeRow y m.write).testBit (nodeId C z) = true := hz.2
            simp only [hz2, Bool.not_true, Bool.false_or] at h3
            exact hacc z hz.1 h3

-- ============================================================
-- Residual tables
-- ============================================================

def entry (z : ℕ) : Machine4 := fun r s =>
  let k := z / 17 ^ (2 * r.val + s.val) % 17
  if k = 16 then none
  else some (some (Fin.ofNat 4 (k / 4)),
    .write (Fin.ofNat 2 (k / 2)) (if k % 2 = 0 then .left else .right))

def residuals : List ℕ :=
  [192926630, 1689441169, 3325136085, 3475567181, 3475567351, 4684022874, 4953712200, 4972106404, 4972170205, 5435078199, 5440806757, 5537278425, 6695802976]

def decodeD (k : ℕ) : Option (Option State × Stmt Symbol) :=
  if k = 16 then none
  else some (some (Fin.ofNat 4 (k / 4)),
    .write (Fin.ofNat 2 (k / 2)) (if k % 2 = 0 then .left else .right))

def digitOf : Option Move → ℕ
  | none => 16
  | some m => 4 * m.state.val + 2 * m.write.val + (if m.left then 0 else 1)

theorem decode_digit (o : Option Move) :
    decodeD (digitOf o) = match o with | none => none | some m => m.command := by
  rcases o with _ | ⟨q, w, l⟩
  · rfl
  · fin_cases q <;> fin_cases w <;> cases l <;> rfl

def resMatch (tb : Table) (z : ℕ) : Bool :=
  (List.finRange 4).all fun q => (List.finRange 2).all fun a =>
    Nat.beq (digitOf (tb.get q a)) (z / 17 ^ (2 * q.val + a.val) % 17)

theorem resMatch_sound {tb : Table} {z : ℕ} (h : resMatch tb z = true) :
    tb.toMachine = entry z := by
  funext q a
  have hq := allFin (allFin h q) a
  have he : digitOf (tb.get q a) = z / 17 ^ (2 * q.val + a.val) % 17 := Nat.eq_of_beq_eq_true hq
  change _ = decodeD (z / 17 ^ (2 * q.val + a.val) % 17)
  rw [← he, decode_digit]
  rfl

-- ============================================================
-- Certificates and the search tree
-- ============================================================

inductive Cert where
  | back (d : ℕ)
  | far (val b : ℕ)
  | resid (z : ℕ)
  deriving DecidableEq

def checkCert (tb : Table) : Cert → Bool
  | .back d => backCheck tb d
  | .far val b => checkMachine tb (unpack val) && checkB (unpack val) b
  | .resid z => residuals.contains z && resMatch tb z

def Goal (M : Machine4) : Prop := BackForm M ∨ FARForm M

structure Good (M : Machine4) : Prop where
  live : ∃ q t, M.multiStep (Machine.init []) 107 = some ⟨some q, t⟩
  used : UsedHyp M
  form : FormHyp M
  loop : NoRepeatHyp M
  nres : ∀ z ∈ residuals, M ≠ entry z

theorem checkCert_sound {M : Machine4} {tb : Table} {c : Cert} (hG : Good M)
    (hM : M = tb.toMachine) (h : checkCert tb c = true) : Goal M := by
  subst hM
  cases c with
  | back d => exact Or.inl (back_sound h)
  | far val b =>
    simp only [checkCert, Bool.and_eq_true] at h
    exact Or.inr (far_sound h.1 h.2)
  | resid z =>
    simp only [checkCert, Bool.and_eq_true, List.contains_iff_mem] at h
    exact (hG.nres z h.1 (resMatch_sound h.2)).elim

def moves16 : List Move :=
  [⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 1, true⟩,
   ⟨1, 0, false⟩, ⟨1, 0, true⟩, ⟨1, 1, false⟩, ⟨1, 1, true⟩,
   ⟨2, 0, false⟩, ⟨2, 0, true⟩, ⟨2, 1, false⟩, ⟨2, 1, true⟩,
   ⟨3, 0, false⟩, ⟨3, 0, true⟩, ⟨3, 1, false⟩, ⟨3, 1, true⟩]

theorem mem_moves16 (m : Move) : m ∈ moves16 := by
  obtain ⟨q, a, d⟩ := m
  fin_cases q <;> fin_cases a <;> cases d <;> simp [moves16]

inductive StepResult where
  | rep
  | done
  | missing (q : State) (a : Symbol) (rem : ℕ) (cur : HistItem) (prev : List HistItem)

def stepLoop (tb : Table) : ℕ → HistItem → List HistItem → StepResult
  | 0, _, _ => .done
  | rem + 1, cur, prev =>
    match tb.get cur.c.state cur.c.head with
    | none => .missing cur.c.state cur.c.head (rem + 1) cur prev
    | some m =>
      let nc := cur.c.move m
      let nstep := cur.step + 1
      let npos := if m.left then cur.pos - 1 else cur.pos + 1
      let ncur : HistItem := ⟨nstep, npos, nc⟩
      let nprev := cur :: prev
      if (Nat.beq nstep 6 || Nat.beq nstep 12 || Nat.beq nstep 24 || Nat.beq nstep 48 ||
          Nat.beq nstep 107) && findRep tb ncur nprev then
        .rep
      else
        stepLoop tb rem ncur nprev

def checkMoves (f : Move → List Cert → Option (List Cert)) :
    List Move → List Cert → Option (List Cert)
  | [], certs => some certs
  | m :: ms, certs =>
    match f m certs with
    | none => none
    | some rest => checkMoves f ms rest

def checkTree : ℕ → Table → ℕ → HistItem → List HistItem → List Cert → Option (List Cert)
  | 0, _, _, _, _, _ => none
  | fuel + 1, tb, rem, cur, prev, certs =>
    match stepLoop tb rem cur prev with
    | .rep => some certs
    | .done =>
      match certs with
      | [] => none
      | c :: rest => if checkCert tb c then some rest else none
    | .missing q a rem' cur' prev' =>
      checkMoves (fun m rest =>
        if isTotal (tb.set q a m) then
          (if backCheck (tb.set q a m) 1 then some rest else none)
        else checkTree fuel (tb.set q a m) rem' cur' prev' rest) moves16 certs

theorem checkMoves_each {f : Move → List Cert → Option (List Cert)} {ms : List Move}
    {a b : List Cert} (h : checkMoves f ms a = some b) {m : Move} (hm : m ∈ ms) :
    ∃ x y, f m x = some y := by
  induction ms generalizing a with
  | nil => simp at hm
  | cons head tail ih =>
    unfold checkMoves at h
    cases hh : f head a with
    | none => simp [hh] at h
    | some mid =>
      simp only [hh] at h
      rcases List.mem_cons.mp hm with rfl | ht
      · exact ⟨a, mid, hh⟩
      · exact ih h ht

theorem stepLoop_sound {M : Machine4} {tb : Table} (hm : Matches M tb) (hL : NoRepeatHyp M)
    {rem : ℕ} {cur : HistItem} {prev : List HistItem}
    (hsum : cur.step + rem = 107) (hv : HistValid M (cur :: prev)) (hc : Cov M tb cur.step) :
    match stepLoop tb rem cur prev with
    | .rep => False
    | .done => Cov M tb 107
    | .missing q a rem' cur' prev' =>
      tb.get q a = none ∧ cur'.c.state = q ∧ cur'.c.head = a ∧
      cur'.step + rem' = 107 ∧ 0 < rem' ∧
      HistValid M (cur' :: prev') ∧ Cov M tb cur'.step := by
  induction rem generalizing cur prev with
  | zero =>
    simp only [stepLoop]
    rw [show (107 : ℕ) = cur.step by omega]
    exact hc
  | succ rem ih =>
    unfold stepLoop
    cases ht : tb.get cur.c.state cur.c.head with
    | none =>
      exact ⟨ht, rfl, rfl, hsum, Nat.succ_pos _, hv, hc⟩
    | some m =>
      simp only [ht]
      have ⟨hcur_le, hcur_run⟩ := hv cur (List.mem_cons_self ..)
      let ncur : HistItem :=
        ⟨cur.step + 1, if m.left then cur.pos - 1 else cur.pos + 1, cur.c.move m⟩
      have hncur_run : M.multiStep (Machine.init []) (cur.step + 1) = some ncur.c.view := by
        rw [Machine.multiStep_succ, hcur_run]
        exact step_move hm cur.c m ht
      have hnv : HistValid M (ncur :: cur :: prev) := by
        intro h hh
        rcases List.mem_cons.mp hh with rfl | hh'
        · exact ⟨by dsimp [ncur]; omega, hncur_run⟩
        · exact hv h hh'
      have hnc : Cov M tb ncur.step := by
        intro i hi
        by_cases hlt : i < cur.step
        · exact hc i hlt
        · have hi' : i = cur.step := by dsimp [ncur] at hi; omega
          subst hi'
          exact ⟨cur.c, hcur_run, by simp [ht]⟩
      by_cases hrep : ((Nat.beq (cur.step + 1) 6 || Nat.beq (cur.step + 1) 12 ||
          Nat.beq (cur.step + 1) 24 || Nat.beq (cur.step + 1) 48 ||
          Nat.beq (cur.step + 1) 107) && findRep tb ncur (cur :: prev)) = true
      · rw [if_pos hrep]
        simp only [Bool.and_eq_true] at hrep
        exact findRepAux_sound hm hL (by dsimp [ncur]; omega) hv hrep.2
      · rw [if_neg hrep]
        exact ih (by dsimp [ncur]; omega) hnv hnc

def TreeOK (tb : Table) (rem : ℕ) (cur : HistItem) (prev : List HistItem) : Prop :=
  ∀ M : Machine4, Good M → Matches M tb → cur.step + rem = 107 →
    HistValid M (cur :: prev) → Cov M tb cur.step → Goal M

theorem total_ok {tb : Table} (h : isTotal tb = true) (hb : backCheck tb 1 = true)
    (rem : ℕ) (cur : HistItem) (prev : List HistItem) : TreeOK tb rem cur prev := by
  intro M hG hm _ _ _
  have hM := eq_toMachine hm hG.form (hn_of_total h)
  subst hM
  exact Or.inl (back_sound hb)

theorem missing_defined {M : Machine4} (hG : Good M) {cur : HistItem} {rem : ℕ}
    (hsum : cur.step + rem = 107) (hpos : 0 < rem)
    (hrun : M.multiStep (Machine.init []) cur.step = some cur.c.view) :
    ∃ m : Move, M cur.c.state cur.c.head = m.command := by
  rcases hG.form cur.c.state cur.c.head with hMnone | ⟨q', ⟨w, d⟩, hMsome⟩
  · have hnone_next : M.multiStep (Machine.init []) (cur.step + 1) = none := by
      rw [Machine.multiStep_succ, hrun]
      simp [Machine.step, Position.view, hMnone]
    have h107 := Machine.multiStep_eq_none_mono hnone_next (by omega : cur.step + 1 ≤ 107)
    obtain ⟨q0, t0, hrun107⟩ := hG.live
    rw [h107] at hrun107
    contradiction
  · refine ⟨⟨q', w, match d with | .left => true | .right => false⟩, ?_⟩
    cases d <;> simpa [Move.command] using hMsome

theorem checkTree_sound {fuel : ℕ} {tb : Table} {rem : ℕ} {cur : HistItem}
    {prev : List HistItem} {a b : List Cert}
    (hCheck : checkTree fuel tb rem cur prev a = some b) : TreeOK tb rem cur prev := by
  induction fuel generalizing tb rem cur prev a b with
  | zero => simp [checkTree] at hCheck
  | succ fuel ih =>
    intro M hG hm hsum hv hc
    have hstep := stepLoop_sound hm hG.loop hsum hv hc
    unfold checkTree at hCheck
    revert hstep hCheck
    cases stepLoop tb rem cur prev with
    | rep => intro hstep; exact hstep.elim
    | done =>
      intro hstep hCheck
      cases a with
      | nil => simp at hCheck
      | cons c rest =>
        simp only at hCheck
        split at hCheck
        · rename_i hcert
          exact checkCert_sound hG (eq_toMachine hm hG.form (hn_of_cov hG.used hstep)) hcert
        · contradiction
    | missing q a' rem' cur' prev' =>
      intro hstep hCheck
      obtain ⟨hnone, hq_eq, ha_eq, hsum', hrem_pos, hv', hc'⟩ := hstep
      have hrun := (hv' cur' (List.mem_cons_self ..)).2
      obtain ⟨m, hmc⟩ := missing_defined hG hsum' hrem_pos hrun
      rw [hq_eq, ha_eq] at hmc
      have hm' : Matches M (tb.set q a' m) := matches_set hm hmc
      obtain ⟨x, y, hxy⟩ := checkMoves_each hCheck (mem_moves16 m)
      split at hxy
      · rename_i htot
        split at hxy
        · rename_i hb
          exact total_ok htot hb rem' cur' prev' M hG hm' hsum' hv' (cov_set hc' q a' m)
        · contradiction
      · exact ih hxy M hG hm' hsum' hv' (cov_set hc' q a' m)

theorem branch_one {tb : Table} {rem : ℕ} {cur : HistItem} {prev : List HistItem}
    {q : State} {a : Symbol} {rem' : ℕ} {cur' : HistItem} {prev' : List HistItem}
    (hsl : stepLoop tb rem cur prev = .missing q a rem' cur' prev')
    (hChildren : ∀ m ∈ moves16, TreeOK (tb.set q a m) rem' cur' prev') :
    TreeOK tb rem cur prev := by
  intro M hG hm hsum hv hc
  have hstep := stepLoop_sound hm hG.loop hsum hv hc
  rw [hsl] at hstep
  obtain ⟨hnone, hq_eq, ha_eq, hsum', hrem_pos, hv', hc'⟩ := hstep
  have hrun := (hv' cur' (List.mem_cons_self ..)).2
  obtain ⟨m, hmc⟩ := missing_defined hG hsum' hrem_pos hrun
  rw [hq_eq, ha_eq] at hmc
  exact hChildren m (mem_moves16 m) M hG (matches_set hm hmc) hsum' hv' (cov_set hc' q a m)

def baseTable : Table := (Table.empty.set 0 0 ⟨1, 0, false⟩).set 1 0 ⟨2, 1, true⟩
def h0 : HistItem := ⟨0, 128, startPos⟩
def h1 : HistItem := ⟨1, 129, startPos.move ⟨1, 0, false⟩⟩


def cur2 : HistItem := ⟨2, 128, ⟨2, [], 0, [1]⟩⟩
def prev2 : List HistItem := [⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩]

theorem finish_group (group : List Move)
    (hch : ∀ m ∈ group, TreeOK (baseTable.set 2 0 m) 105 cur2 prev2)
    (M : Machine4)
    (hA : M 0 0 = some (some 1, .write 0 .right))
    (hB : M 1 0 = some (some 2, .write 1 .left))
    (hg : ∃ m ∈ group, M 2 0 = m.command)
    (hG : Good M) : Goal M := by
  have hm : Matches M baseTable := by
    intro q a m hget
    fin_cases q <;> fin_cases a <;>
      simp [baseTable, Table.set, Table.empty, Table.get] at hget <;> subst hget
    · exact hA
    · exact hB
  have hrun1 : M.multiStep (Machine.init []) 1 = some h1.c.view := by
    rw [Machine.multiStep_one]
    exact step_move hm startPos ⟨1, 0, false⟩ rfl
  have hv : HistValid M [h1, h0] := by
    intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · exact ⟨by decide, hrun1⟩
    · exact ⟨by decide, rfl⟩
  have hc : Cov M baseTable h1.step := by
    intro i hi
    have : i = 0 := by simp [h1] at hi; omega
    subst this
    exact ⟨startPos, rfl, by decide⟩
  have hstep := stepLoop_sound hm hG.loop (rem := 106) (cur := h1) (prev := [h0]) rfl hv hc
  have hsl : stepLoop baseTable 106 h1 [h0] = .missing 2 0 105 cur2 prev2 := rfl
  rw [hsl] at hstep
  obtain ⟨_, _, _, hsum', _, hv', hc'⟩ := hstep
  obtain ⟨m, hmem, hmc⟩ := hg
  exact hch m hmem M hG (matches_set hm hmc) hsum' hv' (cov_set hc' 2 0 m)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_0 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, none, none, some ⟨0, 0, false⟩⟩ 104 ⟨3, 129, ⟨3, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_1 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, none, none, some ⟨0, 0, true⟩⟩ 104 ⟨3, 129, ⟨3, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 3, .far 930193253300190916984565356097000316278430666719556758587209391358686971629565922492023135166135286276 6454, .far 567916026400768 16, .far 930241913755094689313876671136968990102595566427955746458280367994031321169347226918083566976007944708 6454, .back 2, .back 2, .back 2, .back 2, .back 4]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_2 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, none, none, some ⟨0, 1, false⟩⟩ 104 ⟨3, 129, ⟨3, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_3 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, none, none, some ⟨0, 1, true⟩⟩ 104 ⟨3, 129, ⟨3, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .back 2, .back 2, .back 2, .back 6, .back 2, .back 2, .back 2, .back 2, .back 2, .back 3, .back 6, .back 2, .back 2, .back 2, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_4 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, none, none, some ⟨1, 0, false⟩⟩ 104 ⟨3, 129, ⟨3, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_5 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, none, none, some ⟨1, 0, true⟩⟩ 104 ⟨3, 129, ⟨3, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .back 2, .back 2, .back 1, .far 537795851836873713052599612935689596126512155217087494683170516467339681482026744732988326663430355460 7654, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .far 3968880040054578886987062544030079368541726726795083302974611727575783668183814408158693148657590135045076724799592326410466067504959052353046210877338660454789697672313828934 117932, .far 3969483874042550333603408508374431894014527133080274726496437081095894551173737904546821741521727077719276215208891690768747542189346775274471613510179982850589535093274965574 117932, .far 3968880979859674966586470482582173516751483675720405229667254370802851066652416381531730068885111371000832946066983633473134424481062033792046079115100307782882984424268363334 65708]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_6_0 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, some ⟨0, 0, false⟩, none, some ⟨1, 1, false⟩⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨3, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .far 469678024263002803969059354250323281736573942133012185812346645526362709266128916711244908104403082735934214271772807517825600011637015783968799841768555897239563654411920132301436035091507222607599486051335103380711325516250853145862065358399950488076288121197512 2096854]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_6_1 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, some ⟨0, 0, true⟩, none, some ⟨1, 1, false⟩⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨3, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .back 2, .far 4217239420481885636210253519080068745194535366561121871288367904053907898313211358786047095768889284 8182, .far 4217239420481885636211242727286062161636018084173758561312102953426084323759618448201477456224335812 8182, .far 7759266745884737787867324976944749980561965668238904965976663703571552403641726663781406671196789609640029473557332928654577157834032995905871013019777790450302531555816006 131054, .far 4156413851202603902963932439646920258343398782153898017620993879776068726251338188098622763833505732 4150, .far 4184799116527889978398788418260149797151486994343337812769500198473383571476796572661119116476692420 4150]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_6_2 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, some ⟨0, 1, false⟩, none, some ⟨1, 1, false⟩⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨3, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_6_3 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, some ⟨0, 1, true⟩, none, some ⟨1, 1, false⟩⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨3, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .back 2, .far 176489337327616 28]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_6_4 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, some ⟨1, 0, false⟩, none, some ⟨1, 1, false⟩⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨3, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_6_5 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, some ⟨1, 0, true⟩, none, some ⟨1, 1, false⟩⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨3, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_6_6 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, some ⟨1, 1, false⟩, none, some ⟨1, 1, false⟩⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨3, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_6_7 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, some ⟨1, 1, true⟩, none, some ⟨1, 1, false⟩⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨3, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1, .back 1, .back 1, .back 1, .back 1, .back 3]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_6_8 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, some ⟨2, 0, false⟩, none, some ⟨1, 1, false⟩⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨3, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_6_9 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, some ⟨2, 0, true⟩, none, some ⟨1, 1, false⟩⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨3, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 94198696869611080628851069788616467803249049922 256, .back 1, .back 1, .far 150376499122176 16, .far 158897689071616 16, .back 1, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_6_10 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, some ⟨2, 1, false⟩, none, some ⟨1, 1, false⟩⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨3, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_6_11 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨1, 1, false⟩⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨3, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .back 2, .back 2, .back 2, .far 1962460461133904581120051055661515031743208087488544096777926504367124838092914519920848576491914231516697526576357239838501998870109179710437386731445945091684096991866438 130918, .back 2, .back 2, .back 2, .back 2, .back 3, .back 2, .back 2, .far 4217239420481885636210253519080068745194535366561121871288367904053927000347273875294620221100275652 8182, .back 1, .back 1, .back 1, .far 4217239420481885636211242727286062161636018084173758561312102953426103425793680964710050581555722180 8182]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_6_12 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, some ⟨3, 0, false⟩, none, some ⟨1, 1, false⟩⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨3, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_6_13 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, some ⟨3, 0, true⟩, none, some ⟨1, 1, false⟩⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨3, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 3, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_6_14 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, some ⟨3, 1, false⟩, none, some ⟨1, 1, false⟩⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨3, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_6_15 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, some ⟨3, 1, true⟩, none, some ⟨1, 1, false⟩⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨3, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1]) (b := []) ?_
  decide +kernel

private theorem tv_14_6 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, none, none, some ⟨1, 1, false⟩⟩ 104 ⟨3, 129, ⟨3, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine branch_one (q := 2) (a := 1) (rem' := 102) (cur' := ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩) (prev' := [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨3, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩]) rfl ?_
  intro m hm
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tv_14_6_0
  · exact tv_14_6_1
  · exact tv_14_6_2
  · exact tv_14_6_3
  · exact tv_14_6_4
  · exact tv_14_6_5
  · exact tv_14_6_6
  · exact tv_14_6_7
  · exact tv_14_6_8
  · exact tv_14_6_9
  · exact tv_14_6_10
  · exact tv_14_6_11
  · exact tv_14_6_12
  · exact tv_14_6_13
  · exact tv_14_6_14
  · exact tv_14_6_15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_7 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, none, none, some ⟨1, 1, true⟩⟩ 104 ⟨3, 129, ⟨3, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .back 2, .back 2, .far 961688436690374207900755483618927430992116760682639723578540695392566338929916079581576309284357762758831473982719543510810537824012819047616072531878086317862085907771676996567824010402066709867128317818357934383062440978001103206742309217020640806706348032123197512 2096724, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 1, .back 1, .back 2, .back 2, .back 1, .back 1, .back 1, .back 1, .far 532280509244592254624258598426443739254501251819596951074793079081663577082019024178771197290218527364 4146, .far 3957890261473498558569322452701635193653039501819311146372946732243429961043145905884182785646486150560338689438418029156195158281458003927150628772359936622183279998064916038 117932, .far 3968880040054578886987062544030079368541726726795083302974611727575783668183814408160141353922044150185165723839354374935864929226978055154069070583300908468053007128515835462 117932, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_8 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, none, none, some ⟨2, 0, false⟩⟩ 104 ⟨3, 129, ⟨3, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 123696335928356665182815311530362343011337557128038760733616262704199562866744296253389629409064362908547716205020635879530210603308424286978361072082643258079728113829240390 117450, .back 4, .far 123696335928356665182815311530362343011337557128038760733616262704199562866744296253389629409064362908547716205020635879521242829261718480670450458294680197837712799820635718 117450, .back 2, .far 123696335928356665182815311530362343011337557128038760733616262704199562866744296253389629409064362908547716205020635879530210603308424286978361072082643258079728113829240390 117450, .back 4, .back 2, .far 183045214849662431578590645775993744501228175682 264, .back 2, .back 2, .far 123696807679060166898755889775266934126803423306660356969166071673523867814058037306674482592680538845830036843711788827032097737837068248215183929328690838909436587697733190 121550, .far 123696807679060166898755889775266934126803423306660356969166071673523867814058037306674482592680538845830036843711788827032097737837068248215183929328690838909436587697733190 121550, .back 4, .back 3, .far 183045214891533273169210837922348307514439762242 264, .far 183045214891533273169210837922348307514439762242 264, .far 183045216252662740853003377549648357964779618626 264, .far 183045214891533273169791122315763329518298726722 264, .far 123714262255273428812834136110292585952876921616936141540985876042752048174627741112783836614874579602013816709848066675612269769423768148997924397909596102271630875374353990 101070, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .far 123714262255274966527510018153550803992931703450373579679030979398272459255725955497384787820237576975474849357136241756904491783498904313006669745104972923660996963164192326 117486, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .far 123715677491182736890841228291595714315501167340096664146059821885490311216438106616612539199912464396549286448790256993008353145762610932182023475392545236137167210845011526 101070, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .far 1876881892100124531827387042492001624555473340067888659104157722654006740515514482220638288165534644429039238232776917947400199536349075420723748162018697475099535753405432642670436839332367320355579819688524719929327659791338083561042129195521370721615872083786312 1466716, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .far 123695392437752162267296961934591153600689620906036075799049008239419201845910253083761620396117211898383873440989059265755878499055361033594863492568501771778538849071750726 117450, .far 123695392437752162267296961934591153600689620906036075799049008239419201845910252823021015451862919117804888498544853603790873867368986089919703046501371038183161981310033478 117450, .far 123715677485783875582245549497589907889411314187152039205456265980738473374690658732261696904845975245888555638030756250437632003320849310302868214462249864139865051764842054 117450, .far 123696807673659767875484341724684966544954600170724872217502245561497056688431036291677377097862286284386570567384904689826372552326638695104792697719124193637993022732852806 117450, .far 123696335928356665182815311530362343011337557128038760733616262704199562866744296253389629409064362908547716205020635879527217447955475490802630945203702701286187782407937606 117450, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_9 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, none, none, some ⟨2, 0, true⟩⟩ 104 ⟨3, 129, ⟨3, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 3, .back 3, .back 3, .back 3, .back 3, .back 1, .back 1, .far 73135779483648 16, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_10 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, none, none, some ⟨2, 1, false⟩⟩ 104 ⟨3, 129, ⟨3, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 33289833793190725212389439466275060396904447936410531444042715209796383459262401726650892249131399684 6454, .back 2, .far 16680398849430024309099399541115989077908049727690444487225192887307496642094840654623216931033849988 6326, .back 1, .back 1, .back 1, .back 1, .back 1, .resid 4684022874, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 2, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_11 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, none, none, some ⟨2, 1, true⟩⟩ 104 ⟨3, 129, ⟨3, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 1, .back 2, .back 2, .back 1, .back 1, .far 72722456514560 16, .far 72722456514560 16, .far 72722456514560 16, .far 960962612309682827637823407854264307566477058668986725288373099923932596525963069348308569915488680579067008100794165996917114478654115783007957454253479440263347318486866730235714175754036095269143754372588800571632038542751308012509459194500981160266432512063786312 2064140, .far 72654742687744 16, .far 72654742687744 16, .far 537795851836873713052599612935689596126512155217087494683170516467339681482026744732988326663430355460 7654, .back 1, .back 1, .back 1, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_12 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, none, none, some ⟨3, 0, false⟩⟩ 104 ⟨3, 129, ⟨3, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 3, .back 3, .back 2, .far 265872616178152664281902293919308256343651769402046572329487338213632828273190581264212508872055733124 6582, .far 265864506102375652076433200321267643825466637257585912662660799070143202454414032509592327213121813380 6582, .back 2, .back 3, .back 3, .resid 5435078199, .back 1, .back 1, .resid 5440806757, .back 1, .back 3, .back 1, .back 1, .back 1, .back 1, .back 2, .resid 5537278425, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_13 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, none, none, some ⟨3, 0, true⟩⟩ 104 ⟨3, 129, ⟨3, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_14 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, none, none, some ⟨3, 1, false⟩⟩ 104 ⟨3, 129, ⟨3, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .far 265864506102013118192833963341903984603970996865853647204665035306332064658265168484737556581896436228 6454, .back 2, .back 2, .far 265864506102013118192833963341903984603970996865853647204665035306332064658265096763795529273857554948 6454, .back 2, .back 2, .far 265864506102013118192833963341903984603970996865853647204665035306332064658265168484737556581896436228 6454, .back 2, .back 2, .far 265864506102254817285729119649991500376570351794142468893952546297008130151035244000285647802405501444 6454, .back 2, .back 2, .far 265864506102013118192833963341903984603970996865853647204665035306332064658265096763795529273857554948 6454, .far 265864506102254817285729119649991500376570351794142468893952546297008096609668778982247481416733440516 6454, .far 265864506102254817285729119649991500376570351794142468893952546297008130151035244000285647802405501444 6454, .back 3, .back 3, .back 2, .back 2, .back 4, .back 4, .far 132875485491532738275736646559913721893104135111309749789155271322017446036060717564911463644738363524 5494, .back 1, .far 265815845647351044956417804610022826552405452085743481022881569661663766171921536512375771493264538116 6454, .back 1, .back 1, .back 1, .back 1, .far 1461685619159563222353722024412616768677888393538 256, .far 567916026269696 16, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .far 567916027187200 16, .back 1, .far 1978692273411533781745882614698833148741577284520912901111612875016491051165482417004021000019055405409496435671578961642544571496684575619437125914354104518189388028856751686 117932, .back 3, .back 1, .back 1, .far 265864506102254817285729119649991500376570351794142468893952546297008115711702840938436203303137196548 6454, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 2, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 2, .back 3, .back 3, .back 2, .back 2, .far 265864505112980430064054651196173104792529041277022041514315479095930620241380929310868219728681252804 7542, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_14_15 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, none, none, some ⟨3, 1, true⟩⟩ 104 ⟨3, 129, ⟨3, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 22858351068427408868894295821731507241294496066 264, .far 2076195246642192147788101701317327422371536997922713571665258061419166320502190966036036751980501636 4146, .far 354129727983616 16, .far 22880651898696531222270447405847807460742529346 264, .back 2, .back 2, .back 2, .back 2, .back 3, .back 3, .far 205568966333448486383681298564455683629201228098 264, .far 283967140139008 16, .far 73135779024896 16, .far 354129727983616 16, .far 283967140139008 16, .far 847191988244480 16, .far 283967140139008 16, .back 2, .back 2, .far 535719672437958588452511651837292791471118326421356828190781992024536483908567962118366007514928003588 7654, .far 535719672437958588452510751932617430929773220337959038205736961986691622068541318941798784438861052420 7654, .far 535719672437958588452511644967791403612760053001496145302314802487279092856161452941561096889222314500 7654, .back 2, .back 2, .back 2, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 2, .back 1, .back 1, .back 4, .back 4, .back 4, .back 1, .back 1, .back 1, .back 1, .back 5, .back 1, .back 1, .far 79251812454400 16, .far 79251812454400 16, .back 3, .far 79251812454400 16, .far 79251812454400 16, .far 23549676764567212957383925409373905619573014850 264, .back 1]) (b := []) ?_
  decide +kernel

private theorem tv_14 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, false⟩, none, none, none⟩ 105 ⟨2, 128, ⟨2, [], 0, [1]⟩⟩ [⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine branch_one (q := 3) (a := 1) (rem' := 104) (cur' := ⟨3, 129, ⟨3, [1], 1, []⟩⟩) (prev' := [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩]) rfl ?_
  intro m hm
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tv_14_0
  · exact tv_14_1
  · exact tv_14_2
  · exact tv_14_3
  · exact tv_14_4
  · exact tv_14_5
  · exact tv_14_6
  · exact tv_14_7
  · exact tv_14_8
  · exact tv_14_9
  · exact tv_14_10
  · exact tv_14_11
  · exact tv_14_12
  · exact tv_14_13
  · exact tv_14_14
  · exact tv_14_15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_0 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨0, 0, false⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .back 2, .back 2, .back 2, .far 960962154088749616079817113882969010566813204732927288833890657467219610568892590511390083813989325406549070331836103593873977912118495170250755785336310719124459663583581627024033659340808718675493438793811581549847910283123806743991867365080754792351924224086922312 1078088, .far 533059076519185426522168246679378564525340624062424872100070684656757852304293428582629860921281878660 4594, .resid 1689441169, .far 7729078731994588612269278725768232891348268568915475376723796271915770277985553069131536426365496669025700597275182260613305762156139603386564977233178674474282426160895558 109740, .far 3965619336519533075258713156486620916891862494043590324400746615791952937813698004988069743471287827553909632729917615836781147616837042709418484283073619196552850278393574982 126124, .far 3957769494675932387296372922776246718269540035312584412179419245276380206825214340153492647257474624700492496622922106287372059293364682206983628864274308587658906734118819398 109740, .far 532280509244592254624258598372880581538615958655886893716244592836285288278152050304238377163663874692 4594, .far 182710702395584705516556374512967941208067277122 264, .far 283745942835200 16, .far 531501941969998965631220860966906575309440952083190479334791900268498941565072262320634907838048639620 4594, .resid 3325136085, .far 283745942835200 16, .far 72639710302208 16, .far 73120746639360 16, .far 72639710302208 16, .resid 4972170205, .far 22858351068386519375152889104198914945412235586 264, .far 531501997402235843673077286044820845048702562108414073970791806108438914726786300650737545397292513796 7590, .back 5, .back 4, .far 531501997402235843673077286044820845048702562108414073970791806108438914726786300650737545397292513796 7590, .back 2, .far 531501965722251513656828793964212016917555746361701917509437951778904957545793551118971667030103569412 4404, .far 531501965722251513656828793964212016917555746361701917509437951778904957545793551118971667030103569412 4404, .far 531501997402235843673077286044820845048702562015314969863189057963169332827405018866538837853077518852 7590, .far 531501997402235843673077286044820845048702562015314969863189057963169332827405018866538837853077518852 7590, .resid 4972106404, .far 2076195246642192147788101648487908414556612598343461386943029293431362627066222293980006423503837828 4466, .far 531501997402235843673077286044820845048702562108414073970791806108438914726786300650737545397292513796 7590, .far 531501997402235843673077286044820845048702562108414073970791806108438914726786300650737545397292513796 7590, .far 3957286427485527111805477507569384677388197696606065460292278985427357941834205599651486714467267567383723656300093111076780834907888876664540419271081712654835310042769481286 117450, .far 354123285532672 16, .far 354123285532672 16, .far 354123285532672 16, .resid 4953712200, .far 354123285532672 16, .back 3, .back 8, .back 3, .back 2, .far 531501965722251513656828793964212016917555746361701917509437951778904976723032184698618850561161704452 4404, .far 531501965722251513656828793964212016917555746361701917509437951778904976723032184698618850561161704452 4404, .far 531501997402235843673077286044820845048702562015314969863189057963169352079848794475257302459493661188 7590, .far 531501997402235843673077286044820845048702562015314969863189057963169352079848794475257302459493661188 7590, .far 536173393145266913888947886471586318631861413949194700021995340712476711177016977954654335542816160452 6452, .far 802962445905860425000253542680168195694449268228129681285121536542340483603149330059336586501354961604 6436, .far 1461529556906314653900892778530526403797606989890 256]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_1 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨0, 0, true⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_2_0 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨0, 0, false⟩, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨0, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨0, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_2_1 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨0, 0, true⟩, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨0, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨0, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_2_2 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨0, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨0, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨0, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .back 2, .back 2, .back 2, .far 960962154090497596055308579345582697957578926338930248083463713390584819015535462504512545952141566323222232565187863917661796551886818473833570489611777127419633870331731104164358044301765977323678513812228678831553971831848990556539304765387521907138494464086922312 1712968, .far 3968880040054578886987062544030079368541726726968428043324579578257273791827277987306926959312113107638499466790044294125466697487048938452941815359179323703784735376342513222 116908, .far 7729078731994588773162973881957649536011431156551559433500482297804667888512973169667937293166403903257702823591731061164089140668198569478983809219495864351110999269439046 116908, .far 3965619336519533075258713156483499168341637356652745678032270267993149884246614163427291807037300528977209143952998924397880105508808397292244762931648256762694591007603816006 116908, .far 3957890261473498558569322452701635193653039501992655886722914582924920084686609485032416607380291723010997676519382452525268175824990378714777442822783615320589251680603731526 116908, .far 3957890261473498558569322452701635193653039501992655886722914582924920084686609485032416607349938447906684558315829248799030762411965598014465087927736362079090935529309468230 116908, .far 182733003225853827869932526097084241427515310402 264, .far 283745942835200 16, .far 283745942835200 16, .far 72639710302208 16, .far 73120746639360 16, .far 72639710302208 16, .back 2, .far 22880651898655641728529040688315215164860268866 264]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_2_3 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨0, 1, true⟩, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨0, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨0, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 531501997402235371604539999247707145138388521882023407261434322264435678938336568374186183339897010692 8102, .back 5, .back 5, .far 531501997402235371604539999247707145138388521882023407261434322264435678938336568374186183339897010692 8102, .back 2, .back 2, .back 2, .far 3968880040054578886987062544030079368541726726969390540815157265564100270005034334456972309160126760939401054266881889669346275281277668289266456830817198511150349202893043270 116908, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_2_4 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 0, false⟩, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨0, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨0, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .far 3957769494445566912370758382200966777530261105346769383545261096612050787528250559315648511869680787695144798032413617562499433039236852375882539241543288058004981036654485062 109740, .far 1832890943271965955472971612703260784686566346635986904700873613038238788379084560815334639127527304924624087790796493088082774949794757990227720503870692960465625362736413942179616446821946920712721157410464119758331715763336081019901288751652686266368033757512 1536860, .back 2, .back 2, .back 2, .far 3968880040054578886987062544030079368541726726969390540815157265564100270005034334456972309160126760939401054266881889669340283124564611927584188643941525213279676182779917894 116908, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_2_5 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 0, true⟩, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨0, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨0, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 483070875894367389309419609017153924592332572526597153037337880078964186446567354276737442534822847025672344543353675813893873882485098961484613692019461879779255403896390 109740, .far 3957890261243161201694030521121384389152504198474873273765077297752229954118551580314052025335808907484520833962557884194151018708137918966562940196697729596792440240967999046 109740, .far 3957769494445566912370758382200966777530261105346769383565434923784604760884937427846922042137881614201623106726403143785479228896950280546846883279513452452871097674143587910 109740, .far 531501997402235371604539999247707145138388521882023407261434322264435698265984916727007070271198738948 8102, .back 3]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_2_6 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨0, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨0, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 531501997402235371604539999247707145138388521882023407261434322264435678938336568374186183339897010692 8102, .far 531501997402235371604539999247707145138388521882023407261434322264435678938336568374186183339897010692 8102]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_2_7 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 1, true⟩, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨0, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨0, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 3957286427485527111966371202725574094032815326412143344791599322805251395186820242828973430376410950117150334978582739259067418677255393081960098737992033131710163201756755526 129742, .far 531501997402235371604539999247707145138388521882023407261434322264435698265984916727007070271198738948 8102, .far 3968880040054578886987062544030079368541726726969390540815157265564100270005034334456972309160126760939401054266881889669346275281278016398127816950865321543373751901773362758 116908, .back 3]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_2_8 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨2, 0, false⟩, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨0, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨0, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 354123285532672 16, .far 354123285532672 16, .back 3, .far 1832891109785622373348710738596725147544939150255517808074713842165771140981522031969159000936631100974006972630425867857772707584858384397087234532436556566086550868979754844177201139401989047495915639093613412404047576561027886522795798697346626224128033757512 1539932]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_2_9 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨2, 0, true⟩, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨0, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨0, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 22880651877387912666330772634085957521753768258 256]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_2_10 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨2, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨0, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨0, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 354123285532672 16, .far 354123285532672 16, .back 3, .back 3, .far 847200578179072 16]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_2_11 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨2, 1, true⟩, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨0, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨0, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 531501997402235371604539999247707145138388521882023407261434322264435698265984916727007070271198738948 8102, .back 3, .back 3]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_2_12 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨3, 0, false⟩, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨0, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨0, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .far 3753758416152037102174048274795485699098750252210766554208888585239888126303185741722247369491289865056383907476191893567650055521429290969087121098909939580225407999012677877778208520742803700426708483630302943448425302766556169779511807662647443881721856063677512 1913676, .far 3957769494445566912370758382200966777530261105519384318125818322350747926034454644247018591219700595103499537903224576641776875983083520664409318573093886970023162702732418630 109740]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_2_13 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨3, 0, true⟩, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨0, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨0, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_2_14 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨3, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨0, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨0, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 73135779483648 16, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_2_15 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨3, 1, true⟩, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨0, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨0, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2]) (b := []) ?_
  decide +kernel

private theorem tv_15_2 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨0, 1, false⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine branch_one (q := 0) (a := 1) (rem' := 103) (cur' := ⟨4, 128, ⟨0, [1], 1, [1]⟩⟩) (prev' := [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩]) rfl ?_
  intro m hm
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tv_15_2_0
  · exact tv_15_2_1
  · exact tv_15_2_2
  · exact tv_15_2_3
  · exact tv_15_2_4
  · exact tv_15_2_5
  · exact tv_15_2_6
  · exact tv_15_2_7
  · exact tv_15_2_8
  · exact tv_15_2_9
  · exact tv_15_2_10
  · exact tv_15_2_11
  · exact tv_15_2_12
  · exact tv_15_2_13
  · exact tv_15_2_14
  · exact tv_15_2_15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_3 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨0, 1, true⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 3969846174435333201385517250811792317558064214416340084183007128190927401323135662044516672191608557086265146825268327057692193870455756848537322364826345197311347768389781062 100520, .back 2, .back 2, .back 2, .back 2, .back 2, .far 532280596356811929323990929282734616595522057281623938110626990606031521998858288551106960079747824324 6452, .far 513263496670484842574073541841591754558182782701982253003855351089785316408601862770767387479343634159497197550308799501927587805248184184342141540852929060949330028879430 109740, .far 3957920453863937319147295175054208826982470048684710198209003506937479197371194696530103840154756370653637618976172624090223699130416717170442858925415400001999796195484982854 109740, .far 3957920453863937319147295175054208826982470048684710198209003506937479197371194696530103840154756370653637618976172624090223699130416717170442858925415400001999796195484982854 109740, .far 532345476963028026967743678199133060663383878887006541139336356207734057640755814348088943639091231428 6452, .back 2, .back 2, .far 3957316689209619116821006097564741296769944626973203938142203599150277096566304424514052687670104281218804793284958631602485887227975121523433725703268176269992769566482101830 117454, .far 531502440922007731439361506854947793852284151663168966625250131520328148951834948459749046356675672580 6566, .far 531502440922007731439361506854947793852284151663168966625250131520328148951834948459749046356675672580 6566, .back 5, .back 4, .far 531567574968091860714535164814211463138958494192527216294261832055215915078357675124576517274936031748 6566, .far 531567574968091860714535164814211463138958494192527216294261832055215915078357675124576517274936031748 6566, .far 585547978228483969315712141784716994047880115016407997398072855172730959089589712780808293986812836356 7462, .far 535719672437958588452509982657469341195238354274457739246625727403420520740671726365625718751264520708 7462, .far 531567321529186848906368387183968939614722436685402315371088836762524506855962231251830939226229193220 7590, .far 3966978018044889627274449336302171034083244825718946241914086200074150231834890108703594343402180947570447425384119690670661565934683904012127461004239288883228968224113555014 126092, .far 3966978018044889627274449336302171034083244825718946241914086200074150231834890108703594343402180947570447425384119690670661565934683904012127461004239288883228968224113555014 126092, .far 535719672437958588452510752041630513690110499004055661387755587211362103937533948352687427299267590660 7462, .far 537795851836873713052599613045541241067984487383357440702455800284482973091138076110329216217028508164 7462, .far 537795851836873713052599613045541241067984487383357440702455800284482973091138076110329216217028508164 7462, .far 535719672437958588452511645076804486373097331667592768484333427711949574725154082352449739749628852740 7462, .far 3957317558990021715843013453599215772378074694248558877805996969107798202083775001108652997850197267007869513478388547876034853741893788072021677070325738210125780912511602246 101066, .far 3957317558990021715843013453599215772378074694248558877805996969107798202083775001108652997850197267007869513478388547876034853741893788072021677070325738210125780912511602246 101066, .far 564789732397485166154894084107614100672224855170099761637787536656577534841277877039351788080482761220 7462, .far 564789732397485166154894084107614100672224855170099761637787536656577534841277877039351788080482761220 7462, .far 4111899059682167235733354659508610422207725455860956503841357128250663783144111819735869299835193196192869098577226198497176464577015716025485936824758178022360044262407495238 109740, .far 4111899059682168993108147841818084344951179950764658719254506820163152778383588248835993642250149561153338120112194432847530289999456998947693219045985518291663317481877895750 126124, .far 568942091226252896018843976690559332933082285146939616661334390702901671595659808595919559606702979588 7462, .far 564789732397485166155119183929091443356128277164956650927944752985333719572057402632262965009533909508 7462, .far 4111899059682167235733354659508610422207748081104583260793282865337325724386496176792358766013018630615929975832942617430050263747968882394625502668590566473853064461203496518 109740, .back 2, .back 2, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_4 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨1, 0, false⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 3969846229717985909134548640782741618051788627934237434744707520140606820501761032902371928430361506906901418340541978249908729989415753066592116722093671400626967545335760454 100520, .back 2, .back 2, .resid 6695802976, .far 3969846229717985909134548640782741618051788627934237434744707520140606820501761032902374414439459555960526781659386185144231397910616358482855902273499059845933240586513401414 100520, .back 2, .back 2, .back 2, .far 535654799719835974578713042034373541504910528241478465973189996703103206081252702874028312428216859332 6452, .far 535654799719835974578713042034373541504910528241478465973189996703103206081252702874028312428216859332 6452, .back 2, .far 536692889434762278824047026301277773551608039737350054075728051962025121301481646886664849498176502468 6452, .far 535654799719835974578713042034373541504910528241478465973189996703103225333696193840266622560605584068 6452, .far 535654799719835974578713042034373541504910528241478465973189996703103225333696193840266622560605584068 6452, .back 3, .far 3957286453284098376896551028564671192720668307833183411091142406532223869512971823558901205877051276298827245687807473822000677247229560624607815418132695295649673216396799558 126830, .far 3957286453284098376896551028564671192720668307833183411091142406532223869512971823558901205877051276298827245687807473822000677247229560624607815418132695295649673216396799558 126830, .far 535654799719835974578713042034373541504910528241478504817163201388509486290102642964154831033314851524 6452, .far 535654799719835974578713042034373541504910528241478460424050967462330899589574773827387130715811363524 6452, .back 2, .far 535654799719835974578713042034373541504910528241478461117693346117427478812476933331504585744662411972 6452, .far 3957286482768179822531042257984468785436994134712562200934667427294836437993020978565155454597159368732776780248744453844146688382086200437410560841553802683748869286650705478 126670, .far 531502440922011507987659849324237043411249761914532359802233541523167502248264756943689859944536881668 7590, .far 531502440922011507987659849324237043411249761914532359802233541523167502248264756943689859944536881668 7590, .back 5, .back 4, .far 531502440922011507987659849324237043411249761914532359802233541523167521500708247909923895175716813316 7590, .far 531502440922011507987659849324237043411249761914532359802233541523167521500708247909923895175716813316 7590, .back 1, .back 1, .far 531502440922011507987659849324237043411249761914532359802233541523167521350298818899878581830940637700 7590, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .far 4104742742630807083229119868584704743416727836018159393754234445275525562055330204760710688143155772866481071722493737205150044060834403015319512409812573842673909131350363718 100520, .back 1, .back 1, .far 483074791980911064809323214045544629609046524382355739573394261769070036389764649974547655642616010336333338169279041118438011990875111592652113911386172098429674712247878 94182, .far 585483105293798964980822363557821943228701713837494854454095700763464453415791141390844731727384951492 6436, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 2, .back 2, .back 2, .back 2, .far 930128879573712770877845806817234453931014660586597815961227880773259787556373151518339683435868601028 6452, .back 1, .back 1, .back 1, .back 3, .far 536692881514766402835566002346428061643669792798955749353867467281032100735119652430764987573570910916 6436, .back 1, .back 1, .back 1, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_5 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨1, 0, true⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_6_0 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨0, 0, false⟩, some ⟨3, 1, true⟩, none, some ⟨1, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨1, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.resid 3475567181, .back 3, .far 3957286482768179819956743135535386095930392305008954543876712827499106968083429676880917754270491917023991718129938719585940616389400412824535601604527906128544054495467765318 110542, .resid 3475567351]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_6_1 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨0, 0, true⟩, some ⟨3, 1, true⟩, none, some ⟨1, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨1, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 531502440922007731439361506854947793852284151669010389905439073481591411002876783585068757870822046212 6566]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_6_2 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨0, 1, false⟩, some ⟨3, 1, true⟩, none, some ⟨1, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨1, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 3, .back 3]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_6_3 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨0, 1, true⟩, some ⟨3, 1, true⟩, none, some ⟨1, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨1, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 3]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_6_4 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨1, 0, false⟩, some ⟨3, 1, true⟩, none, some ⟨1, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨1, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_6_5 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨1, 0, true⟩, some ⟨3, 1, true⟩, none, some ⟨1, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨1, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_6_6 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨1, 1, false⟩, some ⟨3, 1, true⟩, none, some ⟨1, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨1, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 3957286482768179822531042257934520808633391936459047858796959936443342194138053081288937721198516868192811971557888539624011107433985652454755217192263464302136615627016623686 117450, .far 531502440922007731439361506854947793852284151663168966625250131520328148951834948459749046356675672580 6566, .far 531502440922007731439361506854947793852284151663168966625250131520328148951834948459749046356675672580 6566, .back 5, .back 4, .far 531502440922007731439361506854947793852284151663168966625250131520328168279483296812569933287977400836 6566, .far 531502440922007731439361506854947793852284151663168966625250131520328168279483296812569933287977400836 6566, .back 1, .back 1, .far 531502440922007731439361506854947793852284151663168966625250131520328168053869010415937768243079428612 6566, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_6_7 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨1, 1, true⟩, some ⟨3, 1, true⟩, none, some ⟨1, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨1, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_6_8 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 0, false⟩, some ⟨3, 1, true⟩, none, some ⟨1, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨1, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1, .back 1, .back 1, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_6_9 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 0, true⟩, some ⟨3, 1, true⟩, none, some ⟨1, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨1, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_6_10 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 1, false⟩, some ⟨3, 1, true⟩, none, some ⟨1, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨1, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1, .back 1, .back 1, .back 1, .back 1, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_6_11 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 1, true⟩, some ⟨3, 1, true⟩, none, some ⟨1, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨1, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_6_12 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 0, false⟩, some ⟨3, 1, true⟩, none, some ⟨1, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨1, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 10061197633109370358950975274680496781176363705928553126151758916921315872705893240309420754882530247563424711327271806651171393247514085702770388724209691610434142173033831702827237419882161328305090114891614879231194100285085460319804732462254944286321106776158509773203351022738753870717857573412300211337280064307491980257735952672108378954740584363928579480880773643719895114 30132796, .far 1441443231354462378514535398135072995727584776896316341563617925651437358641269518534115532250812732479257482723199280880684733303643831457354428242179823150866822601792692402286795856955849715586888217810704655579699464317752971738503339686036019325503012864124861512 1864350, .back 1, .back 1, .back 1, .far 6934912644022745461098707836659916032692481320116664358175077673494050166648792605067751566216810352555295240892304716031651885351552077167127041377952056839298431795699088966 109708, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 4, .back 1, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_6_13 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 0, true⟩, some ⟨3, 1, true⟩, none, some ⟨1, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨1, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_6_14 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 1, false⟩, some ⟨3, 1, true⟩, none, some ⟨1, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨1, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.resid 192926630, .back 1, .back 1, .back 1, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_6_15 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 1, true⟩, some ⟨3, 1, true⟩, none, some ⟨1, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨1, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1]) (b := []) ?_
  decide +kernel

private theorem tv_15_6 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨1, 1, false⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine branch_one (q := 1) (a := 1) (rem' := 103) (cur' := ⟨4, 128, ⟨1, [1], 1, [1]⟩⟩) (prev' := [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩]) rfl ?_
  intro m hm
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tv_15_6_0
  · exact tv_15_6_1
  · exact tv_15_6_2
  · exact tv_15_6_3
  · exact tv_15_6_4
  · exact tv_15_6_5
  · exact tv_15_6_6
  · exact tv_15_6_7
  · exact tv_15_6_8
  · exact tv_15_6_9
  · exact tv_15_6_10
  · exact tv_15_6_11
  · exact tv_15_6_12
  · exact tv_15_6_13
  · exact tv_15_6_14
  · exact tv_15_6_15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_7 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨1, 1, true⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_8 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨2, 0, false⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 79236780068864 16, .far 79236780068864 16, .back 8, .far 360720355299328 16, .far 290343019089920 16, .far 360720355299328 16, .far 360720355299328 16, .far 564724859462813381352690655540049019491296189933084091612810952464845816990614470475136995002406681284 6436, .back 4, .far 531505989080216822504320355559566630311627360363478646453767424840996221672535898253542411553671756292 7590, .far 531505989080216822504320355559566630311627360363478646453767424840996221672535898253542411553671756292 7590, .far 531503961808727007668573806742533116588646821902508960748089532975879621076261395925103261393163924484 4404, .back 1, .back 1, .back 1, .back 1, .back 3, .back 3, .back 2, .back 2, .back 2, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 2, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_9 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨2, 0, true⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_10_0 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, some ⟨0, 0, false⟩, some ⟨2, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨2, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 79236780068864 16, .far 360720355299328 16]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_10_1 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, some ⟨0, 0, true⟩, some ⟨2, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨2, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_10_2 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, some ⟨0, 1, false⟩, some ⟨2, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨2, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 79236780068864 16, .back 7, .far 360720355299328 16, .far 360720355299328 16, .far 360720355299328 16]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_10_3 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, some ⟨0, 1, true⟩, some ⟨2, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨2, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 23549676764526323463642518691841313323690754370 264, .back 4]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_10_4 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, some ⟨1, 0, false⟩, some ⟨2, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨2, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 4111868867982768663402536624778506019302164682579015146435282784657643905948351142660923827549009810770170604554072707403618648566615682298033216154171611423493928067886177862 109740, .back 1, .back 1, .back 1, .back 1, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_10_5 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, some ⟨1, 0, true⟩, some ⟨2, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨2, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 290412873912320 16, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_10_6 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, some ⟨1, 1, false⟩, some ⟨2, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨2, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_10_7 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, some ⟨1, 1, true⟩, some ⟨2, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨2, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_10_8 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, some ⟨2, 0, false⟩, some ⟨2, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨2, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_10_9 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, some ⟨2, 0, true⟩, some ⟨2, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨2, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_10_10 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, some ⟨2, 1, false⟩, some ⟨2, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨2, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 3, .back 3, .back 2, .back 2, .back 2, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_10_11 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, some ⟨2, 1, true⟩, some ⟨2, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨2, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_10_12 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, some ⟨3, 0, false⟩, some ⟨2, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨2, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 4111868867982768663402536624778506019302187307822641903387208521744305847190735500242968575621132655450504286392075606590666060148612498892017256967950927257324384062251425350 109740, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_10_13 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, some ⟨3, 0, true⟩, some ⟨2, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨2, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_10_14 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, some ⟨3, 1, false⟩, some ⟨2, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨2, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_10_15 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, some ⟨3, 1, true⟩, some ⟨2, 1, false⟩, none⟩ 103 ⟨4, 128, ⟨2, [1], 1, [1]⟩⟩ [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

private theorem tv_15_10 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨2, 1, false⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine branch_one (q := 2) (a := 1) (rem' := 103) (cur' := ⟨4, 128, ⟨2, [1], 1, [1]⟩⟩) (prev' := [⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩]) rfl ?_
  intro m hm
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tv_15_10_0
  · exact tv_15_10_1
  · exact tv_15_10_2
  · exact tv_15_10_3
  · exact tv_15_10_4
  · exact tv_15_10_5
  · exact tv_15_10_6
  · exact tv_15_10_7
  · exact tv_15_10_8
  · exact tv_15_10_9
  · exact tv_15_10_10
  · exact tv_15_10_11
  · exact tv_15_10_12
  · exact tv_15_10_13
  · exact tv_15_10_14
  · exact tv_15_10_15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_11 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨2, 1, true⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_12 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨3, 0, false⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 498163040084351705402017935750207092105382858057664245682220732025543473915940394149370167631801271275333485316329550727553930770370007095961438306703158606408153545276998 67724, .far 535686733143689470281649566181055080973187035136664559961369098428575347520049382551245632147225065988 4518, .back 1, .back 1, .back 1, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_13 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨3, 0, true⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_14 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨3, 1, false⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1, .back 1, .back 1, .back 1, .back 1, .far 369516448321536 16, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_15_15 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, some ⟨3, 1, true⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

private theorem tv_15 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 1, true⟩, none, none, none⟩ 105 ⟨2, 128, ⟨2, [], 0, [1]⟩⟩ [⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine branch_one (q := 3) (a := 0) (rem' := 104) (cur' := ⟨3, 127, ⟨3, [], 0, [1, 1]⟩⟩) (prev' := [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩]) rfl ?_
  intro m hm
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tv_15_0
  · exact tv_15_1
  · exact tv_15_2
  · exact tv_15_3
  · exact tv_15_4
  · exact tv_15_5
  · exact tv_15_6
  · exact tv_15_7
  · exact tv_15_8
  · exact tv_15_9
  · exact tv_15_10
  · exact tv_15_11
  · exact tv_15_12
  · exact tv_15_13
  · exact tv_15_14
  · exact tv_15_15

def grp : List Move := [⟨3, 1, false⟩, ⟨3, 1, true⟩]

theorem group_ok : ∀ m ∈ grp, TreeOK (baseTable.set 2 0 m) 105 cur2 prev2 := by
  intro m hm
  simp only [grp, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact tv_14
  · exact tv_15

theorem step_proof : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 := by
  intro M _run hA hB hx live used form loopfree hne
  apply finish_group grp group_ok M hA hB _ ⟨live, used, form, loopfree, hne⟩
  obtain ⟨d, hz⟩ := hx
  refine ⟨⟨3, 1, match d with | .left => true | .right => false⟩, ?_, ?_⟩
  · cases d <;> simp [grp]
  · cases d <;> simpa [Move.command] using hz

end OMA.BB4L

theorem OMA.solution : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 :=
  OMA.BB4L.step_proof
