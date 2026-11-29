import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-! Step BusyBeaver.BB_4.R1.H2.R1.H1.R1.H3.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1: enumerate every machine in this case with a verified search tree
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
  [394870650, 515740378, 1336417724, 1408830431, 1627390098, 2446657396, 2452336858, 2460855813, 2460855983, 3133858477, 3267241361, 3267325035, 3267408318, 3267408386, 3672067699, 3673413691, 3673413861, 4079576433, 4093775003, 4100731862, 4498257380, 5439716071, 5439804454, 5453953928, 6745900956, 6775658997, 6778655859, 6852444036]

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
private theorem tv_0_0 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨0, 0, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 0, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_1 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨0, 0, true⟩, some ⟨2, 1, true⟩, none, some ⟨0, 0, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_2 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨0, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 0, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_3 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨0, 1, true⟩, some ⟨2, 1, true⟩, none, some ⟨0, 0, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1, .back 1, .back 1, .back 1, .back 2, .back 2, .far 2923192831677887638132283606544289657263907406146 256, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_4 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 0, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 0, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_5 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 0, true⟩, some ⟨2, 1, true⟩, none, some ⟨0, 0, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_6 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 0, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1, .back 4, .back 1, .resid 394870650, .resid 3267241361, .resid 4498257380, .far 33283751484824633568464515132059252742751287272595185083270800990267030709415541896997376441645546180 7972, .back 1, .back 4, .back 2, .far 531572849685362499545479330360037479996180170659394772850633560085105474018220506233450998708905720516 6436, .far 531567321528221940808922867666477839724783562880412661651367212171128351347505838554205598239462275780 6436, .far 531567321528223829083114236531192012525116514603111965170684267243792360469979489924084499032318163652 6436, .far 531567321528223829083114236531192012525116514603111965170684267243792360469979489924084499032318163652 6436]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_7 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 1, true⟩, some ⟨2, 1, true⟩, none, some ⟨0, 0, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_8 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨2, 0, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 0, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_9 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨2, 0, true⟩, some ⟨2, 1, true⟩, none, some ⟨0, 0, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_10 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨2, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 0, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_11 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨2, 1, true⟩, some ⟨2, 1, true⟩, none, some ⟨0, 0, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_12 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨3, 0, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 0, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 6, .back 6, .far 1130438093967360 16, .far 519551737206768539845371963960358868861511854413975519386190453845460028165207074965358030910141444 7200, .far 567900994277376 16, .far 265848285950700792874790932346783955903605663652964382375672029625194237631566352528338532903543650820 6582, .far 265848285950700792874790932346783955903605663652964382375672029625194237631566352528338532903543650820 6582]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_13 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨3, 0, true⟩, some ⟨2, 1, true⟩, none, some ⟨0, 0, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 531566878008451469248292727206576016847021707078273563536568304291165104682612237071205535499994282692 6452]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_14 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨3, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 0, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .far 265815845647351044956417804502896507115811028232032040336572838337079002574962372544166490470183090692 6582, .back 8, .back 6, .far 1130438093967360 16, .far 75388506607616 16, .far 567900994277376 16, .back 3, .back 6, .far 120770483120725761181508750316658021612875186799605337978134613332710149370870164360425937809542333772683783359711944841350715382942542423962179823929335626907074899127878 122606, .far 265848285950700792874790932346783955903605663652964382375672029625213952133701030231050185411708074500 6582, .far 7759355197791654440560576453237257792386917943598697342038967915764531038940304164070850983634647990402821877347621183052987086377891276399343129056511783689375845232631366 117420, .far 531566814648485877546081035577492705453037228925390029466747943056571338929852063861454303482456585220 6196, .back 3, .far 616365761228219484123654826578024136089869414397355209731563686758358176944482015053947785323756228 6436, .back 3, .far 90781669396480 16]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_0_15 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨3, 1, true⟩, some ⟨2, 1, true⟩, none, some ⟨0, 0, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .far 531502187483106496179519446929115128442478956544886804838094436819789055455288520538768227447309604932 5154, .far 531567574969058657086115789829583558664923848686889329853302295859222029145248863512036673932637518340 7590, .far 531570869686402707761684550818363185362304483684346430486544311740053695473120111924402050353806195396 6436, .back 2, .back 2, .back 2, .back 2, .far 2923192831677887638132283606544289657263907406146 256, .resid 6745900956, .far 531566846328469381500008649224360102777460140516619223294376448612536977436080029368486780253354603524 6196, .far 531566814648485877546081035577492705453037228925390029466753235127902350996562200205978937953016099844 6196, .resid 6775658997, .far 531566814648485877546081035577492705453037228925390029466753235127902350996562200205978937953016099844 6196, .back 2]) (b := []) ?_
  decide +kernel

private theorem tv_0 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨0, 0, false⟩, none, none, none⟩ 105 ⟨2, 128, ⟨2, [], 0, [1]⟩⟩ [⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine branch_one (q := 0) (a := 1) (rem' := 104) (cur' := ⟨3, 129, ⟨0, [], 1, []⟩⟩) (prev' := [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩]) rfl ?_
  intro m hm
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tv_0_0
  · exact tv_0_1
  · exact tv_0_2
  · exact tv_0_3
  · exact tv_0_4
  · exact tv_0_5
  · exact tv_0_6
  · exact tv_0_7
  · exact tv_0_8
  · exact tv_0_9
  · exact tv_0_10
  · exact tv_0_11
  · exact tv_0_12
  · exact tv_0_13
  · exact tv_0_14
  · exact tv_0_15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_1 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨0, 0, true⟩, none, none, none⟩ 105 ⟨2, 128, ⟨2, [], 0, [1]⟩⟩ [⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_0 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨0, 0, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_1 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨0, 0, true⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_2 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨0, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_3 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨0, 1, true⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1, .back 1, .back 1, .back 1, .back 1, .back 2, .back 2, .back 3, .back 2, .back 6, .back 9, .back 2, .back 2, .back 2, .far 317211399032832 24, .far 537795352846196041671507583446831549901081957633870241678647214992041278296460411230611594230674503620 8054, .back 6, .back 6, .far 537795352846196041671507583446831549901081957633870241678647214992041278296460411230611594230674503620 8054, .back 1, .back 2, .back 1, .back 1, .back 4, .resid 3267408318, .far 188397414118863222627015940901614547930696384834 448, .far 371085815683513541484449717982057152322879881538 448, .far 16674315922253830080799395852186859735353834679900222811130398976200522151215873935160850983946294788 8050, .back 2, .back 2, .far 1462220839128350573331640353439218777552019521858 264, .back 2, .back 3, .back 2, .far 2141060021566761036122216748936858336149525203749409287291897430695604263914628185601449997228840452 8050, .far 4217239420481885636211459009453460660841898729689615770157455388044288953883936208596605129373792196 8054, .far 15015491880075510186898946866980240133138633850871926095099288532176669971254141348036302115446729406637738117489727149514974543405057017556511310578348315084152861535932208993214636564144352934728905693010795403329743224161842168376496603842996905749512192123877512 2091804, .far 188397414118863222627170683996821030832354361666 448, .far 61862792069476028752380930972044260462784466133324575455972284171691005290210580167939833662227304787857070080637757406145142261525816488381784490925648081788883459814084166 129002, .far 371085815683513541484604461077263635224537858370 448, .far 371085815683513541484604461077263635224537858370 448, .far 371085815683513541484604461077263635224537858370 448, .far 167655541515813984394054265121130447454688303636353682380216186471137375593936641703574785497399045444 4144, .back 2, .back 2, .back 2, .far 1462220839128350573331795096534425260453677498690 264, .back 2, .back 2, .back 2, .back 2, .back 3, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_4 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 0, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_5 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 0, true⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 4]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_6_0 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, some ⟨0, 0, false⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨0, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_6_1 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, some ⟨0, 0, true⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨0, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1, .back 1, .back 1, .far 272044382855063701370326021505364543370870340542131416987311784745618572848091119303894351824273029060 8054, .far 272044382855063701370326021505364543370870340542131416987311784745618572848091119303894351824273029060 8054, .back 4, .far 371085815679858149284083987669578268876255265090 448, .far 15121341268955092079109659941904433058582294488999416783129913061499273960535712394424591422691322104883767220592870749582169869974649072562901232769139149067689424350174138133286939130943251646985856080746403851119686679634464711017889221694068984119296120997512 2087516, .far 4217239420481885636211242620159743122556286004078017384501274422277184691657526446839679243713001412 8054, .resid 4079576433, .back 4, .back 5]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_6_2 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, some ⟨0, 1, false⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨0, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_6_3 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, some ⟨0, 1, true⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨0, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_6_4 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, some ⟨1, 0, false⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨0, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_6_5 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, some ⟨1, 0, true⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨0, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_6_6 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, some ⟨1, 1, false⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨0, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_6_7 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, some ⟨1, 1, true⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨0, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_6_8 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, some ⟨2, 0, false⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨0, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_6_9 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, some ⟨2, 0, true⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨0, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_6_10 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, some ⟨2, 1, false⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨0, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_6_11 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, some ⟨2, 1, true⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨0, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1, .back 1, .back 1, .far 272044382855063701370326021505364543370870340542131416987311784745618572848091119303894351824273029060 8054, .far 272044382855063701370326021505364543370870340542131416987311784745618572848091119303894351824273029060 8054, .back 4, .far 371085815679858149284083987669578268876255265090 448, .far 15121341268955092079109659941904433058582294488999416783129913061499273960535712394424591422691322104883767220592870749582169869974649072562901232769139149067689424350174138133286939130943251646985856080746403851119686679634464711017889221694068984119296120997512 2087516, .far 4217239420481885636211242620159743122556286004078017384501274422277184691657526446839679243713001412 8054, .resid 4093775003, .back 4, .back 5]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_6_12 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, some ⟨3, 0, false⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨0, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_6_13 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, some ⟨3, 0, true⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨0, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 961688436690374207900755483618927430992116760682639723578540695392566199699527194549687464563368138855938561077871317385869021213398847853536556606677111834977136070344599209231925854781316927848575465494332581332346804600136538267429930711862656345076400128123197512 2085460, .far 15015491880294942456108913169525897404773709415966596166913130769227266762384306975811485021308767359771332548455348769788357159403786116657566924034783831510814467861063240306602266937461666781614689920429763074650356486919707288792314958869680835434381312037901512 2096862]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_6_14 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, some ⟨3, 1, false⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨0, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_6_15 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, some ⟨3, 1, true⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩ [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨0, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 537795352846196041671507568419797174392819170419997935052132917060980244004905549729549779399077803972 8054, .far 537795352846196041671507583446831549901081957633870241678647214992041278296460411230611594230674503620 8054, .far 537795352846196041671508445569258899395017828794399414346908014289028833750846605653457421246067128260 8054, .far 537795352846196041671507568419797174392819170419997935052132917060980244004905549729549779399077803972 8054, .far 537795352846196041671507583446831549901081957633870241678647214992041278296460411230611594230674503620 8054, .far 537795352846196041671508445569258899395017828794399414346908014289028833750846605653457421246067128260 8054]) (b := []) ?_
  decide +kernel

private theorem tv_2_6 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine branch_one (q := 2) (a := 1) (rem' := 102) (cur' := ⟨5, 129, ⟨2, [1], 1, [1]⟩⟩) (prev' := [⟨4, 130, ⟨1, [1, 1], 0, []⟩⟩, ⟨3, 129, ⟨0, [1], 1, []⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩]) rfl ?_
  intro m hm
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tv_2_6_0
  · exact tv_2_6_1
  · exact tv_2_6_2
  · exact tv_2_6_3
  · exact tv_2_6_4
  · exact tv_2_6_5
  · exact tv_2_6_6
  · exact tv_2_6_7
  · exact tv_2_6_8
  · exact tv_2_6_9
  · exact tv_2_6_10
  · exact tv_2_6_11
  · exact tv_2_6_12
  · exact tv_2_6_13
  · exact tv_2_6_14
  · exact tv_2_6_15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_7 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨1, 1, true⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1, .back 1, .back 2, .far 583925464646046181221314509544356586343328978807290496284320766220611081023897288958863840863336388 8054, .far 538833442545653603971551570865531340087137145451596259200593424060893291889501051065751249776023713732 8054, .far 538833442545653603971551570865531340087137145451596259200593424060893291889501051065751249776023713732 8054, .back 1, .back 1, .back 5, .back 5, .back 4, .far 3957316703951659837063952589775609426817880720763775749755151278139941962370474811887550674434974009652074006431872005056267914301797371259350692380679549944645681541568001606 101548, .back 4, .resid 3267408386, .back 3, .back 3, .back 3, .far 469678024263002803969059354250323281736573942133012185812346645526223478877243896693897157431013946777327129126836930449085721818674159298355451295037298206229704112721115570452384673345972688826482121781125723264660246001175461036218081377350210044297216121197512 2094806, .far 4217239420481885636211685702999259986664921585092242650368692590276490666933846359388702464330971076 8054]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_8 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨2, 0, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_9 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨2, 0, true⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 3, .back 4]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_10 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨2, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_11 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨2, 1, true⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1, .back 1, .resid 3672067699, .back 2, .far 176474304942080 24, .far 176474304942080 24, .far 317211797622784 24, .resid 6778655859, .far 3957316674467578394861860190421116691592527929501149323494784657930073309715968144344522686659531588928560877835045934122919572237257205106126678200482942810427677069177478726 131018]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_12 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨3, 0, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 736459989115999546452884991387774882224440082754 384, .resid 515740378, .resid 1336417724, .resid 5439804454, .back 3, .back 3, .back 3, .far 1130506553397248 16, .far 1130438093967360 16, .resid 1408830431, .far 567900994277376 16, .back 3, .back 3, .back 3, .back 3, .back 3, .far 6925304076778460991193557186649389065290549219752823908993641229538641694860624459624363451901167331162658886228627407132610187996474630061364158116418857080110831046574995014 109708, .far 6925304076778460991193557186649389065290549219752823908993641229538641694860624459624363451901167331162658886228627407132610187996474630061364158116418857080110831046574995014 109708, .back 3, .back 3, .back 3]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_13 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨3, 0, true⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .far 3957920542316183408223330833097545134796919964788405591428338511841700537269354072965033942147127402164516238553777482321251577405967495798748497794454232770087676841460463174 116908, .back 2, .far 251330095838687234432505641897044043075584786754 264, .far 977519106619342925377195637716921346069743447387261927938886194888823309459561923719526954105428389320303372106771156966155842198364445885646665807601842788532280632350069207388702401594912365832219116879478888567109420212635801198006501500510320948555022336124922312 1930072, .far 434018497403337553289978104751577061517140427074 264, .back 2, .back 2, .far 469678024263002803969059354250323281736573942133012185812347229883974224601275316668638144665933703903713185143952355239314118952570721730764485883497842770734961955281460567127215021545230583195823132705106415550353517277054316745478007481449604626513920121197512 2094998, .back 2, .back 2, .back 2, .back 4, .far 290549179420672 16, .far 3965045749514062801201111186833671054226933563040180181613419692855479957098155483536415732621013806390726065020137776362238767861889467326870496722327805389597831713405261382 109740, .far 290549179420672 16]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_14 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨3, 1, false⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .far 513317857968496492304607949811155684851081612896956806736893555494504189619342669424474059501055043005799823817882572994069945703392859067056061428063028127311693112923718 117932, .resid 5453953928, .far 265815845647351044956417804502896507114249084466104540876326623345956489227618459171089404265291069956 6646, .back 8, .back 6, .far 1130438093967360 16, .far 75388506607616 16, .far 286700903862272 16, .far 567900994277376 16, .back 3, .back 3, .back 3, .back 6, .far 528358425015072093042531695922479446179088390439147986914787253356014570220981177512826778333109659712572785198508165378145910966894438844712381308715686618263684786411078 117932, .far 265864506102254817285729119542865180938413984174503528747397599981300838767399763597149836075163728388 6646, .far 2923103649814539085253359383697515134898028937538 328, .far 75388506607616 16, .far 288899927117824 16, .back 4, .far 90781669396480 16, .far 308691136417792 16, .back 3, .far 90781669396480 16, .far 308691136417792 16, .back 3]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_2_15 : TreeOK ⟨some ⟨1, 0, false⟩, some ⟨3, 1, true⟩, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, none, none, none⟩ 104 ⟨3, 129, ⟨0, [1], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .far 2141067926093895079314116443052685425453099959942524224511804676679214631714976187782058336332027396 8050, .far 535719173447280917301921836106482959633223391584769781707760162216331667563576823839785416033935833028 8038, .far 8369606122839270262591302895036549294259322747930526900672510993564843467133246026820757481471350276 8050, .far 961461158348877163936579434951149868492567014386377301843676659094917001567619450344472688484088615162258121384127705140451807430281871564242596361082942556342617263302290638458390788725624225887658774194496744740334634395558965038664324064222348486010470400121197512 2095062, .far 16674323718499770506960836744504961171732772077955377844109704252370699444286267033408648389161129476 8050, .back 2, .back 2, .back 2, .back 2, .back 2, .far 310615282028544 16, .far 6708405608987291629497740596399506085315901748386411826194405959180994450864196622740802670620290372513966068068559348176317644857341219496427088865109285493253982719731940987486199192766817267701423379845984405352106753843162010713584980048780401834330720095279303652868755048194941439699032645848545399168366452679795745477507852427825240497872192111955123010887550244238642762 33533612, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .far 265815845647351044956417804502896507114249084466104540876326623345956508480061950137322370771168803332 6646, .far 1461685619180623907788879271669994604922162643266 256, .far 1978692273411532903051782117980789631058275001929331542313261652899044224646022308716540649480764832581951945224019296036163017973505880168945659670256587016060082379660719686 117932, .far 265864506102254817285729119542865180938413984174503528747397599981300862832954127304942380114138642948 6646, .back 5, .back 3, .back 3, .back 2, .back 2, .far 290549177520128 16, .far 3965045749514062801201111186833671054226933563040180181613419692855479957098155483536415740391689375519798773015946670760882030663535944239231381614118228713459591688353732166 109740, .far 290549177520128 16]) (b := []) ?_
  decide +kernel

private theorem tv_2 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨0, 1, false⟩, none, none, none⟩ 105 ⟨2, 128, ⟨2, [], 0, [1]⟩⟩ [⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine branch_one (q := 0) (a := 1) (rem' := 104) (cur' := ⟨3, 129, ⟨0, [1], 1, []⟩⟩) (prev' := [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩]) rfl ?_
  intro m hm
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tv_2_0
  · exact tv_2_1
  · exact tv_2_2
  · exact tv_2_3
  · exact tv_2_4
  · exact tv_2_5
  · exact tv_2_6
  · exact tv_2_7
  · exact tv_2_8
  · exact tv_2_9
  · exact tv_2_10
  · exact tv_2_11
  · exact tv_2_12
  · exact tv_2_13
  · exact tv_2_14
  · exact tv_2_15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_0 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨0, 0, false⟩, some ⟨0, 1, true⟩, none, none, none⟩ 103 ⟨4, 128, ⟨1, [], 1, [1]⟩⟩ [⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1, .far 531567321528223829083114236531192012525116514603111965170684267243792360469979489924084499032318163652 6436, .far 531567321528223829083114236531192012525116514603111965170684267243792360469979489924084499032318163652 6436, .far 4830675819682376190741424469550732659880906168265671714532099009849450718111475648172627650488871396227251111031466641407583995236845865854261752681015797949663920163475014 108712]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_1 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨0, 0, true⟩, some ⟨0, 1, true⟩, none, none, none⟩ 103 ⟨4, 128, ⟨1, [], 1, [1]⟩⟩ [⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_2 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨0, 1, false⟩, some ⟨0, 1, true⟩, none, none, none⟩ 103 ⟨4, 128, ⟨1, [], 1, [1]⟩⟩ [⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1, .back 1, .back 2, .far 961688436690374207900755483618927430992116760682639723578540695392566199699527194549687464563368138855938561077871317385869021213398847853536556606677111834977136070344599209231925854781316927848575465494332581332346804600136538267429930711862656345076400128123197512 2085460, .far 537795352846196041671507568419797174392819170419997935052132917060980244004905549729549779399077803972 8054, .far 537795352846196041671507568419797174392819170419997935052132917060980244004905549729549779399077803972 8054, .back 1, .back 3, .far 531572612085467101115066624518709014508968515522690479877824994994103739039502834052155859093937994436 6436, .far 531571883445859728093838888071603878507655241836372975268135812185001820240143454533953215036460645060 6436, .far 531567448248155956624633311305784207669543226227128241231064704127905398001760124961055579576882707140 6436, .back 1, .back 1, .back 1, .back 1, .back 3, .far 531505989080216822504544562263897268275724684690658753206412967204431095244339098099991499600669194948 7476, .far 531567384888187532511134561229180720543949444700913897558418161935485894147682087102881269355408014020 6436, .far 531505989080171503924402502587523901797401043168539678020783783650129808048694357791031945677301103300 6436, .far 3957287367290623191565779142076835871123557137251898592631019543528352459451200285901809909151253627480608584116310822649261299269236578624971389201596431498504710421637756998 116940, .back 3, .back 3, .back 3, .back 4, .far 531505989080171503924401620661497333081389582803593552497678624275008143222126118132455351338066262724 6452, .far 531501997402235135570266071484185581922024146765847185600649914343811949546763435634590156060736109252 6436, .far 531502440922005843165170107075302249471170742210033190816590233912051725990223484314582424186997717700 6436, .far 531567448248155956624633311305784207669543226227128192676098053566071573233296780596039803745385593540 6436, .back 3, .back 2, .back 2, .resid 4100731862, .far 531567321528221940808922855859522329342447973893358363305568448599955494029838185804440649350231636676 6436, .far 3965498569721938785774560415975567221742933992999431620149403533972024284399860513686841810671114563073990940789942597981401860588144502064410570962270810282934558431302864454 108712, .far 3965528820389500245941961977177140210184814772251944228990332738083403896303042274802406842651769950028590218512025285638655659398257445511962296468830887996100918452568411718 100520, .far 5936442953442791822926119916707274060644828395849367432667721627082324293165686477557777202302088901809872017662913289904524437180532151611124063677228847132188474776142958150 108712, .back 2, .back 2, .far 513351948916573932018767036598469630309038036557115370224077178622079254461636742896658008937497646210670707070322416955928059881322636288000053659359066716418558785451590 116908, .back 2, .back 2, .far 3957920542316183408223330833097545134796919965134999880088941013266585540932168060231225831044031902560334740511329536289614561267497499589132980501185695599655523693815100998 116908, .back 2, .back 2, .far 7507975051269102945273709275752244165367537402390307030477178345728559799959104025102486895223762651227347733016492314608549497465502402284030854068859433890675719733305994690813800679751494164289833201322950863492119137433349135332712383933930979148693504093765512 1932120, .far 535719236806281600661835664097799394488957315819933857518317232121936454623996399099221159531365022404 6452, .back 2, .back 2, .back 2, .back 2, .back 2, .far 37895173814108282232238623510469726677164482682445017080201727826159328773811097571516565722537894762788873760650051750246957830160443504651238820040761670083726143117321024188229337035330223351497948612996776781509863417852943818279742304788712997007382763946875521979865640627336206004973424546883789137834059673642558048404441031147505593465567358879372382449014502264035677581787766193765024578771680424350214706153290792314091272047144261880098400299296858701698152105000776264903634603183759147201420 480165220, .far 536692889419293536878757022583676764105249324326865460065367129990436429923285260134172950759085193924 6452, .far 537503390117377655436881559879477780899279294904912890617819619101922849087191551985940604464079583940 4404]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_3 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨0, 1, true⟩, some ⟨0, 1, true⟩, none, none, none⟩ 103 ⟨4, 128, ⟨1, [], 1, [1]⟩⟩ [⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_4 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨1, 0, false⟩, some ⟨0, 1, true⟩, none, none, none⟩ 103 ⟨4, 128, ⟨1, [], 1, [1]⟩⟩ [⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_5 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨1, 0, true⟩, some ⟨0, 1, true⟩, none, none, none⟩ 103 ⟨4, 128, ⟨1, [], 1, [1]⟩⟩ [⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_6 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨1, 1, false⟩, some ⟨0, 1, true⟩, none, none, none⟩ 103 ⟨4, 128, ⟨1, [], 1, [1]⟩⟩ [⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1, .back 1, .far 3957316689209620871634907968451849689018336392154345102641631749787370242260089385616481954111510240487379197741344098057520645411354711914378480624274128707767812615968912966 118478, .back 1, .back 1, .far 3957316674467578392287561067822190071666351982773650677042663232505007264101519631791132164897753444138822186052300861782773592422118764051340053888117559690276067437330822726 102094, .far 531567574968091860714535164813372900957823440692353893456995173462743095486402726115549005997139835396 6566, .far 531567321528223829083114248768932743958271881893001541452833910159049548781984500973625913729806776836 6566, .back 1, .far 537795344957137649804106130831360104164993282063329875826557273771706164794658669545530169584968022532 8102, .back 1, .back 1, .back 1, .back 3, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 1, .back 1, .back 3, .back 2, .far 123695392670121059755662654399140187680245983421787783607782460982709899850744242458142111252761461124273346192302191834232649319886797898618109068261824279909097499603545670 128582, .far 531566814649450785657876682453271997431179018098545675109095467670037048207964626927332340355370596868 8102, .back 2, .back 2, .back 3, .far 3965045690315219864221320194953196896296403581305425957218313685865198687219299014546741445756390553063589751176208957898514412848745318168320031066478816804968738242323019334 130766, .back 2, .back 2, .back 2, .back 2, .far 3968910316290481459469489132860013135888947202069016718695877877595852705680582610190778190951399124360736966027179246472983779790247133341543204425620850250542447640431277638 118478, .far 513332599988126360639763795086478972108139831175877874601561872127947316038602033424055647623363297838125912971296669115093309169950350446893295293772145696803352111707718 117454, .back 6, .far 25786846770206660221043159165203970099161228030356346402389242691933213979747436003321056199290833982052266515338963589179990509943480473462537281291449873003713885172759257246682520848139976835418496862022103704921731918759659557498621741660462191999205299405681048128689733237258310311466921488974745829733717234769400457497100877764220743258952619385036858260343211144778 33551516, .back 6, .far 469678024263096156171119672210160399660265126676396637222044500136093949050130593267320698753194454997864974800696511087767222229805235035439091618777949567688950044013038771207948812275024135938005208351781469685423278962656445235864415009902451740377088120997512 2094814, .far 4152865708511349911285066027490601575169794389938825656092154156032502925960268359389392472071223812 7590, .back 4, .back 4, .back 6, .far 123695392437752162267297064228050704891931931398256272691508486395739593562035674118179610426939280259740379312156693933105759373264910654202755003213519732934976424014477382 130988, .far 1978673477309610648612325123510446739932804602274585692340776498257023818513288345420311610949429339028423814775734687321678526428451832353086280395566341180429444085458138694 102094, .back 4, .back 4, .far 535719672437958588452511645076804387195913613694552233936661144784210432914076877048531504973467367940 7590, .far 4152865708511349911285066027490601575169794389938825656092154156032502925960268359389392472071223812 7590, .far 537795851835910693229345467760164996194856887697882126510794742623538682039779890030891898165253913092 6566, .back 4, .far 535719672436991792080931019844454324105516193981396947179511100821506170942996574986339140091431107076 6566, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .far 1102970368515424341446414852556907384476475585948113556499279432468795258584735613519088237259265540 8178, .far 317213546516480 24, .far 535719672437958588452510752041630516876475808204322296179831866252420596449451896054893139433600596484 7590, .far 535719672437958588452510752041630516876475808204322296179831866252420596449451896054893139433600596484 7590, .back 5, .back 4, .far 537796105275778724860765483899929895016612367587143857869659537858185001227166625002371714267014511108 6566, .far 537796105275778724860765483899929895016612367587143857869659537858185001227166625002371714267014511108 6566, .far 583925464646046181221314726941602051072752288233753163364125157162939704495161760020083203628873668 8054, .far 15121341268958217710875072373595407989066104045286341663380634753164010131409362364037911631718989169874276901651030408490429375283277070060470991226305288145022973106919087261105260898447233414623951445533627811383395390346167311225986912882397483630592120997512 2094814, .far 537795352846196041671507583448299033723535104648666073749562431821235098839365919340219290096599316420 8054, .far 537795352846196041671507583448299033723535104648666073749562431821235098839365919340219290096599316420 8054, .far 538833442545653603971551571082928585551866568761022721867673228451835620512972315536812469138789251012 8054, .back 6, .back 6, .back 6, .far 3957316615500260807304157688774047101850674380257882670679740016346222659568523396848535174837730073263307347828752015073534996240885724748249936084505060591191724237678358086 130926, .back 6, .far 3957316615500260807304151141992831309566934265153058803615360076552876107485611922781934667838783032937115802479438221414728260848518391457627603033877411902612468755603828294 130414, .far 123695466153354468616478333611774686544980202827707256911016227835389918851443455180969994101117612145877645809615946199736019145925005946106303171150553583056183389907318342 118478, .far 535654791830783247533803107217072593355989966096989447707554411513651081731408617702703094488673303044 7590, .far 7759266976004178392156354497039638824836379220343882496767168558157221926951051871658518990397582049437623167308482115314215996292148718922057212875790309407025839865245254 130926, .far 535719672437958588452511645076804489559462640867859403276409706753008067237072030054655451883961858564 7590, .far 535719672437958588452511645076804489559462640867859403276409706753008067237072030054655451883961858564 7590, .back 4, .back 4, .far 537796105275778724860766383804605255557957473670541647854704567896029863067193268178938937343081462276 6566, .far 537796105275778724860766383804605255557957473670541647854704567896029863067193268178938937343081462276 6566]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_7 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨1, 1, true⟩, some ⟨0, 1, true⟩, none, none, none⟩ 103 ⟨4, 128, ⟨1, [], 1, [1]⟩⟩ [⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_8 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 0, false⟩, some ⟨0, 1, true⟩, none, none, none⟩ 103 ⟨4, 128, ⟨1, [], 1, [1]⟩⟩ [⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1, .far 531571439926076038613867335710233774815914415359605835600273275280015381911531356916795386444866665156 6452, .far 3957317621643694777358217231456181158202095957302135942781663729335956072137829928558535950923755439946291426916494974434944740134469333794746100145265587910066088815453261382 108712, .back 1, .back 3, .far 3957286427485527111966371202728695842583176829254548395642245744293758091899649809847420174114869725750254115338242718198034947601178474970503647775778985123302983063139506246 116936, .far 3957286482768179819527693281677327035132435243506017479175992134767783703936327428833152625151520526070193152730610038646199132948811400813791649978607188747582347287423077958 100520, .resid 6852444036]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_9 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 0, true⟩, some ⟨0, 1, true⟩, none, none, none⟩ 103 ⟨4, 128, ⟨1, [], 1, [1]⟩⟩ [⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_10_0 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, some ⟨0, 0, false⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_10_1 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, some ⟨0, 0, true⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_10_2 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, some ⟨0, 1, false⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1, .back 1, .far 513259123960009137095074296485447270136705172941369626261990279936281471407306382735867378203408113049831768229961036915092806536077630309185021199748331003325604572737094 131014, .far 513259125843929275155503242452659312526198267834036766388764592448417779869353077173233986513038544092796994129072843358369496935462938373645187310677156354534898338672198 130886]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_10_3 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, some ⟨0, 1, true⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_10_4 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, some ⟨1, 0, false⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1, .back 1, .back 2, .far 531502440922005843165168360519747172228668881943816468282650523073491851860262500749497318737597971140 6436, .far 531570869686402707761684551046242458184938703802148587008953395314175593155930650604371255162478541508 6436]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_10_5 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, some ⟨1, 0, true⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_10_6 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, some ⟨1, 1, false⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1, .back 1, .back 3, .back 2, .far 123695392670121059755662654399140187680244652541011488194942902096397668615827751813898312530125600052379087655851245149456024884880367397695250518985229950957062793676500550 128838]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_10_7 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, some ⟨1, 1, true⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_10_8 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, some ⟨2, 0, false⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_10_9 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, some ⟨2, 0, true⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_10_10 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, some ⟨2, 1, false⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 1, .back 3, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_10_11 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, some ⟨2, 1, true⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_10_12 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, some ⟨3, 0, false⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_10_13 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, some ⟨3, 0, true⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 3, .far 583925464646046210034081584367765432136698453795761954059155137969181798958870756184142867674970820 7988]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_10_14 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, some ⟨3, 1, false⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 960962154088094116920992859808555590815597018687699959428629656958862865662955643814656069814738777945637909255587858347432648440155946297069493489307423382595310992858339910914767762277823629593551158223640866082402952677156800003134346370792842854743932928029501512 1826766, .far 3957286431171037293957832167774312319742535864475073470348148877888477138072509714415864425392667660718840364135039529979826543184906676320944848985534905656932720423511305798 94182]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_10_15 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, some ⟨3, 1, true⟩, none, none⟩ 102 ⟨5, 129, ⟨2, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 4]) (b := []) ?_
  decide +kernel

private theorem tv_3_10 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 1, false⟩, some ⟨0, 1, true⟩, none, none, none⟩ 103 ⟨4, 128, ⟨1, [], 1, [1]⟩⟩ [⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine branch_one (q := 2) (a := 1) (rem' := 102) (cur' := ⟨5, 129, ⟨2, [1], 1, []⟩⟩) (prev' := [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩]) rfl ?_
  intro m hm
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tv_3_10_0
  · exact tv_3_10_1
  · exact tv_3_10_2
  · exact tv_3_10_3
  · exact tv_3_10_4
  · exact tv_3_10_5
  · exact tv_3_10_6
  · exact tv_3_10_7
  · exact tv_3_10_8
  · exact tv_3_10_9
  · exact tv_3_10_10
  · exact tv_3_10_11
  · exact tv_3_10_12
  · exact tv_3_10_13
  · exact tv_3_10_14
  · exact tv_3_10_15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_11 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 1, true⟩, some ⟨0, 1, true⟩, none, none, none⟩ 103 ⟨4, 128, ⟨1, [], 1, [1]⟩⟩ [⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_12 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 0, false⟩, some ⟨0, 1, true⟩, none, none, none⟩ 103 ⟨4, 128, ⟨1, [], 1, [1]⟩⟩ [⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 513258889805605223323478825254480398170323104489556346486471921513973481258958025048933855753370339260393302021321900136252154172013781328477726288048215547391161075224134 130984, .far 513317857947404401495084172939834847847159498206466883367896323981847596693387023342114462206298638763249970682597113532007154355722736647183429415211089316466323463556678 116904, .far 519551737206768539845372178527457366260262970937132033488854652473131583626790988077310340837159940 8180, .far 513258889805605223323478825254480398170456214349240608421817663767317437307220278229432464661224452033532920956496429062559795219180646464242700829093521990158054809652806 130984, .resid 1627390098, .back 2, .far 513262575314028378538966385853011918935822352031143186791819846509296652387325742363147180385354036547301710326010792636509385771276016772460548106063295387818023504037446 108712, .far 5935929694668188285581069130991885788581612163177491649520727332832174286908078081942800064563928235124026683977857961473048975479104363253609185255545583414781216103483800134 110286, .resid 3267325035, .far 4184799132117481470136130072028263256944111078666431190984698252794528187496539945534113518060583428 4518, .far 4217239466888111472080243969461197784580129144506597809174371316784889588034905601648155643825106244 7872, .resid 3133858477, .far 6195457487070153783433530915261186291607802664304814996594299711507021185134295105898677836012809147843141145153200531472898084505618483525360759268423986424342389070450642502 125096, .back 4, .far 1978643270868171354322361283930174228601307787635319333843050779365615704852549452004566145601149471929343323551898603848223341206248216133946823217729096823395386122967153222 110286, .back 2, .far 3968880039824684391938445508773320697489566861406542079051302669801125248746937956545919018908180238669658916389831528926576429798375626744967543763557710544883176952621387334 108712, .back 2, .back 2, .back 2, .back 2, .far 1978643270868171353891635454180817074097137133612857010729868004868339572634807113061184463368478642675380202176568267491996113130323112708598973169600750772290311138518746694 100520, .far 120120269316865187269569544793455552491720032590332789207817087419974471308732028981804240414269392036179934062817862107809132321648813773242482307732874288208488033772273336387228647123474935135775837438123899610555802485273399518448772805079817072419012608063786312 1866142, .far 265751471920874787123890515459088580632398801234592709887886426208823444074493629981008283431472216580 6566, .far 1462220839128391462746153597642487032254357832002 264, .far 265848285950700792874791811964740188178365202626939567410511834021918884970547583098241368112926571012 6566, .far 265848285950700792874791811964740188178365202626939567410511834021918884970547583098241368112926571012 6566, .far 1231608502347157224509143357183283042061605931745075209832241410665298741820515856057537404186876309475791123947338690929510030624614153319658980003202448189672802793358907790999986793972298441705110972049784328181006128349815061405326687417412749993258778624093765512 2057048, .far 2967964876818175587141228185673855512153296826468647752047453774221772438834907642962984199583724585458521925890008740071283557839418977094551842357439857525609026501410257478 110286]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_13 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 0, true⟩, some ⟨0, 1, true⟩, none, none, none⟩ 103 ⟨4, 128, ⟨1, [], 1, [1]⟩⟩ [⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 4, .far 7729078731994588773169520663173251283340915789334995960442307895662578594887430886143884947452817439450395438475562266093756986404620573964184987330384024733308698900821574 116908, .far 123665204429260709805936526902375677974924871955097965394023451151028753666384068657017048856658380989688710923872219315595963089996335461152354324520588474303898346272585286 116908, .far 3968880039824459446396178049049320323873588754888205533214014229780996622465938842205625704593307829845187036923663435090441681495725913589389283521772535991872498770583221830 116908, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 3, .back 2, .back 2, .back 2, .back 3, .far 498163040104671506474777019028592465267139937434745185840784631187383981101149351117398404527510809118171637123355923136014771077918109484221991743811262454428038920652358 67752, .back 2, .back 3, .far 7744170896184572928367592705626337240755458857082084915851230762374182190852627295889142859877736230301362711722568152256629080476087728952501004659645918678541557218408006 67756, .back 2, .far 4184799132117481470136590384804915902997020686629568479428545345132168012645531732956128015705717252 4518, .far 531534366425621645540894246945773612727623877754169663487207377938452297416192458469434261052135062020 4518]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_14_0 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨0, 0, false⟩⟩ 102 ⟨5, 129, ⟨3, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_14_1 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨0, 0, true⟩⟩ 102 ⟨5, 129, ⟨3, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 531502433002009849159552999340190506779512825370995981845374326999935420015336914752580264700814572228 6452]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_14_2 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨0, 1, false⟩⟩ 102 ⟨5, 129, ⟨3, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 324403039781655635023072531574203794113376860178089883081851787226234738011505198586883123431086340 8048, .far 150958497008678147900342096783323651760357622539583219409632856247260534346187902947347075747186452370742331567487961729373037019122813900564994582617787848105034237914694 131046, .far 90575098211533486264477223487511349505681337673531930925740484528257595646083650842872903276711804967004800164774737068438700790152217874266966742351559978302267633741382 130886]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_14_3 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨0, 1, true⟩⟩ 102 ⟨5, 129, ⟨3, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 797253398043144796472216296466170976393166193648742321290847230810890757702104534607887155521589885636 6452]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_14_4 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨1, 0, false⟩⟩ 102 ⟨5, 129, ⟨3, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.resid 2460855813, .resid 2446657396, .far 4152865693036942913003101257802042072943149399345922337787865766529136136333144663827012045311589060 6452, .far 4250186602361089396612072676469263530220673963686830416781969853066958486817379843679447680079116996 6964, .far 4217873019187056372466304683264306381664273250051001808588193956844637291708944149330264553840196292 6452, .resid 2452336858, .resid 2460855983, .back 2, .far 7778225010253177249513693889548132772435696096927604998319708467199958766702485735510286174432844233847566750475731500012087406500942918257568523499391818058929379319184966 116908, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_14_5 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨1, 0, true⟩⟩ 102 ⟨5, 129, ⟨3, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 3, .back 3, .far 535654791815308958552656345160425092211074160635170122915465595541623630989385385645576040278329932484 6452, .far 535654791815308958552656345160425092211074160635170122915465595541623630989385385645576040278329932484 6452, .far 536692881514766520852700325763291474131414499044128119134010764991478057569968094364353537869862681284 6452, .far 936357415821398548306766376465720199591071336777576194274877345071134453615230281082586613385028188676 6566]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_14_6 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨1, 1, false⟩⟩ 102 ⟨5, 129, ⟨3, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 469678024263002803969059354250323281736573942133012185812346645526449951868277027607807265104858565022784864718085807754296659141700770309646571627513709435626344841925927613413933402086461286383514263729123212975355082114156354912233562814612675342893056121197512 2096854, .far 176008300990464 28, .far 4217239420481885636211242727286062161636018084173758561312102953426084323759618448201477456224335812 8182, .far 176489337327616 28, .far 4184799132117481470136130072028263256944117037009094055884255378577205542193206251990171008154745348 4518, .far 4201779603275600771735907905881299284443804675906799244579629291641856575129502904991909070638168580 6566, .far 2141060021566761036122216802500017661617882647300040181344545621230049233736141970693582432065558020 8050, .far 1962460461133904581120051055661515031743208390750612732228520397640894233779500962100773742411595848167331254568573222444468539737396016451351539077681331318989040883510854 130926, .far 1932298245815020496592252409163617133206379754131650946110174197126262638571107202780693699365911390574911851217989668018297049470586912437043501253290780431147108986695238 126830, .far 4266660209253775874521584343070136397178529423067738088454479115138293652098345044247562948685347332 6566]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_14_7 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨1, 1, true⟩⟩ 102 ⟨5, 129, ⟨3, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_14_8 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨2, 0, false⟩⟩ 102 ⟨5, 129, ⟨3, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 33219377386129882544780103008156731592696619547149860144918438636015200621445199445750157573005261508 6452, .far 123695392443150858820748797593963799809918477910796983534945351368148085233146382271243045528809614363064724385402471882259271109972801156321675690152719213997479249990088262 117454, .far 123715677491184274605517110334853931704336844688919564881281885033016026487110416859614534658835671678937332825831147950598595030793229188368562437999446023084687659616925254 117454, .far 123696807673661525263685335160772001911559165353972204958040939696157905980348966747565340433851608808297629238425441006688144949622403016190918489042503295518910048604479046 117450]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_14_9 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨2, 0, true⟩⟩ 102 ⟨5, 129, ⟨3, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.resid 3673413691, .resid 3673413861, .far 537730971229694595585594024286769175227602272168393816041466415759600177080541483974732880138419059204 6566]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_14_10 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨2, 1, false⟩⟩ 102 ⟨5, 129, ⟨3, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 4, .back 4]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_14_11 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨2, 1, true⟩⟩ 102 ⟨5, 129, ⟨3, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 531534366425621645540893807244016810200050954864719929553510957269842026302262500735049899895844518404 4518, .back 4, .back 4]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_14_12 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨3, 0, false⟩⟩ 102 ⟨5, 129, ⟨3, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.resid 5439716071]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_14_13 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨3, 0, true⟩⟩ 102 ⟨5, 129, ⟨3, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_14_14 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨3, 1, false⟩⟩ 102 ⟨5, 129, ⟨3, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .back 2, .back 2, .back 2, .far 265751471920874787123890515459088580632398807192935372752785983334606121429190296287464340921566378500 6566, .far 265815845647351044956418684120852739390570573164349888236312199859566612766505591717813730661495749124 6566, .far 1462220839128391462825536503251957852749559759170 264, .far 265848285950700792874791811964740188178365208585282230275411391147701562325244249404697425603020732932 6566]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_14_15 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 1, false⟩, some ⟨0, 1, true⟩, none, none, some ⟨3, 1, true⟩⟩ 102 ⟨5, 129, ⟨3, [1], 1, []⟩⟩ [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

private theorem tv_3_14 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 1, false⟩, some ⟨0, 1, true⟩, none, none, none⟩ 103 ⟨4, 128, ⟨1, [], 1, [1]⟩⟩ [⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine branch_one (q := 3) (a := 1) (rem' := 102) (cur' := ⟨5, 129, ⟨3, [1], 1, []⟩⟩) (prev' := [⟨4, 128, ⟨1, [], 1, [1]⟩⟩, ⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩]) rfl ?_
  intro m hm
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tv_3_14_0
  · exact tv_3_14_1
  · exact tv_3_14_2
  · exact tv_3_14_3
  · exact tv_3_14_4
  · exact tv_3_14_5
  · exact tv_3_14_6
  · exact tv_3_14_7
  · exact tv_3_14_8
  · exact tv_3_14_9
  · exact tv_3_14_10
  · exact tv_3_14_11
  · exact tv_3_14_12
  · exact tv_3_14_13
  · exact tv_3_14_14
  · exact tv_3_14_15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_3_15 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 1, true⟩, some ⟨0, 1, true⟩, none, none, none⟩ 103 ⟨4, 128, ⟨1, [], 1, [1]⟩⟩ [⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 265751471920874787123890955160845383159971730076566590273882492281813371115688817029697397552932993540 6566, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2]) (b := []) ?_
  decide +kernel

private theorem tv_3 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨0, 1, true⟩, none, none, none⟩ 105 ⟨2, 128, ⟨2, [], 0, [1]⟩⟩ [⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine branch_one (q := 1) (a := 1) (rem' := 103) (cur' := ⟨4, 128, ⟨1, [], 1, [1]⟩⟩) (prev' := [⟨3, 127, ⟨0, [], 0, [1, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩]) rfl ?_
  intro m hm
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tv_3_0
  · exact tv_3_1
  · exact tv_3_2
  · exact tv_3_3
  · exact tv_3_4
  · exact tv_3_5
  · exact tv_3_6
  · exact tv_3_7
  · exact tv_3_8
  · exact tv_3_9
  · exact tv_3_10
  · exact tv_3_11
  · exact tv_3_12
  · exact tv_3_13
  · exact tv_3_14
  · exact tv_3_15

def grp : List Move := [⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 1, true⟩]

theorem group_ok : ∀ m ∈ grp, TreeOK (baseTable.set 2 0 m) 105 cur2 prev2 := by
  intro m hm
  simp only [grp, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact tv_0
  · exact tv_1
  · exact tv_2
  · exact tv_3

theorem step_proof : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro M _run hA hB hx live used form loopfree hne
  apply finish_group grp group_ok M hA hB _ ⟨live, used, form, loopfree, hne⟩
  obtain ⟨w, d, hz⟩ := hx
  refine ⟨⟨0, w, match d with | .left => true | .right => false⟩, ?_, ?_⟩
  · fin_cases w <;> cases d <;> simp [grp]
  · cases d <;> simpa [Move.command] using hz

end OMA.BB4L

theorem OMA.solution : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 :=
  OMA.BB4L.step_proof
