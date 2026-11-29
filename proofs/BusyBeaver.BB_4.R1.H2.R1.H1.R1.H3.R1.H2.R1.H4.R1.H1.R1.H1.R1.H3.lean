import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-! Step BusyBeaver.BB_4.R1.H2.R1.H1.R1.H3.R1.H2.R1.H4.R1.H1.R1.H1.R1.H3: enumerate every machine in this case with a verified search tree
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
  [2930234279, 3268179812, 3268243766, 3330584823, 3330638645, 5792616725, 6328050068]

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
private theorem tv_12_0 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, false⟩, none, none, some ⟨0, 0, false⟩⟩ 104 ⟨3, 129, ⟨3, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_12_1 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, false⟩, none, none, some ⟨0, 0, true⟩⟩ 104 ⟨3, 129, ⟨3, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_12_2 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, false⟩, none, none, some ⟨0, 1, false⟩⟩ 104 ⟨3, 129, ⟨3, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_12_3 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, false⟩, none, none, some ⟨0, 1, true⟩⟩ 104 ⟨3, 129, ⟨3, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .far 564789740069029480840461249953866829473787136062677852302970750993199065367856077386079975618339945156 6436, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_12_4 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, false⟩, none, none, some ⟨1, 0, false⟩⟩ 104 ⟨3, 129, ⟨3, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_12_5 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, false⟩, none, none, some ⟨1, 0, true⟩⟩ 104 ⟨3, 129, ⟨3, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_12_6 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, false⟩, none, none, some ⟨1, 1, false⟩⟩ 104 ⟨3, 129, ⟨3, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .far 176489337327616 28, .far 176489337327616 28, .back 2, .back 2, .back 2, .back 2, .resid 3268179812, .back 2, .back 2, .resid 3268243766, .back 2, .back 2, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .far 158897689071616 16, .back 2, .back 2, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_12_7 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, false⟩, none, none, some ⟨1, 1, true⟩⟩ 104 ⟨3, 129, ⟨3, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_12_8 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, false⟩, none, none, some ⟨2, 0, false⟩⟩ 104 ⟨3, 129, ⟨3, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 1, .back 1, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_12_9 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, false⟩, none, none, some ⟨2, 0, true⟩⟩ 104 ⟨3, 129, ⟨3, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .far 535719672437958588452511644967791404412475261901259616128484429292512187940061053120004658298741602820 7590, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_12_10 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, false⟩, none, none, some ⟨2, 1, false⟩⟩ 104 ⟨3, 129, ⟨3, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 33324301863709694583205470020999990871873116389071330598115538096457272493391613470739375816047606468 7460, .back 2, .back 2, .back 2, .back 2, .far 123710547255613018228348411142505057998181807326591802087084713443152720578991573927422672915048542396672609685286737146873183725142089826459437681397706171346370189434244678 108680, .far 33324301862863747758072422942693685667775374140060454685609249629091043268696349166321056544265878212 6436, .far 33324301862863747758072422942693685667775374140060454685609249629091043268696349166321056544265878212 6436, .back 1, .far 33316191787932682377736156598914966886223234806159449376287367214012985907029481669612886881256618692 7460, .back 1, .back 2, .far 33219377757385355898277081858715304570771141284586892889938203287529480888112359133694943721106193092 7460, .far 33219377757385355898276676558133420927633009508555753967628598589638704107931478782157032455755807428 7460, .back 1, .back 1, .back 1, .far 33324301862863747758072422942670756233134962517823909274072126980467489602466138895666472843510561476 6436, .far 33316825387602761454514027023499840123257968601806097646525348845911755301899924037244478057938434756 7460, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .far 292557074731008 16, .back 1, .back 1, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_12_11 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, false⟩, none, none, some ⟨2, 1, true⟩⟩ 104 ⟨3, 129, ⟨3, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_12_12 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, false⟩, none, none, some ⟨3, 0, false⟩⟩ 104 ⟨3, 129, ⟨3, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .back 1, .back 1, .back 1, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_12_13 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, false⟩, none, none, some ⟨3, 0, true⟩⟩ 104 ⟨3, 129, ⟨3, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .far 536757350281195532872615358492203716537724874320483686661734336460720318259353129207831094972915923652 6452, .back 2, .far 531502187514040085965642202681092313363634147027691918511586086949836956303087332566506009098599798852 5154, .back 1, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_12_14 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, false⟩, none, none, some ⟨3, 1, false⟩⟩ 104 ⟨3, 129, ⟨3, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 265848285950459093781895776145822760367315941476695623899302162740267364760434166218489429221393316356 6582, .back 2, .back 2, .back 2, .back 2, .far 265848285950459093781895776145822760367315941476695623899302162740267364760434166218489429221393316356 6582, .back 4, .back 2, .far 265848285950700792874790932453910276139915296404984445588589673730943430253204241734037520441902381572 6582, .back 2, .back 2, .far 265848285950700792874790932453910276139915296404984445588589673730943401524948649457557862864025303556 6582, .far 265848285950700792874790932453910276139915296404984445588589673730943430253204241734037520441902381572 6582, .far 132972806400131787462680300812138523993812435233339686815872283104653858142593423390773900627591307396 6198, .far 265848285950700792874790932453910276139915296404984445588589673730943430253204241734037520441902381572 6582, .far 265864506102254817282127522506354018233830808776195536236374642091880185184917747951553620511735953924 6582, .back 5, .back 4, .back 4, .back 2, .back 2, .back 1, .far 265815845647351044956417804610022827352120660984052103549490482442808471068244053726862889808904075780 6582, .back 1, .back 1, .back 1, .far 1461685619159542453087059722587838309099027562818 256, .far 567916026269696 16, .far 567916026269696 16, .resid 6328050068, .far 730845597523764703584909509417882184568991121474 376, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .far 567916027187200 16, .back 1, .far 1978688499449108081510429876426208642789384085181360674183466080467245186961416341708312689709492965438102147427948524961864574066858269178806597684523380828687498924463748678 118510, .back 4, .back 4, .back 4, .back 1, .back 1, .far 265848285950700792874790932453910276139915296404984445588589673730943420626982711413746584750429059588 6582, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 3, .back 3, .back 2, .back 2, .back 2, .back 2, .back 2, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 2, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_12_15 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, false⟩, none, none, some ⟨3, 1, true⟩⟩ 104 ⟨3, 129, ⟨3, [], 1, []⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 3, .far 531502187514040085965642202681092313363634147027691918511586086949836956303087332566506009098599798852 5154, .far 535719672437958588452511644967791404412475261901259616128484429292512187940061053120004658298741602820 7590, .far 535719672437958588452510751932617431729488429237722509031906588791924717152440919120242345848380340740 7590, .far 535719672437958588452511644967791404412475261901259616128484429292512187940061053120004658298741602820 7590, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1]) (b := []) ?_
  decide +kernel

private theorem tv_12 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, false⟩, none, none, none⟩ 105 ⟨2, 128, ⟨2, [], 0, [1]⟩⟩ [⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine branch_one (q := 3) (a := 1) (rem' := 104) (cur' := ⟨3, 129, ⟨3, [], 1, []⟩⟩) (prev' := [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩]) rfl ?_
  intro m hm
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tv_12_0
  · exact tv_12_1
  · exact tv_12_2
  · exact tv_12_3
  · exact tv_12_4
  · exact tv_12_5
  · exact tv_12_6
  · exact tv_12_7
  · exact tv_12_8
  · exact tv_12_9
  · exact tv_12_10
  · exact tv_12_11
  · exact tv_12_12
  · exact tv_12_13
  · exact tv_12_14
  · exact tv_12_15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_0 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, true⟩, none, some ⟨0, 0, false⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 531501965722251513656828793964212016917555746361701917509437951778904976723032471022067100204973175812 4404, .back 2, .far 3957769494675904269058341821112794969039504017297348091017648791891008241632730551326934912017391012044554550126351423661931910829728218773100093143160294356576801678573946438 100520, .far 4080951628222079378795714841287517591379417703182674121369495782269077326734794420723223861830842435325960265265548623789937370267924167488905439949697377751113861859199927878 100520, .resid 3330584823, .far 531501965722251513656828793964212016917555746361701917509437951778904976723032471022067100204973175812 4404, .back 2, .resid 5792616725, .far 531501965722251513656828793964212016917555746361701917509437951778904976723032471022062827391118488580 4404, .far 3957286427485527111805477507569384677388152163824348607060225204075927048380217438071964156678707430574249622106356544111449492273485124824747031299860098363630867932754466374 117450, .far 531501997402235843673077286044820845048702562015314969863189057963169352079848508712133178955818613252 7590, .far 531501997402235843673077286044820845048702562015314969863189057963169332827405017745899143724638681604 7590, .far 531501997402235843673077286044820845048702562015314969863189057963169332827405017745899143724638681604 7590, .far 531501997402235843673077286044820845048702562015314969863189057963169352079848508712133178955818613252 7590, .far 531501997402235843673077286044820845048702562015314969863189057963169352079848508712133178955818613252 7590, .back 5, .far 531501997402235843673077286044820845048702562015314969863189057963169352079848508712133178955818613252 7590, .back 4, .far 531501997402235843673077292914322232907060835435175655526225762120812751984767799885343486409705536004 7590, .far 531501997402235843673077286044820845048702562015314969863189057963169352079848508712133178955818613252 7590, .far 531501997402235843673077286044820845048702562015314969863189057963169352079848508712133178955818613252 7590, .far 531501997402235843673077286044820845048702562015314969863189057963169351929439079702087865611042437636 7590, .back 2, .far 531501997402235843673077286044820845048702562015314969863189057963169351929439079702087865611042437636 7590, .back 3, .back 3, .far 3957769494675904269058341821112794969039458595422416359645091517755863205393961106015026233807098626908887547478237918482120779327641957106592088955092202452623881904797500998 100520, .back 2, .back 2, .back 2, .resid 3330638645, .far 531501965722251513656828793964212016917555746367514929197797180987438330431471637072043574212299863044 4404]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_1 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, true⟩, none, some ⟨0, 0, true⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_2_0 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨0, 0, false⟩, some ⟨3, 0, true⟩, none, some ⟨0, 1, false⟩, none⟩ 102 ⟨5, 129, ⟨1, [0, 1], 1, []⟩⟩ [⟨4, 128, ⟨0, [1], 0, [1]⟩⟩, ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_2_1 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨0, 0, true⟩, some ⟨3, 0, true⟩, none, some ⟨0, 1, false⟩, none⟩ 102 ⟨5, 129, ⟨1, [0, 1], 1, []⟩⟩ [⟨4, 128, ⟨0, [1], 0, [1]⟩⟩, ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_2_2 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨0, 1, false⟩, some ⟨3, 0, true⟩, none, some ⟨0, 1, false⟩, none⟩ 102 ⟨5, 129, ⟨1, [0, 1], 1, []⟩⟩ [⟨4, 128, ⟨0, [1], 0, [1]⟩⟩, ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 3957769494445566912370758382200966777530261105346769383545261096612050787528250559315648511869680787695144798032413617562505407657930609386014719748259351190307770793779486278 109740, .back 2, .far 4152390539689193925820278447526131701488219451169886933121509696093129530189265384099692157826242628 4096, .far 3957769494445566912370758382200966777530261105346769383545261096612050787528250559315648511869680787695144798032413617562505407657930609386014719748259351190307770793779486278 109740]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_2_3 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨0, 1, true⟩, some ⟨3, 0, true⟩, none, some ⟨0, 1, false⟩, none⟩ 102 ⟨5, 129, ⟨1, [0, 1], 1, []⟩⟩ [⟨4, 128, ⟨0, [1], 0, [1]⟩⟩, ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_2_4 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨1, 0, false⟩, some ⟨3, 0, true⟩, none, some ⟨0, 1, false⟩, none⟩ 102 ⟨5, 129, ⟨1, [0, 1], 1, []⟩⟩ [⟨4, 128, ⟨0, [1], 0, [1]⟩⟩, ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_2_5 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨1, 0, true⟩, some ⟨3, 0, true⟩, none, some ⟨0, 1, false⟩, none⟩ 102 ⟨5, 129, ⟨1, [0, 1], 1, []⟩⟩ [⟨4, 128, ⟨0, [1], 0, [1]⟩⟩, ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_2_6 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨1, 1, false⟩, some ⟨3, 0, true⟩, none, some ⟨0, 1, false⟩, none⟩ 102 ⟨5, 129, ⟨1, [0, 1], 1, []⟩⟩ [⟨4, 128, ⟨0, [1], 0, [1]⟩⟩, ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 6, .back 6, .far 3957286427485527111805477507566262928837972559215559274579834788167105374756249649356284622629004367340620532721465037330593586194564831380050832260775900245730467886184494662 131022, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .far 3965015502531786574238226602889379511335808912810778198467064327422964154058860652483249881311762587400551138854678258026359589490153916687544285159948186158575408061793417798 126092, .back 2, .back 2, .back 2, .back 3]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_2_7 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨1, 1, true⟩, some ⟨3, 0, true⟩, none, some ⟨0, 1, false⟩, none⟩ 102 ⟨5, 129, ⟨1, [0, 1], 1, []⟩⟩ [⟨4, 128, ⟨0, [1], 0, [1]⟩⟩, ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_2_8 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 0, false⟩, some ⟨3, 0, true⟩, none, some ⟨0, 1, false⟩, none⟩ 102 ⟨5, 129, ⟨1, [0, 1], 1, []⟩⟩ [⟨4, 128, ⟨0, [1], 0, [1]⟩⟩, ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 4080951627993534558073353385835712779502958247268281240626788414925247866778479232069194317955710863254240121731731398746725914885250486035451636980704338457126877742159060550 109740, .back 2, .back 2, .back 2, .back 2, .far 949496270436100448171684045339377051317124305743705144307999204579836592304726450247406646536860929560557153959874465119124927862328973529244753473108597457379271376223266683991057333255034509823143482153144769382672518351163710351199004161064050478153333107670801551963963518679608617497983377315651285394611645588105739167372132119178403999376810622298997004470524656299282482422578115810632500463748289864122369883176641247441075347771548098477990893899713757473131657785102016500402377278300594158594251998130142029359014718251140983967622274554035166662264107117611119645183875745193993039599848047209337859460766569021786369033877022029207073016481142126638090237727852556183643941735741281591635624360414745049825517787847014912142177829604861701961952669462362206416959420604537335084950142688984375071938888361485568688658493791044489051471797741862089654943799798513651195366995519564809356024665285813718526233284366426896971702676964190589913569998838963523181461394687206846785735492244018351523953433866063504731836326223937904941787992653636998774824251523397494691947872696163032998303876738914556814352939184963655908566426683581306052784818097744121483182299806421400773264254992629420914719683584653375595133779794681288263502142531746058876240457958729450774946127814121220761140798047121756539338432868694876832980600536880780459271396641895731778797327582043181512021634477679482633459808777302053345176161180506751502518484559759873301202915097601813118883814338646341502607143352322111471746233582243100770597864368702340817036890552581666659138477728133288361170713717915212985921063408959764475908566906202165384347635117935247022816762299616747263931842947692802549437404027901687463735161319629255595119827931195967864332539627660748648063282604417845206432764841982182060575076236053341906788301023459858320989084213979813861308518528934683401754857456279539780016125876297810733956823902413890162563855436885306636479358216744554055834178650247777612870521328549240816053960578026894962063683763300846219970583562966298544165214201025962810239506042004223127533240899720172800068457545381250752264958332579692263556126586255461558944146697568485017444934406348988502742666245950923497180224815244828848323669871573385219431791611564254374510778623811499339357584652810922545287523819954010600123752104546196587030060754013440933509965349448221511725042959027446243178330298447285193927346282655045830903768419355673560377169012832153737391867570066092946602566508782710069224574181355872343194626156195387637702221421313091608481584180235322241154642439361194102237930895792086305843325059216947984124372394989073966960714590318931595815033501616340002148046673887639670024597770545766367467668856503844840218506371917615102038065022451345780862383432548055265031638809229606675541785012109954760712408016829216502297423574104721210379045426966508085460489834213256963921156345589354008600474767599108479795427598860167308511016027599971344838744911197730213015749656829236398628978620940366469696052073339585529069701420425238049419004878240204588584782840133448065189427237675314661864385199710062803461150265969122297490396612241029121611324000356140002978438480096917520505389544364831209142701695912095972335675440755964420041062459216909854625102566005494993490099919694520745213211634364126051491585249245337598323610036427087675800157752810810867691820628457854994337175579721545317850887495311807364012597154319177734320297574883170700632788618605392205745749877854913129008710535602882625480425193144175227385964921600220674897636199805153664484451966321838130768987966434431411470655444430950457808286960809533328880463011533009606920794811735211153333283045379791727045954068189919346459954830636743361082636243774044694166295544308998436148686479940616923092223972318962838543600428102434968783657434194014707880796145899269135006514129326294626498812907301391295099202126532453086335089090841064853396146360145188611051009504514127462 2342287434266842867171292, .back 2, .far 4080951627993534558073353385835712779502958247268281240626788414925247866778479232069194317955710863254240121731731398746725914885250486035451636980704338457126877742159060550 109740]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_2_9 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 0, true⟩, some ⟨3, 0, true⟩, none, some ⟨0, 1, false⟩, none⟩ 102 ⟨5, 129, ⟨1, [0, 1], 1, []⟩⟩ [⟨4, 128, ⟨0, [1], 0, [1]⟩⟩, ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_2_10 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 1, false⟩, some ⟨3, 0, true⟩, none, some ⟨0, 1, false⟩, none⟩ 102 ⟨5, 129, ⟨1, [0, 1], 1, []⟩⟩ [⟨4, 128, ⟨0, [1], 0, [1]⟩⟩, ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 22880651898656290767570636787657283856245981506 264]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_2_11 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨2, 1, true⟩, some ⟨3, 0, true⟩, none, some ⟨0, 1, false⟩, none⟩ 102 ⟨5, 129, ⟨1, [0, 1], 1, []⟩⟩ [⟨4, 128, ⟨0, [1], 0, [1]⟩⟩, ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_2_12 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 0, false⟩, some ⟨3, 0, true⟩, none, some ⟨0, 1, false⟩, none⟩ 102 ⟨5, 129, ⟨1, [0, 1], 1, []⟩⟩ [⟨4, 128, ⟨0, [1], 0, [1]⟩⟩, ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .far 1832890943271965955472971612703260784686566346635986904700873613038238788379084560815334639127527304924624087790796493088082774949794757990227720503870692960465625362736413942179616447037613330013516734004149307274667144925787581863278459098442523213824033757512 1536860, .far 3864539365997294386591307117485326555613853620042508420335120068046684541781730728133480517847677071629669777243458070238684334938014062717851236040092956528263810911877190 126404, .far 143645740109824 16, .far 143645740109824 16, .far 531501997402235740408087487114966701906703478515928416344867851290335351741142118621645001008567301124 7668, .back 2, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_2_13 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 0, true⟩, some ⟨3, 0, true⟩, none, some ⟨0, 1, false⟩, none⟩ 102 ⟨5, 129, ⟨1, [0, 1], 1, []⟩⟩ [⟨4, 128, ⟨0, [1], 0, [1]⟩⟩, ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 3]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_2_14 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 1, false⟩, some ⟨3, 0, true⟩, none, some ⟨0, 1, false⟩, none⟩ 102 ⟨5, 129, ⟨1, [0, 1], 1, []⟩⟩ [⟨4, 128, ⟨0, [1], 0, [1]⟩⟩, ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .far 258593775731220129630306199324721080068185320655505148277272679630827800341509468444433929780597013405402510368895255887149327759696008844679226107196166427575064102872090108816251855447747691760342450727879618644027028531838122831716293134249874132245807661100339664935353053564371501895334886631562394230986264095768356615261656870227365809215209758891541850423519789580813114662934902796006599620939105082984373124005519661885911144534660638594322275985091878412386066764012884453322239719168734843141604033830136884047189317214840043750002676785392273789539755721336653461193476182882163865282443149770438867810829424975702168383455995212648333817957637532857817730368693379272191857136673503686325657480858038846575967269545811786667786191685247704138376891061643380843951021388155491280473487591728940664640200426061914916408714522455274770756174641918377527719419656998353508294477726055790113508697713063683360237458477092342761448762452000567098115724671434058209636373584856038481163333286393009448191149359487909318794685784385155238732949417354255707544687330984089002015609277672811876322453909199120000794434550473890786726922055517934721736093512983193670832953867985572761606995374370380290029121078304941442439437308948965796661350589962719987432353624348048410389197741813201436526131672455987708923200760929402522902604126248422310113595809305442905330991258017561270076175478271126111225501914229728441651513112210625805436669587976790 481468462640508, .far 143645740109824 16, .far 143645740109824 16, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_2_15 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, some ⟨3, 1, true⟩, some ⟨3, 0, true⟩, none, some ⟨0, 1, false⟩, none⟩ 102 ⟨5, 129, ⟨1, [0, 1], 1, []⟩⟩ [⟨4, 128, ⟨0, [1], 0, [1]⟩⟩, ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .far 3968880040054578886987062544030079368541726726969104964636639878169351895842656182330562416613255200509120173518993924455397301955340051875484537431482844746745958940560848454 116908, .far 3957890261473498558569322452701635193653039501993618384213492270231746562864365832181013740884568761314574019865945543889670512179044560700665746833000553367409949052328998470 116908, .back 2, .back 2, .far 4154377841159407287532439434794814761068075238811545532239693707201614312695838620896693507608549479065945586540335614713130689531852631926216917112116529993459926851939989062 116908, .back 2, .back 2, .far 3957890261473498558569322452701635193653039501993618384213492270231746562864365832506862411393152367152041112695879766792418193046367159835629020832544251568820102548375467590 116908]) (b := []) ?_
  decide +kernel

private theorem tv_13_2 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, true⟩, none, some ⟨0, 1, false⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine branch_one (q := 1) (a := 1) (rem' := 102) (cur' := ⟨5, 129, ⟨1, [0, 1], 1, []⟩⟩) (prev' := [⟨4, 128, ⟨0, [1], 0, [1]⟩⟩, ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩, ⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩]) rfl ?_
  intro m hm
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tv_13_2_0
  · exact tv_13_2_1
  · exact tv_13_2_2
  · exact tv_13_2_3
  · exact tv_13_2_4
  · exact tv_13_2_5
  · exact tv_13_2_6
  · exact tv_13_2_7
  · exact tv_13_2_8
  · exact tv_13_2_9
  · exact tv_13_2_10
  · exact tv_13_2_11
  · exact tv_13_2_12
  · exact tv_13_2_13
  · exact tv_13_2_14
  · exact tv_13_2_15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_3 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, true⟩, none, some ⟨0, 1, true⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 3957799686144965484701576416931071180435821878628710740951335440205070664724011236390593984155864173117843278575593775080743326334823099603652103600273706518887646436495679046 109740, .back 2, .back 2, .back 2, .far 3968910231523858018566102388616991813033945369048490700495514359198589622766146041085159657344109914415901579622988684270487692186328341767311927219693180856928639775721616966 109708, .far 3957799686144965484701576416931071180435821878628710740951335440205070664724011236390593984155864173117843278575593775080743326334823099603652103600273706518887646436495679046 109740, .back 2, .back 5, .back 4, .far 531567574968091860714535164814211463138958494192527216294261832055215915078357675124576517274936031748 6566, .far 531567574968091860714535164814211463138958494192527216294261832055215915078357675124576517274936031748 6566, .far 7759325714045871668658610552276391984378415612672254124530300626036061187866780631273944626640655856823657341175965072710662661039992637805270036491797721357845239958599238 126092, .far 535719672437958588452509982675917709267678384206763671724078344183845000828991283138414366454360062468 7462, .far 535719672437958588452510752042469075871245552504228984225022245803834913677652650319139673992459205124 7462, .far 537795851836873713052599613045541241067984487383357440702455800284482973091138076110329216217028508164 7462, .far 535719672437958588452511645077643048554232385167766091321600086304422384465272784318901986442820467204 7462, .far 568942091226252896018843976698106392550802217719729071320558494838881912903511460045648514390972971524 7462, .far 564789732397485166155119183915674448358003017815334530552563750378003411318359356619911234251040766468 7462, .resid 2930234279, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_4 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, true⟩, none, some ⟨1, 0, false⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_5 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, true⟩, none, some ⟨1, 0, true⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_6 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, true⟩, none, some ⟨1, 1, false⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 145207477735424 16, .far 145207477735424 16, .back 5, .far 45851203931941162244329599379427285801729261890 256, .far 145216076255232 16, .back 4, .far 531502440922007731439361506854947793852284151663168966625250131520328168279483296812569933287977400836 6566, .far 531502440922007731439361506854947793852284151663168966625250131520328168279483296812569933287977400836 6566, .back 1, .back 1, .back 2, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_7 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, true⟩, none, some ⟨1, 1, true⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_8 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, true⟩, none, some ⟨2, 0, false⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_9 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, true⟩, none, some ⟨2, 0, true⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_10 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, true⟩, none, some ⟨2, 1, false⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .back 2, .back 2, .back 2, .back 1, .back 1, .back 1, .back 2, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_11 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, true⟩, none, some ⟨2, 1, true⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_12 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, true⟩, none, some ⟨3, 0, false⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.far 490615115255028423770293909866615927439966857886154258508570160088646772473903246137848674704915395103110405525197831647787008491621343814364665729737301759482610901239366 65536, .far 490615115255028423770293909866615927439966857886154258508714454544931837124645571972539262757869993317561952517783393793941599938871684386406597582411011010008308180239942 65568, .far 535686733143689470281649566289229602339608942431167660640138441864281881757001476323566359273480927748 4518, .back 1, .back 1]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_13 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, true⟩, none, some ⟨3, 0, true⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_14 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, true⟩, none, some ⟨3, 1, false⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := [.back 2, .back 2, .far 275742580527299626394004805383315102798135267607248014841966713081762995325379099194928234485520452 4096, .far 498163040090941911154924973424616053498816488436609041284858216344836119946340402440186433233338607870448070200006979462731249551922210895934828507724993414211535270426950 68202, .far 498163040090941911154924973424616053498816488434618933581978590502819601025143575867929178248828552475247267048441142424181063574104319767929214564951368003681476179507526 68202, .far 531534366425621763558029449658814671084934717278579221595084269837512987953089799524486908169037036036 4518, .far 531534366425621763558029449658814671084934717278579221595084269837512973513757109578869354437613206020 4518, .back 2, .back 2, .back 2, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 3, .back 1, .back 1, .back 1, .back 1, .back 1, .back 2, .back 2, .back 1, .back 1, .far 4184799132117481470136590384804912716631711481930189956367360876904346571741896068708168388021598724 4390, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 1, .back 3, .far 651069884469248 16, .back 2, .far 88119914270720 16, .far 88119914270720 16, .back 1, .far 88119914270720 16, .back 2]) (b := []) ?_
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem tv_13_15 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, true⟩, none, some ⟨3, 1, true⟩, none⟩ 104 ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩ [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine checkTree_sound (fuel := 8) (a := []) (b := []) ?_
  decide +kernel

private theorem tv_13 : TreeOK ⟨some ⟨1, 0, false⟩, none, some ⟨2, 1, true⟩, none, some ⟨3, 0, true⟩, none, none, none⟩ 105 ⟨2, 128, ⟨2, [], 0, [1]⟩⟩ [⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩] := by
  refine branch_one (q := 3) (a := 0) (rem' := 104) (cur' := ⟨3, 127, ⟨3, [], 0, [0, 1]⟩⟩) (prev' := [⟨2, 128, ⟨2, [], 0, [1]⟩⟩, ⟨1, 129, ⟨1, [], 0, []⟩⟩, ⟨0, 128, ⟨0, [], 0, []⟩⟩]) rfl ?_
  intro m hm
  simp only [moves16, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tv_13_0
  · exact tv_13_1
  · exact tv_13_2
  · exact tv_13_3
  · exact tv_13_4
  · exact tv_13_5
  · exact tv_13_6
  · exact tv_13_7
  · exact tv_13_8
  · exact tv_13_9
  · exact tv_13_10
  · exact tv_13_11
  · exact tv_13_12
  · exact tv_13_13
  · exact tv_13_14
  · exact tv_13_15

def grp : List Move := [⟨3, 0, false⟩, ⟨3, 0, true⟩]

theorem group_ok : ∀ m ∈ grp, TreeOK (baseTable.set 2 0 m) 105 cur2 prev2 := by
  intro m hm
  simp only [grp, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact tv_12
  · exact tv_13

theorem step_proof : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro M _run hA hB hx live used form loopfree hne
  apply finish_group grp group_ok M hA hB _ ⟨live, used, form, loopfree, hne⟩
  obtain ⟨d, hz⟩ := hx
  refine ⟨⟨3, 0, match d with | .left => true | .right => false⟩, ?_, ?_⟩
  · cases d <;> simp [grp]
  · cases d <;> simpa [Move.command] using hz

end OMA.BB4L

theorem OMA.solution : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 :=
  OMA.BB4L.step_proof
