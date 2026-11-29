import Theorems.SideBound
import Theorems.PositionOrder
import Theorems.StopClamp

/-!
# Above ground: a push is undone on its frame only by the clamp or by a second push

Case A of the field `SurfaceFrames.Moves.stop` (round 42) speaks of a frame that moves right at the scroll handler's call `Q`, where he is right of the
screen's left edge, and that ends with the speed 0, with the side collision's timer at the push's value (a push on this frame, `PushTimer.pushT`) and at the
position of `Q`. After `Q` only the clamp at the screen's edge and the push write the position (the field `posW`), the clamp comes before every push and at most
once (`PositionOrder`), and each push moves him by at most 1 px (`ImpedePosition`). So the position of `Q` at the frame's end needs a push and a clamp that
cancel, or two pushes that cancel.

Here a walk of TaintRun's abstract machine from `Q` to the frame's end follows the side collision's timer `s` (the table of `SideBound`'s walk 3) and asks two
more things (`okJ`, `xOK` in `walkKX`):

* a state that no longer follows `s` knows it to be the push's value `t` (`okJ`);
* a step from a state that follows `s`, at an instruction outside the push and the clamp (`PositionWriters.innerP`), leads to a state that follows it (`xOK`).

On the machine (`keep_x`): an instruction of the frame from `Q` on, outside the push and the clamp, that starts with `s` of `Q` ends with it. With the summary
of the push (`ImpedePosition.routine_returnT`: a call that does not move him keeps `s`) the frame is a chain of pieces (`cancel_end`), and a frame that ends at
the position of `Q` with `s` at `t` meets `Undo`: after `Q` the clamp runs, or the push runs again after a call of it that moved him (`cancel_frame`).

No game data. Page: `1-1/e-2-10-3-32-PushCancel.md`.
-/

namespace Smbrta.PushCancel

open PipeTransition (frame)
open PipeTransitionAll (go)
open TaintRun
open PipeWrites
open PipeEntryRule (trace)
open AfterKeep (walkQ1 rkOn)

variable {sy : Syms}

/-! ## The walk -/

/-- **What the walk asks at a state besides `PushTimer.okS`**: it follows the side collision's timer, or knows it to be the push's value -/
def okJ (sy : Syms) (m0 : Machine) (A : AS) : Bool :=
  (A.rk && !A.spent) || PushTimer.eqAt (SideBound.sI sy m0) (PushTimer.pushT sy m0) A

/-- the walk's condition at a state: `PushTimer.okS` and `okJ` -/
def okX (sy : Syms) (m0 : Machine) (E : Env) (A : AS) : Bool := PushTimer.okS sy m0 E A && okJ sy m0 A

/-- **What the walk asks at each step**: from a state that follows the byte at an instruction outside `inn`, the step leads to a state that follows it and has not
marked it spent -/
def xOK (inn : UInt16 → Bool) (A B : AS) : Bool := !A.rk || inn A.pc || (B.rk && !B.spent)

/-- **The walk**: `PushTimer.walkKS` that also asks `xOK` at each step -/
def walkKX (C : FrameKeep.CfgK) (sp : AS → List AS) (l : List Nat) (cutP : UInt16 → Bool) (ok : AS → Bool) (pl : List Nat) (Q : UInt16)
    (inn : UInt16 → Bool) : Nat → AS → Bool
  | 0, _ => false
  | n + 1, A => FrameKeep.storesTo l C.E.prg C.E.mask A.pc || cutP A.pc || (ok A && (PushTimer.cutS pl C.E A || ((FrameKeep.preK C.S C.G A).flatMap sp).all fun A₁ =>
    !isRkDec C.E A₁.pc (LagFrames.opOf C.E A₁) && (FrameKeep.kstep C.S C.G C.E C.ops A₁).all fun r =>
    match r with
    | none => false
    | some B =>
      if B.k == A.k then B.pc != Q && xOK inn A B &&
        ((C.cut.get! B.pc.toNat != 0 && FrameKeep.coverK C B) || walkKX C sp l cutP ok pl Q inn n B)
      else B.k == A.k + 1 && xOK inn A B && FrameKeep.watchOK C.W B && FrameKeep.endOK C.G B && C.fin B))

/-- the walk with this file's conditions, on a table `C` (walk 3 of `SideBound`: the timer followed from the scroll handler's call) -/
def walkX (sy : Syms) (m0 : Machine) (C : FrameKeep.CfgK) : Nat → AS → Bool :=
  walkKX C (CollideKeep.rkOff C.E) (FrameKeep.ctlI sy) (EdgeStep.cutPos sy m0) (okX sy m0 C.E) (PushTimer.sideP sy m0) sy.PlayerSubs
    (PositionWriters.innerP sy m0)

/-- what the first walk asks at the scroll handler's call: this walk succeeds, with the timer followed -/
def atX (sy : Syms) (m0 : Machine) (C : FrameKeep.CfgK) (B : AS) : Bool := walkX sy m0 C FrameKeep.fuelK (rkOn B)

/-- the walk of the pause bit up to the cut, then the first walk of `AfterKeep` to the scroll handler's call, then this walk -/
def cfgPX (sy : Syms) (m0 : Machine) (v : UInt8) (q : CtrlKeep.Table) (C1 C : FrameKeep.CfgK) : CtrlKeep.CfgR :=
  { CtrlKeep.cfgPz sy m0 q with
    after := fun B => walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atX sy m0 C) FrameKeep.fuelK (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B) }

/-- **The check of the walk**: the walk of the pause bit up to the cut; from there the first walk of `AfterKeep` to the scroll handler's call; from there this
walk, on the table of `SideBound`'s walk 3 -/
def checkX (sy : Syms) (m0 : Machine) (v : UInt8) : Bool :=
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  let P := AfterKeep.q1Search sy m0 v cuts
  let C1 := AfterKeep.q1Cfg sy m0 v P
  let C := SideBound.sbCfg sy m0 P.stops.toList
  (ImpedePosition.sites sy m0).timer == SideBound.sI sy m0 &&
  decide (256 ≤ SideBound.sI sy m0) && sy.PlayerSubs != sy.EndlessLoop && sy.PlayerCtrlRoutine != sy.PlayerSubs &&
    CtrlKeep.ctrlCheck1 (cfgPX sy m0 v q C1 C) && C1.t.all (walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atX sy m0 C) FrameKeep.fuelK) &&
    C.t.all (walkX sy m0 C FrameKeep.fuelK)

/-- the parts of the check, for a program: the table's size, and the table's states and the starts at the scroll handler's call where the walk fails -/
def checkXParts (sy : Syms) (m0 : Machine) (v : UInt8) : Nat × Nat × Nat × Bool × Bool :=
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  let P := AfterKeep.q1Search sy m0 v cuts
  let C1 := AfterKeep.q1Cfg sy m0 v P
  let C := SideBound.sbCfg sy m0 P.stops.toList
  (C.t.size, (C.t.toList.filter fun A => !walkX sy m0 C FrameKeep.fuelK A).length,
    (P.stops.toList.filter fun B => !atX sy m0 C B).length,
    C1.t.all (walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atX sy m0 C) FrameKeep.fuelK), CtrlKeep.ctrlCheck1 (cfgPX sy m0 v q C1 C))

/-! ## The walk on the machine -/

/-- `A` covers `m`, and a walk from `A` succeeds -/
def LiveKX (C : FrameKeep.CfgK) (sp : AS → List AS) (l : List Nat) (cutP : UInt16 → Bool) (ok : AS → Bool) (pl : List Nat) (Q : UInt16)
    (inn : UInt16 → Bool) (F : Nat × UInt8) (A : AS) (m : Machine) : Prop :=
  Sim C.E F A m ∧ ∃ n, walkKX C sp l cutP ok pl Q inn n A = true

theorem le_rk {a b : AS} (h : a.le b = true) : a.rk = b.rk ∧ a.spent = b.spent := by
  simp only [AS.le, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.2, h.2⟩

theorem xOK_spec {inn : UInt16 → Bool} {A B : AS} (h : xOK inn A B = true) (hr : A.rk = true) (hi : inn A.pc = false) : B.rk = true ∧ B.spent = false := by
  unfold xOK at h
  rw [hr, hi] at h
  cases e1 : B.rk <;> cases e2 : B.spent <;> simp_all

section
variable {C : FrameKeep.CfgK} {sp : AS → List AS} {l : List Nat} {cutP : UInt16 → Bool} {ok : AS → Bool} {pl : List Nat} {Q : UInt16}
  {inn : UInt16 → Bool} {F : Nat × UInt8} {Fu : Nat}

theorem cover_liveKX (ht : C.t.all (walkKX C sp l cutP ok pl Q inn Fu) = true) (hkl : C.kl = C.t.map PipeWrites.knownOf) {B : AS} {m : Machine}
    (hs : Sim C.E F B m) (h : FrameKeep.coverK C B = true) :
    ∃ D, LiveKX C sp l cutP ok pl Q inn F D m ∧ D.k = B.k ∧ D.rk = B.rk ∧ D.spent = B.spent := by
  unfold FrameKeep.coverK at h
  obtain ⟨i, _, h2⟩ := List.any_eq_true.1 h
  split at h2
  · rename_i D l' e1 e2
    obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.1 e1
    have hl : l' = PipeWrites.knownOf D := by
      rw [hkl] at e2
      rw [Array.getElem?_map, e1] at e2
      exact (Option.some.inj e2).symm
    rw [hl] at h2
    have hle := PipeWrites.leK_le h2
    have hall := (Array.all_eq_true.1 ht) i hi
    rw [he] at hall
    obtain ⟨r1, r2⟩ := le_rk hle
    exact ⟨D, ⟨sim_le hle hs, Fu, hall⟩, (PipeWrites.le_k hle).symm, r1.symm, r2.symm⟩
  · cases h2

/-- **One step of the walk** (as `PushTimer.live_stepKS`): the state meets `ok`; and a state that follows the byte at an instruction outside `inn` leads to one
that follows it, and does not mark it spent -/
theorem live_stepKX (hsp : Cov C.E F sp) (ht : C.t.all (walkKX C sp l cutP ok pl Q inn Fu) = true) (hkl : C.kl = C.t.map PipeWrites.knownOf)
    (hops : C.ops = (aRows C.E).toArray) {A : AS} {m : Machine} (hl : LiveKX C sp l cutP ok pl Q inn F A m)
    (hok : ok A = true → FrameKeep.CleanK C.G C.S.store m ∧ PushTimer.SideWL pl m)
    (hx : FrameKeep.storesTo l m.prg m.prgMask m.pc = false) (hp : cutP m.pc = false) :
    ok A = true ∧
    ((∃ A', LiveKX C sp l cutP ok pl Q inn F A' (go step m).2 ∧ A'.k = A.k ∧ (go step m).2.frame = m.frame ∧ m.fdot + 3 ≤ (go step m).2.fdot ∧
        (go step m).2.pc ≠ Q ∧ (A.rk = true → inn A.pc = false → A'.rk = true ∧ A'.spent = false)) ∨
     ((go step m).2.frame = m.frame + 1 ∧ ∃ B, FrameKeep.watchOK C.W B = true ∧ FrameKeep.endOK C.G B = true ∧ C.fin B = true ∧ B.k = A.k + 1 ∧
        Sim C.E F B (go step m).2 ∧ (A.rk = true → inn A.pc = false → B.rk = true ∧ B.spent = false))) := by
  obtain ⟨hs, n, hw0⟩ := hl
  cases n with
  | zero => simp [walkKX] at hw0
  | succ n =>
    have hx' : FrameKeep.storesTo l C.E.prg C.E.mask A.pc = false := by rw [← hs.prg, ← hs.mask, ← hs.pc]; exact hx
    have hp' : cutP A.pc = false := by rw [← hs.pc]; exact hp
    simp only [walkKX, hx', hp', Bool.false_or, Bool.and_eq_true] at hw0
    obtain ⟨hokA, hw1⟩ := hw0
    refine ⟨hokA, ?_⟩
    obtain ⟨hh, hw⟩ := hok hokA
    have hc' : PushTimer.cutS pl C.E A = false := by
      cases e : PushTimer.cutS pl C.E A with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨t, h1, h2, h3⟩ := PushTimer.cutS_spec hs e
        exact hw t h1 h2 h3
    obtain ⟨A₁, hA, hs1, hk1⟩ := CollKeep.cov_preKX hsp hh hs
    simp only [hc', Bool.false_or, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hw1
    obtain ⟨hd, hw2⟩ := hw1 A₁ hA
    obtain ⟨r, hr, hB⟩ := AfterKeep.s_kstepL hops hd hh hs1
    have hw3 := hw2 r hr
    cases r with
    | none => simp at hw3
    | some B =>
      obtain ⟨h1, h2⟩ := hB B rfl
      dsimp only at hw3
      rcases h2 with ⟨k1, k2, k3⟩ | ⟨k1, k2⟩
      · left
        rw [hk1] at k1
        rw [if_pos (by simp [k1])] at hw3
        simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hw3
        obtain ⟨⟨hq, hX⟩, hw4⟩ := hw3
        have hq' : (go step m).2.pc ≠ Q := by rw [h1.pc]; exact hq
        rcases hw4 with ⟨_, h3⟩ | h3
        · obtain ⟨D, hD, hk, hrk, hsp'⟩ := cover_liveKX ht hkl h1 h3
          exact ⟨D, hD, by rw [hk, k1], k2, k3, hq', fun a b => by rw [hrk, hsp']; exact xOK_spec hX a b⟩
        · exact ⟨B, ⟨h1, n, h3⟩, k1, k2, k3, hq', fun a b => xOK_spec hX a b⟩
      · right
        rw [hk1] at k1
        rw [if_neg (by simp [k1])] at hw3
        simp only [Bool.and_eq_true, beq_iff_eq] at hw3
        exact ⟨k2, B, hw3.1.1.2, hw3.1.2, hw3.2, k1, h1, fun a b => xOK_spec hw3.1.1.1.2 a b⟩

/-- **The walk covers every instruction of the frame from `k` on** (the induction of `PushTimer.endKS`) -/
theorem coverKX (hsp : Cov C.E F sp) (ht : C.t.all (walkKX C sp l cutP ok pl Q inn Fu) = true) (hkl : C.kl = C.t.map PipeWrites.knownOf)
    (hops : C.ops = (aRows C.E).toArray) {m : Machine} {i : UInt8} {k Fu' : Nat} {A : AS} (hw : walkKX C sp l cutP ok pl Q inn Fu' A = true)
    (hs : Sim C.E F A (trace m i k)) (hf : (trace m i k).frame = m.frame) (hd : m.fdot + 3 * k ≤ (trace m i k).fdot)
    (hcl : ∀ j, k ≤ j → (trace m i j).frame = m.frame → ∀ A, Sim C.E F A (trace m i j) → ok A = true →
      FrameKeep.CleanK C.G C.S.store (trace m i j) ∧ PushTimer.SideWL pl (trace m i j))
    (hx : ∀ j, FrameKeep.storesTo l (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false)
    (hp : ∀ j, k ≤ j → (trace m i j).frame = m.frame → cutP (trace m i j).pc = false) :
    ∀ d, (trace m i (k + d)).frame = m.frame → ∃ A, LiveKX C sp l cutP ok pl Q inn F A (trace m i (k + d)) := by
  have key : ∀ d, (∃ A, LiveKX C sp l cutP ok pl Q inn F A (trace m i (k + d)) ∧ (trace m i (k + d)).frame = m.frame ∧
      m.fdot + 3 * (k + d) ≤ (trace m i (k + d)).fdot) ∨ (trace m i (k + d)).frame = m.frame + 1 := by
    intro d
    induction d with
    | zero => exact Or.inl ⟨A, ⟨hs, Fu', hw⟩, hf, hd⟩
    | succ d ih =>
      rcases ih with ⟨A, h1, h2, h3⟩ | h1
      · have hh := h1.1.halted
        have hn : ¬ (((trace m i (k + d)).frame ≥ m.frame + 1 || (trace m i (k + d)).halted) = true) := by simp [h2, hh]
        have e : trace m i (k + (d + 1)) = (go step (trace m i (k + d))).2 := by
          show PipeEntryRule.nxt (m.frame + 1) (trace m i (k + d)) = _
          simp only [PipeEntryRule.nxt, if_neg hn]
        rw [e]
        rcases (live_stepKX hsp ht hkl hops h1 (hcl (k + d) (by omega) h2 A h1.1) (hx (k + d)) (hp (k + d) (by omega) h2)).2 with
          ⟨A', a1, _, a3, a4, _, _⟩ | ⟨a1, _⟩
        · exact Or.inl ⟨A', a1, by rw [a3, h2], by omega⟩
        · exact Or.inr (by rw [a1, h2])
      · have hst : ((trace m i (k + d)).frame ≥ m.frame + 1 || (trace m i (k + d)).halted) = true := by simp [h1]
        rw [show k + (d + 1) = k + d + 1 by omega, PipeEntryRule.trace_stop hst 1]
        exact Or.inr h1
  intro d hfd
  rcases key d with ⟨A, h1, _, _⟩ | h1
  · exact ⟨A, h1⟩
  · rw [hfd] at h1; omega

/-- a live state meets `ok` at a machine that stores no byte of `l` by its address and is at no place of `cutP` -/
theorem ok_of_live {A : AS} {m : Machine} (hl : LiveKX C sp l cutP ok pl Q inn F A m) (hx : FrameKeep.storesTo l m.prg m.prgMask m.pc = false)
    (hp : cutP m.pc = false) : ok A = true := by
  obtain ⟨hs, n, hw0⟩ := hl
  cases n with
  | zero => simp [walkKX] at hw0
  | succ n =>
    have hx' : FrameKeep.storesTo l C.E.prg C.E.mask A.pc = false := by rw [← hs.prg, ← hs.mask, ← hs.pc]; exact hx
    have hp' : cutP A.pc = false := by rw [← hs.pc]; exact hp
    simp only [walkKX, hx', hp', Bool.false_or, Bool.and_eq_true] at hw0
    exact hw0.1

end

/-! ## The frame from the scroll handler's call: the chain of pieces -/

/-- **What the frame does after the scroll handler's call `k` that can undo a push** (round 43: the narrowed field `SurfaceFrames.Moves.stop` asks only such
frames): the clamp at the screen's edge runs (an instruction at its entry), or the push runs again after a call of it that moved him (`ImpedePosition.pushes`
at the first call) -/
def Undo (sy : Syms) (m0 : Machine) (M : Machine) (i : UInt8) (k : Nat) : Prop :=
  (∃ n, k ≤ n ∧ (trace M i n).frame = M.frame ∧ (trace M i n).pc = (ScreenClamp.places sy m0).entry) ∨
  (∃ n₁ n₂, k ≤ n₁ ∧ n₁ < n₂ ∧ (trace M i n₂).frame = M.frame ∧ (trace M i n₁).pc = sy.ImpedePlayerMove ∧ (trace M i n₂).pc = sy.ImpedePlayerMove ∧
    ImpedePosition.pushes ((trace M i n₁).ram.get! (ImpedePosition.sites sy m0).side) (peek (trace M i n₁) sy.Player_X_Speed) = true)

section
variable {m0 : Machine}

/-- the next machine of the trace is one step, before the frame's end -/
theorem next_eq {M : Machine} {input : UInt8} {n b : Nat} (finish : (trace M input b).frame = M.frame + 1) (live : (trace M input n).frame = M.frame)
    (nb : n < b) : trace M input (n + 1) = (go step (trace M input n)).2 := by
  let R := trace M input n
  have halted : R.halted = false := by
    cases hh : R.halted with
    | false => rfl
    | true =>
      have stop : ((trace M input n).frame ≥ M.frame + 1 || (trace M input n).halted) = true := by simp [R, ← hh]
      have eq := PipeEntryRule.trace_stop stop (b - n)
      have e : n + (b - n) = b := by omega
      rw [e] at eq
      have f := congrArg Machine.frame eq
      rw [finish, live] at f
      omega
  show PipeEntryRule.nxt (M.frame + 1) R = (go step R).2
  have hn : ¬ ((R.frame ≥ M.frame + 1 || R.halted) = true) := by
    have : R.frame = M.frame := live
    simp [this, halted]
  simp only [PipeEntryRule.nxt, if_neg hn]

/-- **An instruction outside the push and the clamp writes no byte of the position**, from `PositionKeep.PosW` (as `PositionKeep.piece_ord`) -/
theorem ord_of {w : List UInt16} {s0 : UInt8} {R : Machine} (hoff : PositionWriters.offStack sy = true) (A : PositionWriters.AtW sy m0 w s0 R)
    (hw : PositionKeep.PosW sy m0 R) (hin : PositionWriters.innerP sy m0 R.pc = false) : PositionDispatch.Ordinary sy R := by
  obtain ⟨hw1, hw2⟩ := hw
  cases hp : PositionWriters.plainOp (R.prg.get! (R.pc &&& R.prgMask).toNat) with
  | true =>
    have hst : FrameKeep.storesTo (PositionWriters.posI sy) R.prg R.prgMask R.pc = false := by
      cases e : FrameKeep.storesTo (PositionWriters.posI sy) R.prg R.prgMask R.pc with
      | false => rfl
      | true => rw [hw1 e] at hin; cases hin
    exact PositionWriters.ordinary_plain hoff A.rom.1 A.rom.2.1 A.rom.2.2 hp hst
  | false =>
    cases hfa : PositionKeep.absFar sy R with
    | true => exact PositionKeep.ordinary_absFar hoff A.rom.1 A.rom.2.1 A.rom.2.2 hfa
    | false =>
      rcases hw2 hp hfa with h | h
      · rw [hin] at h; cases h
      · exact h

/-- **From `r` to the frame's end without an entry of the push or the clamp the position stays**: every instruction is outside the two calls (a step into
them comes from them or from an entry: `PositionWriters.FrameW.step`), so it writes no byte of the position (`ord_of`) -/
theorem rest_keep {w : List UInt16} {M : Machine} {input : UInt8} {q b : Nat} {s0 : UInt8} (hoff : PositionWriters.offStack sy = true)
    (finish : (trace M input b).frame = M.frame + 1) (live : ∀ n, q ≤ n → n < b → (trace M input n).frame = M.frame)
    (F : PositionWriters.FrameW sy m0 w s0 (trace M input) q M.frame) (hw : ∀ n, q ≤ n → n < b → PositionKeep.PosW sy m0 (trace M input n))
    (hnc : ∀ n, q ≤ n → n < b → (trace M input n).pc ≠ (ScreenClamp.places sy m0).entry) {r : Nat} (hqr : q ≤ r) (hrb : r ≤ b)
    (hin : r < b → PositionWriters.innerP sy m0 (trace M input r).pc = false) (hno : ∀ n, r ≤ n → n < b → (trace M input n).pc ≠ sy.ImpedePlayerMove) :
    posP sy (trace M input b) = posP sy (trace M input r) := by
  have key : ∀ d, r + d ≤ b → (r + d < b → PositionWriters.innerP sy m0 (trace M input (r + d)).pc = false) ∧
      posP sy (trace M input (r + d)) = posP sy (trace M input r) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨hin, rfl⟩
    | succ d ih =>
      intro hd
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hlt : r + d < b := by omega
      have h1' := h1 hlt
      have la := live (r + d) (by omega) hlt
      have A := F.atW (r + d) (by omega) la
      have ho := ord_of hoff A (hw (r + d) (by omega) hlt) h1'
      have e := next_eq finish la hlt
      have e2 : r + (d + 1) = r + d + 1 := by omega
      refine ⟨fun hlt2 => ?_, ?_⟩
      · rw [e2] at hlt2 ⊢
        have lf := live (r + d + 1) (by omega) hlt2
        cases hin2 : PositionWriters.innerP sy m0 (trace M input (r + d + 1)).pc with
        | false => rfl
        | true =>
          rcases F.step (r + d) (by omega) lf hin2 with h | h | h
          · rw [h1'] at h; cases h
          · exact absurd h (hno (r + d) (by omega) hlt)
          · exact absurd h (hnc (r + d) (by omega) hlt)
      · rw [e2, e, ImpedePosition.ordinary_step ho]
        exact h2
  have h := (key (b - r) (by omega)).2
  rw [show r + (b - r) = b by omega] at h
  exact h

/-- **The chain of pieces from the scroll handler's call `q` to the frame's end `b`, with the side collision's timer** (round 43). If after `q` the clamp does
not run, no push runs after the return of a call of it that moved him (round 44: `hnp` asks this only from an instruction after the call where the timer
is at the push's value `ImpedePosition.Sites.tval`, as at that call's return), the frame ends at the position of `q`, and an instruction outside the push and the
clamp that starts with the timer of `q` ends with it (`hkeep`, the walk of this file), then the frame ends with the timer of `q`. By pieces (as `PositionKeep.keep_end`): an
instruction outside the two calls keeps the position (`ord_of`) and the timer (`hkeep`); a call of the push that does not move him keeps both
(`ImpedePosition.routine_returnT`); a call that moves him moves him by 1 px, and after it no push and no clamp runs, so the position stays to the end
(`rest_keep`), against the position of `q` at the end. -/
theorem cancel_end (hi : ImpedePosition.check sy m0 = true) (hti : (ImpedePosition.sites sy m0).timer = SideBound.sI sy m0)
    (idle : FrameModel.idleAt (FrameModel.Rom.of m0) sy.EndlessLoop = true) (hsI : PositionWriters.innerP sy m0 sy.PlayerSubs = false)
    (hoff : PositionWriters.offStack sy = true) {w : List UInt16} {M : Machine} {input : UInt8} {q b : Nat} {s0 : UInt8}
    (time : ∀ j, (trace M input j).pc ≠ sy.EndlessLoop → (trace M input j).fdot ≤ dotsPerFrame - 64)
    (finish : (trace M input b).frame = M.frame + 1) (qb : q ≤ b) (live : ∀ n, q ≤ n → n < b → (trace M input n).frame = M.frame)
    (F : PositionWriters.FrameW sy m0 w s0 (trace M input) q M.frame) (hq : (trace M input q).pc = sy.PlayerSubs)
    (hw : ∀ n, q ≤ n → n < b → PositionKeep.PosW sy m0 (trace M input n))
    (hkeep : ∀ n, q ≤ n → n < b → PositionWriters.innerP sy m0 (trace M input n).pc = false →
      (trace M input n).ram.get! (SideBound.sI sy m0) = (trace M input q).ram.get! (SideBound.sI sy m0) →
      (trace M input (n + 1)).ram.get! (SideBound.sI sy m0) = (trace M input q).ram.get! (SideBound.sI sy m0))
    (hnc : ∀ n, q ≤ n → n < b → (trace M input n).pc ≠ (ScreenClamp.places sy m0).entry)
    (hnp : ∀ n₁ r n₂, q ≤ n₁ → n₁ < r → r ≤ n₂ → n₂ < b → (trace M input n₁).pc = sy.ImpedePlayerMove →
      ImpedePosition.pushes ((trace M input n₁).ram.get! (ImpedePosition.sites sy m0).side) (peek (trace M input n₁) sy.Player_X_Speed) = true →
      (trace M input r).ram.get! (ImpedePosition.sites sy m0).timer = (ImpedePosition.sites sy m0).tval → (trace M input n₂).pc = sy.ImpedePlayerMove → False)
    (hP : posP sy (trace M input b) = posP sy (trace M input q)) :
    (trace M input b).ram.get! (SideBound.sI sy m0) = (trace M input q).ram.get! (SideBound.sI sy m0) := by
  have build : ∀ d a, b - a = d → q ≤ a → a ≤ b → (a < b → PositionWriters.innerP sy m0 (trace M input a).pc = false) →
      (posP sy (trace M input a) - posP sy (trace M input q)) % 0x1000000 = 0 →
      (trace M input a).ram.get! (SideBound.sI sy m0) = (trace M input q).ram.get! (SideBound.sI sy m0) →
      (trace M input b).ram.get! (SideBound.sI sy m0) = (trace M input q).ram.get! (SideBound.sI sy m0) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro a dist qa ab hin hpa hsa
      by_cases done : a = b
      · subst a; exact hsa
      · have lt : a < b := by omega
        have la := live a qa lt
        have A := F.atW a qa la
        have hin' := hin lt
        by_cases pi : (trace M input a).pc = sy.ImpedePlayerMove
        · have g := A.good (Or.inl pi)
          obtain ⟨k, _, _, ret, sp, _, _, _, hm, htm, htv, ifr⟩ := ImpedePosition.routine_returnT hi g pi
          have eq := FrameModel.trace_inFrame idle la ifr time k (Nat.le_refl k)
          have cb := PositionDispatch.before_end finish eq.2
          have kp := PositionKeep.pos_of_stack sp
          have hr : PositionWriters.innerP sy m0 (trace M input (a + k)).pc = false := by rw [eq.1, ret]; exact A.ret (Or.inl pi)
          have r1 := ImpedePosition.pos_range sy (trace M input (a + k))
          have r2 := ImpedePosition.pos_range sy (trace M input a)
          cases hpu : ImpedePosition.pushes ((trace M input a).ram.get! (ImpedePosition.sites sy m0).side) (peek (trace M input a) sy.Player_X_Speed) with
          | false =>
            have hd : ImpedePosition.delta ((trace M input a).ram.get! (ImpedePosition.sites sy m0).side) (peek (trace M input a) sy.Player_X_Speed) = 0 := by
              simp [ImpedePosition.delta, hpu]
            rw [hd, ← eq.1] at hm
            have htm' := htm hpu
            rw [hti, ← eq.1] at htm'
            exact ih (b - (a + k)) (by omega) (a + k) rfl (by omega) (by omega) (fun _ => hr) (by omega) (htm'.trans hsa)
          | true =>
            exfalso
            -- the call takes at least one step: its return has the stack two bytes up
            have hk1 : 0 < k := by
              rcases Nat.eq_zero_or_pos k with e | e
              · exfalso
                subst e
                have e2 : (trace M input a).s = (trace M input a).s + 1 + 1 := sp
                have e3 := congrArg UInt8.toNat e2
                rw [UInt8.toNat_add, UInt8.toNat_add] at e3
                have h1 : (1 : UInt8).toNat = 1 := rfl
                rw [h1] at e3
                have := (trace M input a).s.toNat_lt
                omega
              · exact e
            have hno : ∀ n, a + k ≤ n → n < b → (trace M input n).pc ≠ sy.ImpedePlayerMove := by
              intro n h1 h2 h3
              exact hnp a (a + k) n qa (by omega) h1 h2 pi hpu (by rw [eq.1]; exact htv hpu) h3
            have hR := rest_keep hoff finish live F hw hnc (r := a + k) (by omega) (by omega) (fun _ => hr) hno
            have hδ : ImpedePosition.delta ((trace M input a).ram.get! (ImpedePosition.sites sy m0).side) (peek (trace M input a) sy.Player_X_Speed) = -1 ∨
                ImpedePosition.delta ((trace M input a).ram.get! (ImpedePosition.sites sy m0).side) (peek (trace M input a) sy.Player_X_Speed) = 1 := by
              unfold ImpedePosition.delta
              rw [hpu]
              by_cases hs1 : ((trace M input a).ram.get! (ImpedePosition.sites sy m0).side == 1) = true <;> simp [hs1]
            rw [← eq.1] at hm
            have r3 := ImpedePosition.pos_range sy (trace M input q)
            rcases hδ with e | e <;> rw [e] at hm <;> omega
        · have pc := hnc a qa lt
          have ho := ord_of hoff A (hw a qa lt) hin'
          have e := next_eq finish la lt
          have hin2 : a + 1 < b → PositionWriters.innerP sy m0 (trace M input (a + 1)).pc = false := by
            intro hlt2
            have lf := live (a + 1) (by omega) hlt2
            cases h2 : PositionWriters.innerP sy m0 (trace M input (a + 1)).pc with
            | false => rfl
            | true =>
              rcases F.step a qa lf h2 with h | h | h
              · rw [hin'] at h; cases h
              · exact absurd h pi
              · exact absurd h pc
          have hP1 : posP sy (trace M input (a + 1)) = posP sy (trace M input a) := by rw [e]; exact ImpedePosition.ordinary_step ho
          exact ih (b - (a + 1)) (by omega) (a + 1) rfl (by omega) (by omega) hin2 (by rw [hP1]; exact hpa) (hkeep a qa lt hin' hsa)
  exact build (b - q) q rfl (Nat.le_refl _) qb (fun _ => by rw [hq]; exact hsI) (by simp) rfl

end

/-! ## One frame -/

section Frame
variable {m0 : Machine}

theorem checkX_parts {v : UInt8} (h : checkX sy m0 v = true) :
    (ImpedePosition.sites sy m0).timer = SideBound.sI sy m0 ∧ sy.PlayerCtrlRoutine ≠ sy.PlayerSubs := by
  simp only [checkX, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.2⟩

/-- **The walk on one frame** (as `SideBound.side_end`): with the hypotheses of `PushTimer.pix_end`, the frame comes to the scroll handler's call at `kq`, the
first time after the player's routine; and if from there each instruction of the frame meets `PositionKeep.PosW` and `PushTimer.SideW` at the stores that may
reach the timer, then an instruction of the frame from `kq` on that is outside the push and the clamp and starts with the side collision's timer of `kq` ends
with it -/
theorem keep_x (hc : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} (hr : checkX sy m0 v = true) (hst : PositionWriters.offStack sy = true) {m : Machine}
    {i : UInt8} (h0 : FrameKeep.StartK sy m0 m) (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) (hv : CtrlKeep.AreaOK sy v m) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine) :
    ∃ kq, n₀ < kq ∧ (trace m i kq).pc = sy.PlayerSubs ∧ (trace m i kq).frame = m.frame ∧ (∀ j, n₀ < j → j < kq → (trace m i j).pc ≠ sy.PlayerSubs) ∧
      ((∀ j, kq ≤ j → (trace m i j).frame = m.frame → PositionKeep.PosW sy m0 (trace m i j) ∧ (PushTimer.NearW sy m0 (trace m i j) → PushTimer.SideW sy m0 (trace m i j))) →
        ((trace m i kq).ram.get! (SideBound.sI sy m0)).toNat < (PushTimer.pushT sy m0).toNat →
        ∀ n, kq ≤ n → (trace m i n).frame = m.frame → PositionWriters.innerP sy m0 (trace m i n).pc = false →
          (trace m i n).ram.get! (SideBound.sI sy m0) = (trace m i kq).ram.get! (SideBound.sI sy m0) →
          (trace m i (n + 1)).ram.get! (SideBound.sI sy m0) = (trace m i kq).ram.get! (SideBound.sI sy m0)) := by
  simp only [checkX, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨_, h256⟩, hne3⟩, _⟩, hp1⟩, hp2⟩, hp4⟩ := hr
  have hclF : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_E (hcl n)
  have hclK : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_F (hclF n)
  have hx' : ∀ j, FrameKeep.storesTo (FrameKeep.ctlI sy) (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false := hx
  generalize CtrlKeep.cutTable sy m0 true = q at hp1 hp2 hp4
  generalize CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q) = cuts at hp1 hp2 hp4
  generalize AfterKeep.q1Search sy m0 v cuts = P at hp1 hp2 hp4
  rcases CtrlKeep.cut_or_end2 (C := cfgPX sy m0 v q (AfterKeep.q1Cfg sy m0 v P) (SideBound.sbCfg sy m0 P.stops.toList))
      hp1 rfl rfl rfl (CtrlKeep.cfg_start q _ true h0) hclK with ⟨k₀, a1, a2, _, a4, a5, B, _, hB2, hs⟩ | ⟨hno, _⟩
  · have hk0 : k₀ = n₀ := by
      rcases Nat.lt_trichotomy k₀ n₀ with h | h | h
      · exact absurd a1 (hfirst k₀ h)
      · exact h
      · exact absurd harr (a4 n₀ h)
    subst hk0
    have hV := EdgeStep.watched_at hc h0 hclK hv a1 a2 a4
    have hsA := CtrlKeep.sim_toA (W := CtrlKeep.watchA sy m0 v) hs (CtrlKeep.watchA_lt v) hV
    have hw : walkQ1 (AfterKeep.q1Cfg sy m0 v P) (FrameKeep.ctlI sy) sy.PlayerSubs (atX sy m0 (SideBound.sbCfg sy m0 P.stops.toList)) FrameKeep.fuelK
        (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B) = true := hB2
    obtain ⟨kq, hkq, hqq, hfq, hdq, hbq, Bq, hatq, hsq⟩ :=
      AfterKeep.q1_run (C := AfterKeep.q1Cfg sy m0 v P) hp2 rfl rfl (by show 2 ≤ (2 : UInt8).toNat; decide) hw hsA a2 a5 hclF hx'
    refine ⟨kq, hkq, hqq, hfq, hbq, fun hp hlt => ?_⟩
    have hcp : ∀ j, kq ≤ j → (trace m i j).frame = m.frame → EdgeStep.cutPos sy m0 (trace m i j).pc = false := by
      intro j hj hfj
      have W := (hp j hj hfj).1.1
      have hpg := StepPrg.trace_prg m i j
      have e1 : (trace m i j).prg = m0.prg := hpg.1.trans h0.prg
      have e2 : (trace m i j).prgMask = m0.prgMask := hpg.2.trans h0.mask
      rw [e1, e2] at W
      unfold EdgeStep.cutPos
      cases hs : FrameKeep.storesTo (PositionWriters.posI sy) m0.prg m0.prgMask (trace m i j).pc with
      | false => rfl
      | true => rw [W hs]; rfl
    have hs2 : Sim (SideBound.sbCfg sy m0 P.stops.toList).E ((m.frame, (2 : UInt8)).1, (trace m i kq).ram.get! (SideBound.sI sy m0)) (rkOn Bq) (trace m i kq) :=
      AfterKeep.sim_rkOn hsq
    have hclX : ∀ j, kq ≤ j → (trace m i j).frame = m.frame → ∀ A, Sim (SideBound.sbCfg sy m0 P.stops.toList).E
        ((m.frame, (2 : UInt8)).1, (trace m i kq).ram.get! (SideBound.sI sy m0)) A (trace m i j) →
        okX sy m0 (SideBound.sbCfg sy m0 P.stops.toList).E A = true →
        FrameKeep.CleanK (SideBound.sbCfg sy m0 P.stops.toList).G (SideBound.sbCfg sy m0 P.stops.toList).S.store (trace m i j) ∧
          PushTimer.SideWL (PushTimer.sideP sy m0) (trace m i j) := by
      intro j hj hfj A hsA' hokX
      have hokA : PushTimer.okS sy m0 (SideBound.sbCfg sy m0 P.stops.toList).E A = true := by
        simp only [okX, Bool.and_eq_true] at hokX
        exact hokX.1
      have W := hp j hj hfj
      have hpx : ∀ t, PipeWrites.wTarget (PipeWrites.opAt (trace m i j)) (trace m i j) = some t → t < 0x2000 → (t &&& 0x7FF).toNat ∉ PushTimer.pixI sy m0 := by
        intro t ht hlt
        obtain ⟨n1, p1, p2, p3, i1⟩ := PushTimer.okS_spec hsA' hokA (PushTimer.wTarget_ops ht)
        exact PushTimer.posW_plain W.1 hst n1 hsA'.halted p1 p2 p3 i1 ht hlt
      have hW := PushTimer.sideW_of_near h256 hsA' hokA W.2
      exact ⟨PushTimer.cleanS_of (hcl j) hW hpx, PushTimer.sideWL_of hW hpx⟩
    have hcov := coverKX (C := SideBound.sbCfg sy m0 P.stops.toList) CollideKeep.cov_rkOff hp4 rfl rfl hatq hs2 hfq hdq hclX hx' hcp
    intro n hn hfn hin hsn
    obtain ⟨A, hA⟩ := hcov (n - kq) (by rw [show kq + (n - kq) = n by omega]; exact hfn)
    rw [show kq + (n - kq) = n by omega] at hA
    have hokA := ok_of_live hA (hx' n) (hcp n hn hfn)
    have hJ : A.rk = true ∧ A.spent = false := by
      simp only [okX, okJ, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hokA
      rcases hokA.2 with h | h
      · exact h
      · exfalso
        simp only [PushTimer.eqAt, Bool.and_eq_true, beq_iff_eq] at h
        have e := PipeEntryRule.known_eq h.1 (hA.1.ram _ SideBound.sI_lt)
        rw [h.2] at e
        rw [hsn] at e
        rw [e] at hlt
        exact Nat.lt_irrefl _ hlt
    have hpin : PositionWriters.innerP sy m0 A.pc = false := by rw [← hA.1.pc]; exact hin
    have hcl' := hclX n hn hfn A hA.1
    obtain ⟨_, H⟩ := live_stepKX CollideKeep.cov_rkOff hp4 rfl rfl hA hcl' (hx' n) (hcp n hn hfn)
    have hst2 : ¬ (((trace m i n).frame ≥ m.frame + 1 || (trace m i n).halted) = true) := by simp [hfn, hA.1.halted]
    have e : trace m i (n + 1) = (go step (trace m i n)).2 := by
      show PipeEntryRule.nxt (m.frame + 1) (trace m i n) = _
      simp only [PipeEntryRule.nxt, if_neg hst2]
    rw [e]
    rcases H with ⟨A', a1, _, _, _, _, a6⟩ | ⟨_, B, _, _, _, _, b5, b6⟩
    · obtain ⟨r1, r2⟩ := a6 hJ.1 hpin
      have ee := a1.1.rkv r1
      rw [r2] at ee
      exact ee
    · obtain ⟨r1, r2⟩ := b6 hJ.1 hpin
      have ee := b5.rkv r1
      rw [r2] at ee
      exact ee
  · exact absurd harr (hno n₀ hf0)

/-- **A frame that ends at the position of the scroll handler's call `k` with the side collision's timer at the push's value meets `Undo` from `k` on**
(round 43): the clamp runs, or the push runs again after a call of it that moved him. The hypotheses are those of `SideBound.frame_side` (the frame from `m`
in control with the master timer control 0 and the timer at most the push's value at its start), the time of each instruction, and the checks on the ROM
(`checkX`, the walk of this file; `PositionKeep.pCheck`, the walk of `PositionWriters` with the push and the clamp). -/
theorem cancel_frame (hc : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} (hX : checkX sy m0 v = true) (hpk : PositionKeep.pCheck sy m0 v = true)
    (h1c : SideBound.check1 sy m0 = true) (hsc : SideTimer.sideCheck sy m0 = true) (hpl : PlaceKeep.placeCheck sy m0 v = true)
    (hpt : 2 ≤ (PushTimer.pushT sy m0).toNat) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m)
    (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) (hv : CtrlKeep.AreaOK sy v m)
    (htc : m.ram.get! (TimerZero.tcI sy) = 0) (hs : (m.ram.get! (SideBound.sI sy m0)).toNat ≤ (PushTimer.pushT sy m0).toNat) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine)
    (time : ∀ j, (trace m i j).pc ≠ sy.EndlessLoop → (trace m i j).fdot ≤ dotsPerFrame - 64)
    (hp : ∀ k n, n₀ ≤ k → k ≤ n → (trace m i k).pc = sy.PlayerSubs → (trace m i n).frame = m.frame →
      PositionKeep.PosW sy m0 (trace m i n) ∧ (PushTimer.NearW sy m0 (trace m i n) → PushTimer.SideW sy m0 (trace m i n)))
    {k : Nat} (hk : n₀ ≤ k) (hpc : (trace m i k).pc = sy.PlayerSubs) (hb : ∀ j, n₀ < j → j < k → (trace m i j).pc ≠ sy.PlayerSubs)
    (hP : posP sy (frame m i) = posP sy (trace m i k)) (hsT : (frame m i).ram.get! (SideBound.sI sy m0) = PushTimer.pushT sy m0) :
    Undo sy m0 m i k := by
  obtain ⟨hw0, hi, _, hsI, idle⟩ := PositionKeep.pCheck_parts hpk
  have hoff := (PositionWriters.wCheck_facts hw0).2.2
  obtain ⟨hti, hne⟩ := checkX_parts hX
  have hclF : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_E (hcl n)
  -- the timer at the scroll handler's call is below the push's value (`SideBound.side_subs`)
  have hlt := SideBound.side_subs hc h1c hsc hpl hpt h0 hclF hx hv htc hs harr hf0 hfirst hk hpc hb
  obtain ⟨kq, hkq, hqq, _, hbq, HX⟩ := keep_x hc hX hoff h0 hcl hx hv harr hf0 hfirst
  have hkk : k = kq := by
    rcases Nat.lt_trichotomy k kq with h | h | h
    · rcases Nat.eq_or_lt_of_le hk with e | e
      · subst e; rw [harr] at hpc; exact absurd hpc hne
      · exact absurd hpc (hbq k e h)
    · exact h
    · exact absurd hqq (hb kq hkq h)
  subst hkk
  refine Classical.byContradiction fun hno => ?_
  simp only [Undo, not_or, not_exists, not_and] at hno
  obtain ⟨hnc, hnp⟩ := hno
  rcases PositionWriters.subs_frame hc hw0 h0 hcl hx hv harr hf0 hfirst k hk hpc with hfk | he
  · have F := PositionWriters.writers_end hc hw0 h0 hcl hx hv harr hf0 hfirst k hk hpc hfk
    have hfe := F.ends
    have hkf : k ≤ fuelPerFrame := by
      rcases Nat.lt_or_ge fuelPerFrame k with h | h
      · exfalso
        have s2 : ((trace m i fuelPerFrame).frame ≥ m.frame + 1 || (trace m i fuelPerFrame).halted) = true := by simp [hfe]
        have := PipeEntryRule.trace_stop s2 (k - fuelPerFrame)
        rw [show fuelPerFrame + (k - fuelPerFrame) = k by omega] at this
        rw [this, hfe] at hfk
        omega
      · exact h
    obtain ⟨b, hkb, hbf, hbe, hlt2⟩ := PositionKeep.least_of (P := fun n => (trace m i n).frame = m.frame + 1) (fuelPerFrame - k) k
      (by show (trace m i (k + (fuelPerFrame - k))).frame = m.frame + 1; rw [show k + (fuelPerFrame - k) = fuelPerFrame by omega]; exact hfe)
    have live : ∀ n, k ≤ n → n < b → (trace m i n).frame = m.frame := by
      intro n h1 h2
      rcases F.two n h1 with h | h
      · exact h
      · exact absurd h (hlt2 n h1 h2)
    have hend : frame m i = trace m i b := by
      rw [PipeEntryRule.frame_trace]
      have s1 : ((trace m i b).frame ≥ m.frame + 1 || (trace m i b).halted) = true := by simp [hbe]
      have := PipeEntryRule.trace_stop s1 (fuelPerFrame - b)
      rw [show b + (fuelPerFrame - b) = fuelPerFrame by omega] at this
      exact this
    rw [hend] at hP hsT
    have hkeep := HX (fun j hj hfj => hp k j hk hj hpc hfj) hlt
    have E := cancel_end hi hti idle hsI hoff time hbe hkb live F hpc (fun n h1 h2 => (hp k n hk h1 hpc (live n h1 h2)).1)
      (fun n h1 h2 hin hsn => hkeep n h1 (live n h1 h2) hin hsn) (fun n h1 h2 => hnc n h1 (live n h1 h2))
      (fun n₁ _ n₂ h1 h2 h3 h4 h5 h6 _ h8 => hnp n₁ n₂ h1 (by omega) (live n₂ (by omega) h4) h5 h8 h6)
      hP
    rw [hsT] at E
    rw [← E] at hlt
    exact Nat.lt_irrefl _ hlt
  · rw [← he] at hsT
    rw [hsT] at hlt
    exact Nat.lt_irrefl _ hlt

end Frame

end Smbrta.PushCancel
