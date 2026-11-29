import Theorems.PushCancel

/-!
# Above ground: after a push that moved him, the push runs again only from the platforms' side collision

Round 43 (`PushCancel`) asks the field `SurfaceFrames.Moves.stop` only on frames with `PushCancel.Undo`: after the scroll handler's call `Q` the clamp runs, or
the push runs again after a call of it that moved him. Here the second case is narrowed: a call of the push after the return of a call that moved him comes from
the platforms' side collision (its return is the instruction after `SideC`, the call in `PlatformSideCollisions`).

The steps:

* a call of the push that moves him ends with the side collision's timer `s` at the push's value `t` (`ImpedePosition.routine_returnT`, round 44: the value is the
  operand before the push's store to the timer, `Sites.tval`, and the check asks that it is `PushTimer.pushT`);
* a walk of TaintRun's abstract machine from `Q` to the frame's end on the table of `SideBound`'s walk 3, with `s` followed (`walkKY`), asks two more things
  than `PushCancel.okJ`: a state that no longer follows `s` leads only to states that do not follow it (`yOK`), and at the push's entry a state that does not
  follow `s` knows the two bytes of the return on the stack, and they give the instruction after `SideC` (`pushRetOK`);
* at `Q` the timer is below `t` (`SideBound.side_subs`), so on the machine a state of the walk where the timer is `t` does not follow it; from the return of a
  call that moved him the timer stays `t` to the frame's end, and every later entry of the push has that return (`plat_after`).

With the chain of pieces of `PushCancel.cancel_end` this gives `cancel_frameP`: a frame that ends at the position of `Q` with `s` at `t` meets `UndoQ`.

No game data. Page: `1-1/e-2-10-3-34-PushPlatform.md`.
-/

namespace Smbrta.PushPlatform

open PipeTransition (frame)
open PipeTransitionAll (go)
open TaintRun
open PipeWrites
open PipeEntryRule (trace)
open AfterKeep (walkQ1 rkOn)

variable {sy : Syms}

/-! ## The walk -/

/-- the return of a call, from the two bytes on the stack of an abstract state, when it knows both -/
def retK (A : AS) : Option UInt16 :=
  let lo := A.getK (FrameModel.stkI (A.s + 1))
  let hi := A.getK (FrameModel.stkI (A.s + 1 + 1))
  if lo.isK && hi.isK then some ((lo.v.toUInt16 ||| (hi.v.toUInt16 <<< 8)) + 1) else none

/-- the return of the platforms' side collision's call of the push (`SideC`, a `JSR` of 3 bytes) -/
def platRet (sy : Syms) : UInt16 := sy.SideC + 3

/-- **What the walk asks at the push's entry**: the state follows the side collision's timer, or the call returns to the instruction after `SideC` -/
def pushRetOK (sy : Syms) (A : AS) : Bool :=
  A.pc != sy.ImpedePlayerMove || (A.rk && !A.spent) || retK A == some (platRet sy)

/-- the walk's condition at a state: `PushCancel.okX` and `pushRetOK` -/
def okY (sy : Syms) (m0 : Machine) (E : Env) (A : AS) : Bool := PushCancel.okX sy m0 E A && pushRetOK sy A

/-- **What the walk asks at each step**: from a state that does not follow the timer the step leads to a state that does not follow it -/
def yOK (A B : AS) : Bool := (A.rk && !A.spent) || !(B.rk && !B.spent)

/-- **The walk**: `PushTimer.walkKS` that also asks `yOK` at each step -/
def walkKY (C : FrameKeep.CfgK) (sp : AS → List AS) (l : List Nat) (cutP : UInt16 → Bool) (ok : AS → Bool) (pl : List Nat) (Q : UInt16) : Nat → AS → Bool
  | 0, _ => false
  | n + 1, A => FrameKeep.storesTo l C.E.prg C.E.mask A.pc || cutP A.pc || (ok A && (PushTimer.cutS pl C.E A || ((FrameKeep.preK C.S C.G A).flatMap sp).all fun A₁ =>
    !isRkDec C.E A₁.pc (LagFrames.opOf C.E A₁) && (FrameKeep.kstep C.S C.G C.E C.ops A₁).all fun r =>
    match r with
    | none => false
    | some B =>
      if B.k == A.k then B.pc != Q && yOK A B &&
        ((C.cut.get! B.pc.toNat != 0 && FrameKeep.coverK C B) || walkKY C sp l cutP ok pl Q n B)
      else B.k == A.k + 1 && yOK A B && FrameKeep.watchOK C.W B && FrameKeep.endOK C.G B && C.fin B))

/-- the walk with this file's conditions, on a table `C` (walk 3 of `SideBound`: the timer followed from the scroll handler's call) -/
def walkY (sy : Syms) (m0 : Machine) (C : FrameKeep.CfgK) : Nat → AS → Bool :=
  walkKY C (CollideKeep.rkOff C.E) (FrameKeep.ctlI sy) (EdgeStep.cutPos sy m0) (okY sy m0 C.E) (PushTimer.sideP sy m0) sy.PlayerSubs

/-- what the first walk asks at the scroll handler's call: this walk succeeds, with the timer followed -/
def atY (sy : Syms) (m0 : Machine) (C : FrameKeep.CfgK) (B : AS) : Bool := walkY sy m0 C FrameKeep.fuelK (rkOn B)

/-- the walk of the pause bit up to the cut, then the first walk of `AfterKeep` to the scroll handler's call, then this walk -/
def cfgPY (sy : Syms) (m0 : Machine) (v : UInt8) (q : CtrlKeep.Table) (C1 C : FrameKeep.CfgK) : CtrlKeep.CfgR :=
  { CtrlKeep.cfgPz sy m0 q with
    after := fun B => walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atY sy m0 C) FrameKeep.fuelK (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B) }

/-- **The check of the walk**: the walk of the pause bit up to the cut; from there the first walk of `AfterKeep` to the scroll handler's call; from there this
walk, on the table of `SideBound`'s walk 3. Also: the push's timer and its value are those of `SideBound` and `PushTimer`, and `SideC` is a call of the push -/
def checkY (sy : Syms) (m0 : Machine) (v : UInt8) : Bool :=
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  let P := AfterKeep.q1Search sy m0 v cuts
  let C1 := AfterKeep.q1Cfg sy m0 v P
  let C := SideBound.sbCfg sy m0 P.stops.toList
  let E := FrameModel.Rom.of m0
  (ImpedePosition.sites sy m0).timer == SideBound.sI sy m0 && (ImpedePosition.sites sy m0).tval == PushTimer.pushT sy m0 &&
  E.b sy.SideC == 0x20 && E.w (sy.SideC + 1) == sy.ImpedePlayerMove &&
  decide (256 ≤ SideBound.sI sy m0) && sy.PlayerSubs != sy.EndlessLoop && sy.PlayerCtrlRoutine != sy.PlayerSubs &&
    CtrlKeep.ctrlCheck1 (cfgPY sy m0 v q C1 C) && C1.t.all (walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atY sy m0 C) FrameKeep.fuelK) &&
    C.t.all (walkY sy m0 C FrameKeep.fuelK)

/-- the parts of the check, for a program: the table's size, and the table's states and the starts at the scroll handler's call where the walk fails -/
def checkYParts (sy : Syms) (m0 : Machine) (v : UInt8) : Nat × Nat × Nat × Bool × Bool :=
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  let P := AfterKeep.q1Search sy m0 v cuts
  let C1 := AfterKeep.q1Cfg sy m0 v P
  let C := SideBound.sbCfg sy m0 P.stops.toList
  (C.t.size, (C.t.toList.filter fun A => !walkY sy m0 C FrameKeep.fuelK A).length,
    (P.stops.toList.filter fun B => !atY sy m0 C B).length,
    C1.t.all (walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atY sy m0 C) FrameKeep.fuelK), CtrlKeep.ctrlCheck1 (cfgPY sy m0 v q C1 C))

/-! ## The walk on the machine -/

/-- `A` covers `m`, and a walk from `A` succeeds -/
def LiveKY (C : FrameKeep.CfgK) (sp : AS → List AS) (l : List Nat) (cutP : UInt16 → Bool) (ok : AS → Bool) (pl : List Nat) (Q : UInt16)
    (F : Nat × UInt8) (A : AS) (m : Machine) : Prop :=
  Sim C.E F A m ∧ ∃ n, walkKY C sp l cutP ok pl Q n A = true

theorem yOK_spec {A B : AS} (h : yOK A B = true) (hA : (A.rk && !A.spent) = false) : (B.rk && !B.spent) = false := by
  unfold yOK at h
  rw [hA, Bool.false_or] at h
  cases e : (B.rk && !B.spent) with
  | false => rfl
  | true => rw [e] at h; simp at h

section
variable {C : FrameKeep.CfgK} {sp : AS → List AS} {l : List Nat} {cutP : UInt16 → Bool} {ok : AS → Bool} {pl : List Nat} {Q : UInt16}
  {F : Nat × UInt8} {Fu : Nat}

theorem cover_liveKY (ht : C.t.all (walkKY C sp l cutP ok pl Q Fu) = true) (hkl : C.kl = C.t.map PipeWrites.knownOf) {B : AS} {m : Machine}
    (hs : Sim C.E F B m) (h : FrameKeep.coverK C B = true) :
    ∃ D, LiveKY C sp l cutP ok pl Q F D m ∧ D.k = B.k ∧ D.rk = B.rk ∧ D.spent = B.spent := by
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
    obtain ⟨r1, r2⟩ := PushCancel.le_rk hle
    exact ⟨D, ⟨sim_le hle hs, Fu, hall⟩, (PipeWrites.le_k hle).symm, r1.symm, r2.symm⟩
  · cases h2

/-- **One step of the walk** (as `PushCancel.live_stepKX`): the state meets `ok`; and a state that does not follow the timer leads to one that does not
follow it -/
theorem live_stepKY (hsp : Cov C.E F sp) (ht : C.t.all (walkKY C sp l cutP ok pl Q Fu) = true) (hkl : C.kl = C.t.map PipeWrites.knownOf)
    (hops : C.ops = (aRows C.E).toArray) {A : AS} {m : Machine} (hl : LiveKY C sp l cutP ok pl Q F A m)
    (hok : ok A = true → FrameKeep.CleanK C.G C.S.store m ∧ PushTimer.SideWL pl m)
    (hx : FrameKeep.storesTo l m.prg m.prgMask m.pc = false) (hp : cutP m.pc = false) :
    ok A = true ∧
    ((∃ A', LiveKY C sp l cutP ok pl Q F A' (go step m).2 ∧ A'.k = A.k ∧ (go step m).2.frame = m.frame ∧ m.fdot + 3 ≤ (go step m).2.fdot ∧
        ((A.rk && !A.spent) = false → (A'.rk && !A'.spent) = false)) ∨
     ((go step m).2.frame = m.frame + 1)) := by
  obtain ⟨hs, n, hw0⟩ := hl
  cases n with
  | zero => simp [walkKY] at hw0
  | succ n =>
    have hx' : FrameKeep.storesTo l C.E.prg C.E.mask A.pc = false := by rw [← hs.prg, ← hs.mask, ← hs.pc]; exact hx
    have hp' : cutP A.pc = false := by rw [← hs.pc]; exact hp
    simp only [walkKY, hx', hp', Bool.false_or, Bool.and_eq_true] at hw0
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
        obtain ⟨⟨_, hY⟩, hw4⟩ := hw3
        rcases hw4 with ⟨_, h3⟩ | h3
        · obtain ⟨D, hD, hk, hrk, hsp'⟩ := cover_liveKY ht hkl h1 h3
          exact ⟨D, hD, by rw [hk, k1], k2, k3, fun a => by rw [hrk, hsp']; exact yOK_spec hY a⟩
        · exact ⟨B, ⟨h1, n, h3⟩, k1, k2, k3, fun a => yOK_spec hY a⟩
      · right
        exact k2

/-- **The walk covers every instruction of the frame from `k` on** (as `PushCancel.coverKX`) -/
theorem coverKY (hsp : Cov C.E F sp) (ht : C.t.all (walkKY C sp l cutP ok pl Q Fu) = true) (hkl : C.kl = C.t.map PipeWrites.knownOf)
    (hops : C.ops = (aRows C.E).toArray) {m : Machine} {i : UInt8} {k Fu' : Nat} {A : AS} (hw : walkKY C sp l cutP ok pl Q Fu' A = true)
    (hs : Sim C.E F A (trace m i k)) (hf : (trace m i k).frame = m.frame)
    (hcl : ∀ j, k ≤ j → (trace m i j).frame = m.frame → ∀ A, Sim C.E F A (trace m i j) → ok A = true →
      FrameKeep.CleanK C.G C.S.store (trace m i j) ∧ PushTimer.SideWL pl (trace m i j))
    (hx : ∀ j, FrameKeep.storesTo l (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false)
    (hp : ∀ j, k ≤ j → (trace m i j).frame = m.frame → cutP (trace m i j).pc = false) :
    ∀ d, (trace m i (k + d)).frame = m.frame → ∃ A, LiveKY C sp l cutP ok pl Q F A (trace m i (k + d)) := by
  have key : ∀ d, (∃ A, LiveKY C sp l cutP ok pl Q F A (trace m i (k + d)) ∧ (trace m i (k + d)).frame = m.frame) ∨
      (trace m i (k + d)).frame = m.frame + 1 := by
    intro d
    induction d with
    | zero => exact Or.inl ⟨A, ⟨hs, Fu', hw⟩, hf⟩
    | succ d ih =>
      rcases ih with ⟨A, h1, h2⟩ | h1
      · have hh := h1.1.halted
        have hn : ¬ (((trace m i (k + d)).frame ≥ m.frame + 1 || (trace m i (k + d)).halted) = true) := by simp [h2, hh]
        have e : trace m i (k + (d + 1)) = (go step (trace m i (k + d))).2 := by
          show PipeEntryRule.nxt (m.frame + 1) (trace m i (k + d)) = _
          simp only [PipeEntryRule.nxt, if_neg hn]
        rw [e]
        rcases (live_stepKY hsp ht hkl hops h1 (hcl (k + d) (by omega) h2 A h1.1) (hx (k + d)) (hp (k + d) (by omega) h2)).2 with
          ⟨A', a1, _, a3, _, _⟩ | a1
        · exact Or.inl ⟨A', a1, by rw [a3, h2]⟩
        · exact Or.inr (by rw [a1, h2])
      · have hst : ((trace m i (k + d)).frame ≥ m.frame + 1 || (trace m i (k + d)).halted) = true := by simp [h1]
        rw [show k + (d + 1) = k + d + 1 by omega, PipeEntryRule.trace_stop hst 1]
        exact Or.inr h1
  intro d hfd
  rcases key d with ⟨A, h1, _⟩ | h1
  · exact ⟨A, h1⟩
  · rw [hfd] at h1; omega

/-- a live state meets `ok` at a machine that stores no byte of `l` by its address and is at no place of `cutP` -/
theorem ok_of_liveY {A : AS} {m : Machine} (hl : LiveKY C sp l cutP ok pl Q F A m) (hx : FrameKeep.storesTo l m.prg m.prgMask m.pc = false)
    (hp : cutP m.pc = false) : ok A = true := by
  obtain ⟨hs, n, hw0⟩ := hl
  cases n with
  | zero => simp [walkKY] at hw0
  | succ n =>
    have hx' : FrameKeep.storesTo l C.E.prg C.E.mask A.pc = false := by rw [← hs.prg, ← hs.mask, ← hs.pc]; exact hx
    have hp' : cutP A.pc = false := by rw [← hs.pc]; exact hp
    simp only [walkKY, hx', hp', Bool.false_or, Bool.and_eq_true] at hw0
    exact hw0.1

end

/-- the return of a machine at a call's entry is that of an abstract state that covers it and knows it -/
theorem returnPc_of_retK {E : Env} {F : Nat × UInt8} {A : AS} {m : Machine} (hs : Sim E F A m) {r : UInt16} (h : retK A = some r) :
    ImpedePosition.returnPc m = r := by
  simp only [retK] at h
  split at h
  · rename_i hk
    simp only [Bool.and_eq_true] at hk
    have e1 := PipeEntryRule.known_eq hk.1 (hs.ram _ (FrameModel.mask_stk _))
    have e2 := PipeEntryRule.known_eq hk.2 (hs.ram _ (FrameModel.mask_stk _))
    unfold ImpedePosition.returnPc
    rw [hs.s, e1, e2]
    exact Option.some.inj h
  · cases h

/-! ## One frame -/

section Frame
variable {m0 : Machine}

theorem checkY_parts {v : UInt8} (h : checkY sy m0 v = true) :
    (ImpedePosition.sites sy m0).timer = SideBound.sI sy m0 ∧ (ImpedePosition.sites sy m0).tval = PushTimer.pushT sy m0 ∧
      sy.PlayerCtrlRoutine ≠ sy.PlayerSubs := by
  simp only [checkY, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, h.1.1.1.2⟩

/-- **After the timer is at the push's value, every entry of the push returns to the instruction after `SideC`** (the walk on one frame, as
`PushCancel.keep_x`): with the hypotheses of `PushTimer.pix_end`, the frame comes to the scroll handler's call at `kq`, the first time after the player's
routine; and if from there each instruction of the frame meets `PositionKeep.PosW` and `PushTimer.SideW` at the stores that may reach the timer, and the timer
at `kq` is below the push's value, then from an instruction `r` of the frame from `kq` on where the timer is at the push's value, the timer stays there to the
frame's end, and every entry of the push from `r` on returns to the instruction after `SideC` -/
theorem plat_after (hc : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} (hr : checkY sy m0 v = true) (hst : PositionWriters.offStack sy = true) {m : Machine}
    {i : UInt8} (h0 : FrameKeep.StartK sy m0 m) (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) (hv : CtrlKeep.AreaOK sy v m) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine) :
    ∃ kq, n₀ < kq ∧ (trace m i kq).pc = sy.PlayerSubs ∧ (trace m i kq).frame = m.frame ∧ (∀ j, n₀ < j → j < kq → (trace m i j).pc ≠ sy.PlayerSubs) ∧
      ((∀ j, kq ≤ j → (trace m i j).frame = m.frame → PositionKeep.PosW sy m0 (trace m i j) ∧ (PushTimer.NearW sy m0 (trace m i j) → PushTimer.SideW sy m0 (trace m i j))) →
        ((trace m i kq).ram.get! (SideBound.sI sy m0)).toNat < (PushTimer.pushT sy m0).toNat →
        ∀ r, kq ≤ r → (trace m i r).frame = m.frame → (trace m i r).ram.get! (SideBound.sI sy m0) = PushTimer.pushT sy m0 →
          ∀ n, r ≤ n → (trace m i n).frame = m.frame →
            (trace m i n).ram.get! (SideBound.sI sy m0) = PushTimer.pushT sy m0 ∧
            ((trace m i n).pc = sy.ImpedePlayerMove → ImpedePosition.returnPc (trace m i n) = platRet sy)) := by
  simp only [checkY, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h256⟩, _⟩, _⟩, hp1⟩, hp2⟩, hp4⟩ := hr
  have hclF : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_E (hcl n)
  have hclK : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_F (hclF n)
  have hx' : ∀ j, FrameKeep.storesTo (FrameKeep.ctlI sy) (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false := hx
  generalize CtrlKeep.cutTable sy m0 true = q at hp1 hp2 hp4
  generalize CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q) = cuts at hp1 hp2 hp4
  generalize AfterKeep.q1Search sy m0 v cuts = P at hp1 hp2 hp4
  rcases CtrlKeep.cut_or_end2 (C := cfgPY sy m0 v q (AfterKeep.q1Cfg sy m0 v P) (SideBound.sbCfg sy m0 P.stops.toList))
      hp1 rfl rfl rfl (CtrlKeep.cfg_start q _ true h0) hclK with ⟨k₀, a1, a2, _, a4, a5, B, _, hB2, hs⟩ | ⟨hno, _⟩
  · have hk0 : k₀ = n₀ := by
      rcases Nat.lt_trichotomy k₀ n₀ with h | h | h
      · exact absurd a1 (hfirst k₀ h)
      · exact h
      · exact absurd harr (a4 n₀ h)
    subst hk0
    have hV := EdgeStep.watched_at hc h0 hclK hv a1 a2 a4
    have hsA := CtrlKeep.sim_toA (W := CtrlKeep.watchA sy m0 v) hs (CtrlKeep.watchA_lt v) hV
    have hw : walkQ1 (AfterKeep.q1Cfg sy m0 v P) (FrameKeep.ctlI sy) sy.PlayerSubs (atY sy m0 (SideBound.sbCfg sy m0 P.stops.toList)) FrameKeep.fuelK
        (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B) = true := hB2
    obtain ⟨kq, hkq, hqq, hfq, _, hbq, Bq, hatq, hsq⟩ :=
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
        okY sy m0 (SideBound.sbCfg sy m0 P.stops.toList).E A = true →
        FrameKeep.CleanK (SideBound.sbCfg sy m0 P.stops.toList).G (SideBound.sbCfg sy m0 P.stops.toList).S.store (trace m i j) ∧
          PushTimer.SideWL (PushTimer.sideP sy m0) (trace m i j) := by
      intro j hj hfj A hsA' hokY
      have hokA : PushTimer.okS sy m0 (SideBound.sbCfg sy m0 P.stops.toList).E A = true := by
        simp only [okY, PushCancel.okX, Bool.and_eq_true] at hokY
        exact hokY.1.1
      have W := hp j hj hfj
      have hpx : ∀ t, PipeWrites.wTarget (PipeWrites.opAt (trace m i j)) (trace m i j) = some t → t < 0x2000 → (t &&& 0x7FF).toNat ∉ PushTimer.pixI sy m0 := by
        intro t ht hlt
        obtain ⟨n1, p1, p2, p3, i1⟩ := PushTimer.okS_spec hsA' hokA (PushTimer.wTarget_ops ht)
        exact PushTimer.posW_plain W.1 hst n1 hsA'.halted p1 p2 p3 i1 ht hlt
      have hW := PushTimer.sideW_of_near h256 hsA' hokA W.2
      exact ⟨PushTimer.cleanS_of (hcl j) hW hpx, PushTimer.sideWL_of hW hpx⟩
    have hcov := coverKY (C := SideBound.sbCfg sy m0 P.stops.toList) CollideKeep.cov_rkOff hp4 rfl rfl hatq hs2 hfq hclX hx' hcp
    -- a live state where the timer is at the push's value does not follow it
    have nf : ∀ j A, LiveKY (SideBound.sbCfg sy m0 P.stops.toList) (CollideKeep.rkOff (SideBound.sbCfg sy m0 P.stops.toList).E) (FrameKeep.ctlI sy)
        (EdgeStep.cutPos sy m0) (okY sy m0 (SideBound.sbCfg sy m0 P.stops.toList).E) (PushTimer.sideP sy m0) sy.PlayerSubs
        ((m.frame, (2 : UInt8)).1, (trace m i kq).ram.get! (SideBound.sI sy m0)) A (trace m i j) →
        (trace m i j).ram.get! (SideBound.sI sy m0) = PushTimer.pushT sy m0 → (A.rk && !A.spent) = false := by
      intro j A hA hs
      cases e : (A.rk && !A.spent) with
      | false => rfl
      | true =>
        exfalso
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at e
        have ee := hA.1.rkv e.1
        rw [e.2] at ee
        have e3 : (trace m i j).ram.get! (SideBound.sI sy m0) = (trace m i kq).ram.get! (SideBound.sI sy m0) := ee
        rw [hs] at e3
        rw [← e3] at hlt
        exact Nat.lt_irrefl _ hlt
    -- a live state that does not follow the timer knows it to be the push's value
    have kt : ∀ j A, kq ≤ j → (trace m i j).frame = m.frame → LiveKY (SideBound.sbCfg sy m0 P.stops.toList) (CollideKeep.rkOff (SideBound.sbCfg sy m0 P.stops.toList).E) (FrameKeep.ctlI sy)
        (EdgeStep.cutPos sy m0) (okY sy m0 (SideBound.sbCfg sy m0 P.stops.toList).E) (PushTimer.sideP sy m0) sy.PlayerSubs
        ((m.frame, (2 : UInt8)).1, (trace m i kq).ram.get! (SideBound.sI sy m0)) A (trace m i j) →
        (A.rk && !A.spent) = false → (trace m i j).ram.get! (SideBound.sI sy m0) = PushTimer.pushT sy m0 ∧
          ((trace m i j).pc = sy.ImpedePlayerMove → ImpedePosition.returnPc (trace m i j) = platRet sy) := by
      intro j A hj hfj hA hn
      have hok := ok_of_liveY hA (hx' j) (hcp j hj hfj)
      simp only [okY, PushCancel.okX, PushCancel.okJ, Bool.and_eq_true] at hok
      obtain ⟨⟨_, hJ⟩, hR⟩ := hok
      rw [hn, Bool.false_or] at hJ
      simp only [PushTimer.eqAt, Bool.and_eq_true, beq_iff_eq] at hJ
      refine ⟨(PipeEntryRule.known_eq hJ.1 (hA.1.ram _ SideBound.sI_lt)).trans hJ.2, fun hpc => ?_⟩
      unfold pushRetOK at hR
      have hpc' : A.pc = sy.ImpedePlayerMove := by rw [← hA.1.pc]; exact hpc
      simp only [hpc', bne_self_eq_false, hn, Bool.false_or, beq_iff_eq] at hR
      exact returnPc_of_retK hA.1 hR
    intro r hr hfr hsr
    -- from `r` on, the timer stays at the push's value
    have key : ∀ d, ((trace m i (r + d)).ram.get! (SideBound.sI sy m0) = PushTimer.pushT sy m0 ∧ (trace m i (r + d)).frame = m.frame) ∨
        (trace m i (r + d)).frame = m.frame + 1 := by
      intro d
      induction d with
      | zero => exact Or.inl ⟨hsr, hfr⟩
      | succ d ih =>
        rcases ih with ⟨h1, h2⟩ | h1
        · obtain ⟨A, hA⟩ := hcov (r + d - kq) (by rw [show kq + (r + d - kq) = r + d by omega]; exact h2)
          rw [show kq + (r + d - kq) = r + d by omega] at hA
          have hn := nf (r + d) A hA h1
          have hh := hA.1.halted
          have hst2 : ¬ (((trace m i (r + d)).frame ≥ m.frame + 1 || (trace m i (r + d)).halted) = true) := by simp [h2, hh]
          have e : trace m i (r + (d + 1)) = (go step (trace m i (r + d))).2 := by
            show PipeEntryRule.nxt (m.frame + 1) (trace m i (r + d)) = _
            simp only [PipeEntryRule.nxt, if_neg hst2]
          rw [e]
          rcases (live_stepKY CollideKeep.cov_rkOff hp4 rfl rfl hA (hclX (r + d) (by omega) h2 A hA.1) (hx' (r + d)) (hcp (r + d) (by omega) h2)).2 with
            ⟨A', a1, _, a3, _, a5⟩ | a1
          · have hf' : (go step (trace m i (r + d))).2.frame = m.frame := by rw [a3, h2]
            refine Or.inl ⟨?_, hf'⟩
            have e' : (go step (trace m i (r + d))).2 = trace m i (r + d + 1) := by rw [← e, show r + (d + 1) = r + d + 1 by omega]
            rw [e'] at a1 hf' ⊢
            exact (kt (r + d + 1) A' (by omega) hf' a1 (a5 hn)).1
          · exact Or.inr (by rw [a1, h2])
        · have hs1 : ((trace m i (r + d)).frame ≥ m.frame + 1 || (trace m i (r + d)).halted) = true := by simp [h1]
          rw [show r + (d + 1) = r + d + 1 by omega, PipeEntryRule.trace_stop hs1 1]
          exact Or.inr h1
    intro n hn hfn
    rcases key (n - r) with ⟨h1, _⟩ | h1
    · rw [show r + (n - r) = n by omega] at h1
      obtain ⟨A, hA⟩ := hcov (n - kq) (by rw [show kq + (n - kq) = n by omega]; exact hfn)
      rw [show kq + (n - kq) = n by omega] at hA
      exact kt n A (by omega) hfn hA (nf n A hA h1)
    · rw [show r + (n - r) = n by omega, hfn] at h1
      omega
  · exact absurd harr (hno n₀ hf0)

/-! ## The frames that `Moves.stop` still asks -/

/-- **What the frame does after the scroll handler's call `k` that can undo a push, narrowed** (round 44): the clamp runs (as `PushCancel.Undo`), or after a
call of the push that moved him the push runs again from the platforms' side collision (its return is the instruction after `SideC`) -/
def UndoQ (sy : Syms) (m0 : Machine) (M : Machine) (i : UInt8) (k : Nat) : Prop :=
  (∃ n, k ≤ n ∧ (trace M i n).frame = M.frame ∧ (trace M i n).pc = (ScreenClamp.places sy m0).entry) ∨
  (∃ n₁ n₂, k ≤ n₁ ∧ n₁ < n₂ ∧ (trace M i n₂).frame = M.frame ∧ (trace M i n₁).pc = sy.ImpedePlayerMove ∧ (trace M i n₂).pc = sy.ImpedePlayerMove ∧
    ImpedePosition.pushes ((trace M i n₁).ram.get! (ImpedePosition.sites sy m0).side) (peek (trace M i n₁) sy.Player_X_Speed) = true ∧
    ImpedePosition.returnPc (trace M i n₂) = platRet sy)

/-- `UndoQ` gives `PushCancel.Undo` -/
theorem undo_of {m0 M : Machine} {i : UInt8} {k : Nat} (h : UndoQ sy m0 M i k) : PushCancel.Undo sy m0 M i k := by
  rcases h with h | ⟨n₁, n₂, a, b, c, d, e, f, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨n₁, n₂, a, b, c, d, e, f⟩

/-- **A frame that ends at the position of the scroll handler's call `k` with the side collision's timer at the push's value meets `UndoQ` from `k` on**
(round 44; round 43's `PushCancel.cancel_frame` with `Undo`): the clamp runs, or after a call of the push that moved him the push runs again from the
platforms' side collision. The hypotheses are those of `PushCancel.cancel_frame` and the check `checkY` of this file's walk. -/
theorem cancel_frameP (hc : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} (hX : PushCancel.checkX sy m0 v = true) (hY : checkY sy m0 v = true)
    (hpk : PositionKeep.pCheck sy m0 v = true)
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
    UndoQ sy m0 m i k := by
  obtain ⟨hw0, hi, _, hsI, idle⟩ := PositionKeep.pCheck_parts hpk
  have hoff := (PositionWriters.wCheck_facts hw0).2.2
  obtain ⟨hti, htv, hne⟩ := checkY_parts hY
  have hclF : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_E (hcl n)
  -- the timer at the scroll handler's call is below the push's value (`SideBound.side_subs`)
  have hlt := SideBound.side_subs hc h1c hsc hpl hpt h0 hclF hx hv htc hs harr hf0 hfirst hk hpc hb
  obtain ⟨kq, hkq, hqq, _, hbq, HY⟩ := plat_after hc hY hoff h0 hcl hx hv harr hf0 hfirst
  have hkk : k = kq := by
    rcases Nat.lt_trichotomy k kq with h | h | h
    · rcases Nat.eq_or_lt_of_le hk with e | e
      · subst e; rw [harr] at hpc; exact absurd hpc hne
      · exact absurd hpc (hbq k e h)
    · exact h
    · exact absurd hqq (hb kq hkq h)
  subst hkk
  refine Classical.byContradiction fun hno => ?_
  simp only [UndoQ, not_or, not_exists, not_and] at hno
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
    -- the walk of round 43 (`PushCancel.keep_x`) comes to the same scroll handler's call
    obtain ⟨kq', hkq', hqq', _, hbq', HX⟩ := PushCancel.keep_x hc hX hoff h0 hcl hx hv harr hf0 hfirst
    have ekq : kq' = k := by
      rcases Nat.lt_trichotomy kq' k with h | h | h
      · exact absurd hqq' (hbq kq' hkq' h)
      · exact h
      · exact absurd hqq (hbq' k hkq h)
    rw [ekq] at HX
    have hkeep := HX (fun j hj hfj => hp k j hk hj hpc hfj) hlt
    have HYa := HY (fun j hj hfj => hp k j hk hj hpc hfj) hlt
    have E := PushCancel.cancel_end hi hti idle hsI hoff time hbe hkb live F hpc (fun n h1 h2 => (hp k n hk h1 hpc (live n h1 h2)).1)
      (fun n h1 h2 hin hsn => hkeep n h1 (live n h1 h2) hin hsn) (fun n h1 h2 => hnc n h1 (live n h1 h2))
      (fun n₁ r n₂ h1 h2 h3 h4 h5 h6 h7 h8 => by
        -- from the return of the call that moved him the timer is at the push's value, and the push's entry `n₂` returns after `SideC`
        have hr := HYa r (by omega) (live r (by omega) (by omega)) (by rw [← hti, h7, htv])
        exact hnp n₁ n₂ h1 (by omega) (live n₂ (by omega) h4) h5 h8 h6 ((hr n₂ h3 (live n₂ (by omega) h4)).2 h8))
      hP
    rw [hsT] at E
    rw [← E] at hlt
    exact Nat.lt_irrefl _ hlt
  · rw [← he] at hsT
    rw [hsT] at hlt
    exact Nat.lt_irrefl _ hlt

end Frame

end Smbrta.PushPlatform
