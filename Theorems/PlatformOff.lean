import Theorems.ClampPlace

/-!
# Above ground: without the platforms' routines, a push that moved him is not followed by another push on its frame

Round 44 (`PushPlatform`) asks the field `SurfaceFrames.Moves.stop` on two kinds of frames (`ClampPlace.UndoP`): the clamp runs after the scroll handler's
call `Q` with him far right on the screen, or after a call of the push that moved him the push runs again from the platforms' side collision (its return is the
instruction after `SideC`, the call in `PlatformSideCollisions`). Here the second kind is gone, under a condition on single instructions: from `Q` to the
frame's end no instruction is at the entry of a platform's routine (`RunLargePlatform`, `RunSmallPlatform`: `PlatNo`, the field `OnFrames.platNo`).

The steps:

* the walk of `PushPlatform` (TaintRun's abstract machine from `Q` to the frame's end, the side collision's timer `s` followed) stops a path at the entry of a
  platform's routine (`cutZ`: a place the machine does not reach, by `PlatNo`), and its table is searched with that stop (`zCfg`);
* at the push's entry the walk asks that the state follows `s` (`pushNone`): no state where `s` is no longer followed (after a call of the push that moved him)
  comes to the push's entry;
* at `Q` the timer is below the push's value `t` (`SideBound.side_subs`), so on the machine a state of the walk where the timer is `t` does not follow it; from
  the return of a call that moved him the timer stays `t` to the frame's end, and no instruction from there is at the push's entry (`none_after`).

With the chain of pieces of `PushCancel.cancel_end` this gives `cancel_frameZ`: a frame that ends at the position of `Q` with `s` at `t` runs the clamp after `Q`
(`UndoC`). With `ClampPlace.far_frame` the field `Moves.stop` is asked only where the clamp runs after `Q` with him far right on the screen (`UndoF`).

The search is no part of the proof: the check walks every state of its table. No game data. Page: `1-1/e-2-10-3-35-PlatformOff.md`.
-/

namespace Smbrta.PlatformOff

open PipeTransition (frame)
open PipeTransitionAll (go)
open TaintRun
open PipeWrites
open PipeEntryRule (trace)
open AfterKeep (walkQ1 rkOn)

variable {sy : Syms}

/-! ## The condition on one instruction -/

/-- the entries of the platforms' routines -/
def platAt (sy : Syms) (pc : UInt16) : Bool := pc == sy.RunLargePlatform || pc == sy.RunSmallPlatform

/-- **The condition on one instruction** (the field `OnFrames.platNo`, from the scroll handler's call to the frame's end): the machine is not at the entry of a
platform's routine -/
def PlatNo (sy : Syms) (m : Machine) : Prop := m.pc ≠ sy.RunLargePlatform ∧ m.pc ≠ sy.RunSmallPlatform

/-- `PlatNo`, for a program -/
def platNoB (sy : Syms) (m : Machine) : Bool := !platAt sy m.pc

theorem platAt_false {m : Machine} (h : PlatNo sy m) : platAt sy m.pc = false := by
  unfold platAt
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  exact ⟨h.1, h.2⟩

/-! ## The walk -/

/-- **Where the walk stops a path**: the places of `EdgeStep.cutPos` (stores of the position by its address, which `PosW` keeps inside the push and the clamp),
and the entries of the platforms' routines (which `PlatNo` excludes) -/
def cutZ (sy : Syms) (m0 : Machine) (pc : UInt16) : Bool := EdgeStep.cutPos sy m0 pc || platAt sy pc

/-- **What the walk asks at the push's entry**: the state follows the side collision's timer -/
def pushNone (sy : Syms) (A : AS) : Bool := A.pc != sy.ImpedePlayerMove || (A.rk && !A.spent)

/-- the walk's condition at a state: `PushCancel.okX` and `pushNone` -/
def okZ (sy : Syms) (m0 : Machine) (E : Env) (A : AS) : Bool := PushCancel.okX sy m0 E A && pushNone sy A

/-- the search of the walk's table, as `SideBound.searchSB` with the stop `cutZ`: no part of the proof -/
def searchZ (sy : Syms) (m0 : Machine) (starts : List AS) : PrevKeep.PS :=
  let S := FrameKeep.spotOf sy m0
  let G := PushTimer.guardS sy m0
  let E := { PipeEntryRule.envOf m0 with rkI := SideBound.sI sy m0 }
  let key := PrevKeep.keyP S G []
  let X := (starts.map rkOn).foldl (PrevKeep.routeP S G [] key) {}
  PushTimer.searchS S G E key (aRows E).toArray (CollideKeep.rkOff E) (SideBound.finSB sy m0) (FrameKeep.ctlI sy) (cutZ sy m0)
    (PushTimer.okS sy m0 E) (PushTimer.sideP sy m0) sy.PlayerSubs { X }

/-- **The walk's table**, from the states at the scroll handler's call `starts` (as `SideBound.sbCfg`, searched with the stop `cutZ`) -/
def zCfg (sy : Syms) (m0 : Machine) (starts : List AS) : FrameKeep.CfgK :=
  let S := FrameKeep.spotOf sy m0
  let G := PushTimer.guardS sy m0
  let E := { PipeEntryRule.envOf m0 with rkI := SideBound.sI sy m0 }
  let key := PrevKeep.keyP S G []
  let q := FrameKeep.tableOfKW key (searchZ sy m0 starts).X
  { E, ops := (aRows E).toArray, S, G, W := [], t := q.1, kl := q.1.map PipeWrites.knownOf, idx := q.2.1, cut := q.2.2, key, fin := SideBound.finSB sy m0 }

/-- the walk with this file's conditions (`PushPlatform.walkKY` with the stop `cutZ` and `okZ`) -/
def walkZ (sy : Syms) (m0 : Machine) (C : FrameKeep.CfgK) : Nat → AS → Bool :=
  PushPlatform.walkKY C (CollideKeep.rkOff C.E) (FrameKeep.ctlI sy) (cutZ sy m0) (okZ sy m0 C.E) (PushTimer.sideP sy m0) sy.PlayerSubs

/-- what the first walk asks at the scroll handler's call: this walk succeeds, with the timer followed -/
def atZ (sy : Syms) (m0 : Machine) (C : FrameKeep.CfgK) (B : AS) : Bool := walkZ sy m0 C FrameKeep.fuelK (rkOn B)

/-- the walk of the pause bit up to the cut, then the first walk of `AfterKeep` to the scroll handler's call, then this walk -/
def cfgPZ (sy : Syms) (m0 : Machine) (v : UInt8) (q : CtrlKeep.Table) (C1 C : FrameKeep.CfgK) : CtrlKeep.CfgR :=
  { CtrlKeep.cfgPz sy m0 q with
    after := fun B => walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atZ sy m0 C) FrameKeep.fuelK (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B) }

/-- **The check of the walk**: the walk of the pause bit up to the cut; from there the first walk of `AfterKeep` to the scroll handler's call; from there this
walk, on its table. Also: the push's timer and its value are those of `SideBound` and `PushTimer` -/
def checkZ (sy : Syms) (m0 : Machine) (v : UInt8) : Bool :=
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  let P := AfterKeep.q1Search sy m0 v cuts
  let C1 := AfterKeep.q1Cfg sy m0 v P
  let C := zCfg sy m0 P.stops.toList
  (ImpedePosition.sites sy m0).timer == SideBound.sI sy m0 && (ImpedePosition.sites sy m0).tval == PushTimer.pushT sy m0 &&
  decide (256 ≤ SideBound.sI sy m0) && sy.PlayerSubs != sy.EndlessLoop && sy.PlayerCtrlRoutine != sy.PlayerSubs &&
    CtrlKeep.ctrlCheck1 (cfgPZ sy m0 v q C1 C) && C1.t.all (walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atZ sy m0 C) FrameKeep.fuelK) &&
    C.t.all (walkZ sy m0 C FrameKeep.fuelK)

/-- the parts of the check, for a program: the table's size, the table's states at the push's entry, the table's states and the starts at the scroll handler's
call where the walk fails, and the two walks before -/
def checkZParts (sy : Syms) (m0 : Machine) (v : UInt8) : Nat × Nat × Nat × Nat × Bool × Bool :=
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  let P := AfterKeep.q1Search sy m0 v cuts
  let C1 := AfterKeep.q1Cfg sy m0 v P
  let C := zCfg sy m0 P.stops.toList
  (C.t.size, (C.t.toList.filter fun A => A.pc == sy.ImpedePlayerMove).length, (C.t.toList.filter fun A => !walkZ sy m0 C FrameKeep.fuelK A).length,
    (P.stops.toList.filter fun B => !atZ sy m0 C B).length,
    C1.t.all (walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atZ sy m0 C) FrameKeep.fuelK), CtrlKeep.ctrlCheck1 (cfgPZ sy m0 v q C1 C))

/-! ## One frame -/

section Frame
variable {m0 : Machine}

theorem checkZ_parts {v : UInt8} (h : checkZ sy m0 v = true) :
    (ImpedePosition.sites sy m0).timer = SideBound.sI sy m0 ∧ (ImpedePosition.sites sy m0).tval = PushTimer.pushT sy m0 ∧
      sy.PlayerCtrlRoutine ≠ sy.PlayerSubs := by
  simp only [checkZ, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.2⟩

/-- **After the timer is at the push's value, no instruction is at the push's entry** (the walk on one frame, as `PushPlatform.plat_after`): with the
hypotheses of `PushTimer.pix_end`, the frame comes to the scroll handler's call at `kq`, the first time after the player's routine; and if from there each
instruction of the frame meets `PositionKeep.PosW`, `PushTimer.SideW` at the stores that may reach the timer and `PlatNo`, and the timer at `kq` is below the
push's value, then from an instruction `r` of the frame from `kq` on where the timer is at the push's value, the timer stays there to the frame's end, and no
instruction from `r` on is at the push's entry -/
theorem none_after (hc : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} (hr : checkZ sy m0 v = true) (hst : PositionWriters.offStack sy = true) {m : Machine}
    {i : UInt8} (h0 : FrameKeep.StartK sy m0 m) (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) (hv : CtrlKeep.AreaOK sy v m) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine) :
    ∃ kq, n₀ < kq ∧ (trace m i kq).pc = sy.PlayerSubs ∧ (trace m i kq).frame = m.frame ∧ (∀ j, n₀ < j → j < kq → (trace m i j).pc ≠ sy.PlayerSubs) ∧
      ((∀ j, kq ≤ j → (trace m i j).frame = m.frame → PositionKeep.PosW sy m0 (trace m i j) ∧ (PushTimer.NearW sy m0 (trace m i j) → PushTimer.SideW sy m0 (trace m i j))) →
        (∀ j, kq ≤ j → (trace m i j).frame = m.frame → PlatNo sy (trace m i j)) →
        ((trace m i kq).ram.get! (SideBound.sI sy m0)).toNat < (PushTimer.pushT sy m0).toNat →
        ∀ r, kq ≤ r → (trace m i r).frame = m.frame → (trace m i r).ram.get! (SideBound.sI sy m0) = PushTimer.pushT sy m0 →
          ∀ n, r ≤ n → (trace m i n).frame = m.frame →
            (trace m i n).ram.get! (SideBound.sI sy m0) = PushTimer.pushT sy m0 ∧ (trace m i n).pc ≠ sy.ImpedePlayerMove) := by
  simp only [checkZ, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, h256⟩, _⟩, _⟩, hp1⟩, hp2⟩, hp4⟩ := hr
  have hclF : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_E (hcl n)
  have hclK : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_F (hclF n)
  have hx' : ∀ j, FrameKeep.storesTo (FrameKeep.ctlI sy) (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false := hx
  generalize CtrlKeep.cutTable sy m0 true = q at hp1 hp2 hp4
  generalize CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q) = cuts at hp1 hp2 hp4
  generalize AfterKeep.q1Search sy m0 v cuts = P at hp1 hp2 hp4
  rcases CtrlKeep.cut_or_end2 (C := cfgPZ sy m0 v q (AfterKeep.q1Cfg sy m0 v P) (zCfg sy m0 P.stops.toList))
      hp1 rfl rfl rfl (CtrlKeep.cfg_start q _ true h0) hclK with ⟨k₀, a1, a2, _, a4, a5, B, _, hB2, hs⟩ | ⟨hno, _⟩
  · have hk0 : k₀ = n₀ := by
      rcases Nat.lt_trichotomy k₀ n₀ with h | h | h
      · exact absurd a1 (hfirst k₀ h)
      · exact h
      · exact absurd harr (a4 n₀ h)
    subst hk0
    have hV := EdgeStep.watched_at hc h0 hclK hv a1 a2 a4
    have hsA := CtrlKeep.sim_toA (W := CtrlKeep.watchA sy m0 v) hs (CtrlKeep.watchA_lt v) hV
    have hw : walkQ1 (AfterKeep.q1Cfg sy m0 v P) (FrameKeep.ctlI sy) sy.PlayerSubs (atZ sy m0 (zCfg sy m0 P.stops.toList)) FrameKeep.fuelK
        (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B) = true := hB2
    obtain ⟨kq, hkq, hqq, hfq, _, hbq, Bq, hatq, hsq⟩ :=
      AfterKeep.q1_run (C := AfterKeep.q1Cfg sy m0 v P) hp2 rfl rfl (by show 2 ≤ (2 : UInt8).toNat; decide) hw hsA a2 a5 hclF hx'
    refine ⟨kq, hkq, hqq, hfq, hbq, fun hp hpn hlt => ?_⟩
    have hcp : ∀ j, kq ≤ j → (trace m i j).frame = m.frame → cutZ sy m0 (trace m i j).pc = false := by
      intro j hj hfj
      have W := (hp j hj hfj).1.1
      have hpg := StepPrg.trace_prg m i j
      have e1 : (trace m i j).prg = m0.prg := hpg.1.trans h0.prg
      have e2 : (trace m i j).prgMask = m0.prgMask := hpg.2.trans h0.mask
      rw [e1, e2] at W
      unfold cutZ EdgeStep.cutPos
      rw [platAt_false (hpn j hj hfj), Bool.or_false]
      cases hs : FrameKeep.storesTo (PositionWriters.posI sy) m0.prg m0.prgMask (trace m i j).pc with
      | false => rfl
      | true => rw [W hs]; rfl
    have hs2 : Sim (zCfg sy m0 P.stops.toList).E ((m.frame, (2 : UInt8)).1, (trace m i kq).ram.get! (SideBound.sI sy m0)) (rkOn Bq) (trace m i kq) :=
      AfterKeep.sim_rkOn hsq
    have hclX : ∀ j, kq ≤ j → (trace m i j).frame = m.frame → ∀ A, Sim (zCfg sy m0 P.stops.toList).E
        ((m.frame, (2 : UInt8)).1, (trace m i kq).ram.get! (SideBound.sI sy m0)) A (trace m i j) →
        okZ sy m0 (zCfg sy m0 P.stops.toList).E A = true →
        FrameKeep.CleanK (zCfg sy m0 P.stops.toList).G (zCfg sy m0 P.stops.toList).S.store (trace m i j) ∧
          PushTimer.SideWL (PushTimer.sideP sy m0) (trace m i j) := by
      intro j hj hfj A hsA' hokZ
      have hokA : PushTimer.okS sy m0 (zCfg sy m0 P.stops.toList).E A = true := by
        simp only [okZ, PushCancel.okX, Bool.and_eq_true] at hokZ
        exact hokZ.1.1
      have W := hp j hj hfj
      have hpx : ∀ t, PipeWrites.wTarget (PipeWrites.opAt (trace m i j)) (trace m i j) = some t → t < 0x2000 → (t &&& 0x7FF).toNat ∉ PushTimer.pixI sy m0 := by
        intro t ht hlt
        obtain ⟨n1, p1, p2, p3, i1⟩ := PushTimer.okS_spec hsA' hokA (PushTimer.wTarget_ops ht)
        exact PushTimer.posW_plain W.1 hst n1 hsA'.halted p1 p2 p3 i1 ht hlt
      have hW := PushTimer.sideW_of_near h256 hsA' hokA W.2
      exact ⟨PushTimer.cleanS_of (hcl j) hW hpx, PushTimer.sideWL_of hW hpx⟩
    have hcov := PushPlatform.coverKY (C := zCfg sy m0 P.stops.toList) CollideKeep.cov_rkOff hp4 rfl rfl hatq hs2 hfq hclX hx' hcp
    -- a live state where the timer is at the push's value does not follow it
    have nf : ∀ j A, PushPlatform.LiveKY (zCfg sy m0 P.stops.toList) (CollideKeep.rkOff (zCfg sy m0 P.stops.toList).E) (FrameKeep.ctlI sy)
        (cutZ sy m0) (okZ sy m0 (zCfg sy m0 P.stops.toList).E) (PushTimer.sideP sy m0) sy.PlayerSubs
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
    -- a live state that does not follow the timer knows it to be the push's value, and is not at the push's entry
    have kt : ∀ j A, kq ≤ j → (trace m i j).frame = m.frame → PushPlatform.LiveKY (zCfg sy m0 P.stops.toList) (CollideKeep.rkOff (zCfg sy m0 P.stops.toList).E) (FrameKeep.ctlI sy)
        (cutZ sy m0) (okZ sy m0 (zCfg sy m0 P.stops.toList).E) (PushTimer.sideP sy m0) sy.PlayerSubs
        ((m.frame, (2 : UInt8)).1, (trace m i kq).ram.get! (SideBound.sI sy m0)) A (trace m i j) →
        (A.rk && !A.spent) = false → (trace m i j).ram.get! (SideBound.sI sy m0) = PushTimer.pushT sy m0 ∧
          (trace m i j).pc ≠ sy.ImpedePlayerMove := by
      intro j A hj hfj hA hn
      have hok := PushPlatform.ok_of_liveY hA (hx' j) (hcp j hj hfj)
      simp only [okZ, PushCancel.okX, PushCancel.okJ, Bool.and_eq_true] at hok
      obtain ⟨⟨_, hJ⟩, hR⟩ := hok
      rw [hn, Bool.false_or] at hJ
      simp only [PushTimer.eqAt, Bool.and_eq_true, beq_iff_eq] at hJ
      refine ⟨(PipeEntryRule.known_eq hJ.1 (hA.1.ram _ SideBound.sI_lt)).trans hJ.2, fun hpc => ?_⟩
      unfold pushNone at hR
      have hpc' : A.pc = sy.ImpedePlayerMove := by rw [← hA.1.pc]; exact hpc
      simp only [hpc', bne_self_eq_false, hn, Bool.false_or] at hR
      exact Bool.false_ne_true hR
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
          rcases (PushPlatform.live_stepKY CollideKeep.cov_rkOff hp4 rfl rfl hA (hclX (r + d) (by omega) h2 A hA.1) (hx' (r + d))
              (hcp (r + d) (by omega) h2)).2 with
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

/-- **What the frame does after the scroll handler's call `k` that can undo a push, without the platforms' routines** (round 45): the clamp runs (the first
case of `PushCancel.Undo`) -/
def UndoC (sy : Syms) (m0 : Machine) (M : Machine) (i : UInt8) (k : Nat) : Prop :=
  ∃ n, k ≤ n ∧ (trace M i n).frame = M.frame ∧ (trace M i n).pc = (ScreenClamp.places sy m0).entry

/-- **The frames that `Moves.stop` asks** (round 45): the clamp runs after `k`, and at `k` he is at least `256 − amt₁` px right of the screen's left edge
(the first case of `ClampPlace.UndoP`) -/
def UndoF (sy : Syms) (m0 : Machine) (M : Machine) (i : UInt8) (k : Nat) : Prop :=
  UndoC sy m0 M i k ∧
    ScrollRule.left16 (ScrollRule.places sy m0) (trace M i k) + 256 ≤
      EdgeStep.pixel16 sy (trace M i k) + ClampSide.amt (FrameModel.Rom.of m0) (ClampSide.places sy m0) 1

/-- `UndoC` with the place of `ClampPlace.far_frame` gives `UndoF` -/
theorem undoF_of {M : Machine} {i : UInt8} {k : Nat} (h : UndoC sy m0 M i k)
    (hfar : UndoC sy m0 M i k →
      ScrollRule.left16 (ScrollRule.places sy m0) (trace M i k) + 256 ≤
        EdgeStep.pixel16 sy (trace M i k) + ClampSide.amt (FrameModel.Rom.of m0) (ClampSide.places sy m0) 1) :
    UndoF sy m0 M i k := ⟨h, hfar h⟩

/-- `UndoF` gives round 44's `ClampPlace.UndoP` (its first case) -/
theorem undoP_of_F {M : Machine} {i : UInt8} {k : Nat} (h : UndoF sy m0 M i k) : ClampPlace.UndoP sy m0 M i k := Or.inl h

/-- **A frame that ends at the position of the scroll handler's call `k` with the side collision's timer at the push's value runs the clamp after `k`**
(round 45; round 44's `PushPlatform.cancel_frameP` with `UndoQ`), when no instruction from `k` on is at the entry of a platform's routine. The hypotheses are
those of `PushPlatform.cancel_frameP`, with the check `checkZ` of this file's walk in place of `PushPlatform.checkY`, and `PlatNo` from `k` on. -/
theorem cancel_frameZ (hc : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} (hX : PushCancel.checkX sy m0 v = true) (hZ : checkZ sy m0 v = true)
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
    (hpn : ∀ k n, n₀ ≤ k → k ≤ n → (trace m i k).pc = sy.PlayerSubs → (trace m i n).frame = m.frame → PlatNo sy (trace m i n))
    {k : Nat} (hk : n₀ ≤ k) (hpc : (trace m i k).pc = sy.PlayerSubs) (hb : ∀ j, n₀ < j → j < k → (trace m i j).pc ≠ sy.PlayerSubs)
    (hP : posP sy (frame m i) = posP sy (trace m i k)) (hsT : (frame m i).ram.get! (SideBound.sI sy m0) = PushTimer.pushT sy m0) :
    UndoC sy m0 m i k := by
  obtain ⟨hw0, hi, _, hsI, idle⟩ := PositionKeep.pCheck_parts hpk
  have hoff := (PositionWriters.wCheck_facts hw0).2.2
  obtain ⟨hti, htv, hne⟩ := checkZ_parts hZ
  have hclF : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_E (hcl n)
  -- the timer at the scroll handler's call is below the push's value (`SideBound.side_subs`)
  have hlt := SideBound.side_subs hc h1c hsc hpl hpt h0 hclF hx hv htc hs harr hf0 hfirst hk hpc hb
  obtain ⟨kq, hkq, hqq, _, hbq, HZ⟩ := none_after hc hZ hoff h0 hcl hx hv harr hf0 hfirst
  have hkk : k = kq := by
    rcases Nat.lt_trichotomy k kq with h | h | h
    · rcases Nat.eq_or_lt_of_le hk with e | e
      · subst e; rw [harr] at hpc; exact absurd hpc hne
      · exact absurd hpc (hbq k e h)
    · exact h
    · exact absurd hqq (hb kq hkq h)
  subst hkk
  refine Classical.byContradiction fun hnc0 => ?_
  have hnc : ∀ n, k ≤ n → (trace m i n).frame = m.frame → (trace m i n).pc ≠ (ScreenClamp.places sy m0).entry :=
    fun n h1 h2 h3 => hnc0 ⟨n, h1, h2, h3⟩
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
    have HZa := HZ (fun j hj hfj => hp k j hk hj hpc hfj) (fun j hj hfj => hpn k j hk hj hpc hfj) hlt
    have E := PushCancel.cancel_end hi hti idle hsI hoff time hbe hkb live F hpc (fun n h1 h2 => (hp k n hk h1 hpc (live n h1 h2)).1)
      (fun n h1 h2 hin hsn => hkeep n h1 (live n h1 h2) hin hsn) (fun n h1 h2 => hnc n h1 (live n h1 h2))
      (fun n₁ r n₂ h1 h2 h3 h4 _ _ h7 h8 => by
        -- from the return of the call that moved him the timer is at the push's value, and no instruction from there is at the push's entry
        have hr := HZa r (by omega) (live r (by omega) (by omega)) (by rw [← hti, h7, htv])
        exact (hr n₂ h3 (live n₂ (by omega) h4)).2 h8)
      hP
    rw [hsT] at E
    rw [← E] at hlt
    exact Nat.lt_irrefl _ hlt
  · rw [← he] at hsT
    rw [hsT] at hlt
    exact Nat.lt_irrefl _ hlt

end Frame

end Smbrta.PlatformOff
