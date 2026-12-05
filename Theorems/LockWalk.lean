import Theorems.AreaInv
import Theorems.ScrollRule

/-!
# The scroll lock from the scroll handler's call to the frame's end (round 47, 1-1-e-2-10-3-38)

The scroll lock (`ScrollRule.places.lockB`, the operand of the scroll handler's load) is stored by its address after the scroll handler at four places that a
walk of the frame meets: the flagpole's collision (an increment, followed on every path by a store to the routine byte, so a frame in control does not reach
it), the hole's check of the player's routine (a store of 1 when the high byte of his height is 2 or more: he is below the screen), the warp zone's object
(a store of 0) and the area parser's scroll-lock object (an exclusive or with 1).

This file walks the rest of the frame on the base of `AreaInv` (the area data's pointer known, the parser's four offsets even), with the scroll lock known 0
and bits 1 to 7 of the height's high byte known 0 at the scroll handler's call, and both bytes protected against stores through an index or a pointer
(`MissL`). On that base the area parser does not reach the scroll-lock object, and the hole's check does not store. `frame_lock`: such a frame ends with the
scroll lock 0 (and with `AreaInv.Inv`). `checkL` is the check on the ROM.

Round 48: used by the route. `SurfaceFrames.OnFrames.lockAt` proves the old field `OnFrames.lockAll` from it: the lock at the scroll handler's call is that of
the frame before (`SideTimer.keep_at`, `PlaceKeep.keep_place`, `OnFrames.nearLag`), and `MissL` and the high byte at most 1 at the call are asked by the fields
`OnFrames.areaW` and `OnFrames.hyQ`. Page: `1-1/e-2-10-3-38-LockWalk.md`.
-/

namespace Smbrta.LockWalk

open TaintRun
open PipeTransitionAll (go)
open AfterKeep (walkQ1)
open AreaCastle (CP)
open AreaInv

variable {sy : Syms}

/-- the scroll lock, as a RAM index: the operand of the scroll handler's load (`ScrollRule.places`) -/
def lockI (sy : Syms) (m0 : Machine) : Nat := (ScrollRule.places sy m0).lockB

/-- the high byte of the player's height, as a RAM index -/
def hyI (sy : Syms) : Nat := (sy.Player_Y_HighPos &&& 0x7FF).toNat

/-- the two bytes the walk protects besides those of `AreaInv.guardI` -/
def lkI (sy : Syms) (m0 : Machine) : List Nat := [lockI sy m0, hyI sy]

/-- **A store through an index or a pointer writes neither the scroll lock nor the high byte of his height** (one instruction) -/
def MissL (sy : Syms) (m0 : Machine) (m : Machine) : Prop := PushTimer.SideWL (lkI sy m0) m

/-- `MissL`, for a program -/
def missLB (sy : Syms) (m0 : Machine) (m : Machine) : Bool :=
  match PipeWrites.wTarget (PipeWrites.opAt m) m with
  | some t => !(decide (t < 0x2000) && (lkI sy m0).contains (t &&& 0x7FF).toNat)
  | none => true

theorem hy_fin : ∀ n : Fin 256, n.val.toUInt8 ≤ 1 → n.val.toUInt8 &&& 0xFE = 0 := by decide +kernel

/-- a byte at most 1 has the bits 1 to 7 clear -/
theorem hy_and_of_le {x : UInt8} (h : x ≤ 1) : x &&& 0xFE = 0 := by
  have k := hy_fin ⟨x.toNat, x.toNat_lt⟩
  simp only [UInt8.ofNat_toNat] at k
  exact k h

/-- **The walk's guard**: `AreaInv.guardI` with the two bytes protected -/
def guardL (sy : Syms) (m0 : Machine) (P : CP) : PipeWrites.Guard :=
  { guardI sy m0 P with prot := lkI sy m0 ++ (guardI sy m0 P).prot }

set_option maxRecDepth 100000 in
/-- `CleanK` of the walk's guard, from `CleanK` of `FrameKeep.guardE`, `SideAcross.MissB`, `AreaInv.MissA` and `MissL` -/
theorem cleanK_L {m0 : Machine} {P : CP} {q : UInt16} {m : Machine} (h : FrameKeep.CleanK (FrameKeep.guardE sy m0) q m) (hb : SideAcross.MissB sy m)
    (ha : MissA P m) (hl : MissL sy m0 m) : FrameKeep.CleanK (guardL sy m0 P) q m :=
  have hI := cleanK_I h hb ha
  ⟨fun t ht hq => SideAcross.plain_app (hI.store t ht hq) (hl t ht), hI.read, hI.jump, hI.time⟩

/-- the state where the walk starts: that of `AreaInv.startW`, with the scroll lock known 0 and bits 1 to 7 of the height's high byte known 0 -/
def startL (sy : Syms) (m0 : Machine) (P : CP) (B : AS) : AS :=
  ((startW sy P B).setK (lockI sy m0) (AB.known 0)).setK (hyI sy) ⟨0, 0xFE⟩

theorem sim_startL {m0 : Machine} {E : Env} {F : Nat × UInt8} {P : CP} {B : AS} {m : Machine} (hs : Sim E F (startW sy P B) m)
    (hl : m.ram.get! (lockI sy m0) = 0) (hy : m.ram.get! (hyI sy) &&& 0xFE = 0) : Sim E F (startL sy m0 P B) m := by
  unfold startL
  refine PipeEntryRule.sim_setK' (PipeEntryRule.sim_setK' hs ?_) ?_
  · show m.ram.get! (lockI sy m0) &&& 0xFF = 0 &&& 0xFF
    rw [hl]
  · show m.ram.get! (hyI sy) &&& 0xFE = 0 &&& 0xFE
    rw [hy]
    rfl

/-- **What the walk asks at the frame's end**: `AreaInv.finI`, and the scroll lock known 0 -/
def finL (sy : Syms) (m0 : Machine) (P : CP) (B : AS) : Bool := finI P B && CollideKeep.zeroAt (lockI sy m0) B

/-- **The split of the height's high byte**: at a load of it from the zero page, its bit 0 is split (with bits 1 to 7 known 0 it is then known) -/
def hySplit (sy : Syms) (E : Env) (A : AS) : List AS :=
  if SideRange.opA E A == 0xA5 && (E.prg.get! ((A.pc + 1) &&& E.mask).toNat).toNat == hyI sy then splitBit (hyI sy) 1 A else [A]

/-- **The split of the walk**: that of `AreaInv.spI`, then `hySplit` -/
def spL (sy : Syms) (m0 : Machine) (P : CP) (E : Env) (A : AS) : List AS := (spI sy m0 P E A).flatMap (hySplit sy E)

theorem cov_hySplit {E : Env} {F : Nat × UInt8} : Cov E F (hySplit sy E) := by
  intro A m hs
  unfold hySplit
  split
  · exact cov_bit (PipeTransitionAll.mask_lt _) (by simp [bitList]) A m hs
  · exact ⟨A, by simp, hs, rfl⟩

/-- the split covers each machine that meets `MissA` and `StairIn` -/
theorem cov_spL {m0 : Machine} {P : CP} {E : Env} {F : Nat × UInt8} (hb : ∀ d ∈ offs P, d < 2048) (hc : P.aol + 2 < 2048) :
    SideAcross.CovH E F (fun m => MissA P m ∧ StairIn sy m0 m) (spL sy m0 P E) := by
  intro A m hH hs
  obtain ⟨B, hB, hsB, hk⟩ := cov_spI (m0 := m0) hb hc A m hH hs
  obtain ⟨C, hC, hsC, hk'⟩ := cov_hySplit (sy := sy) B m hsB
  exact ⟨C, List.mem_flatMap.2 ⟨B, hB, hC⟩, hsC, hk'.trans hk⟩

/-! ## The walk's table and the check -/

/-- the search from the states at the scroll handler's call `starts` (no part of the proof) -/
def searchL (sy : Syms) (m0 : Machine) (P : CP) (starts : List AS) : PrevKeep.PS :=
  let S := FrameKeep.spotOf sy m0
  let G := guardL sy m0 P
  let E := PipeEntryRule.envOf m0
  let key := AreaCastle.keyC sy P S G
  let X := starts.foldl (SideRange.routeB S G (AreaCastle.fbOf P) key) {}
  (SideAcross.searchI S G E key (aRows E).toArray (spL sy m0 P E) (AreaCastle.okC sy) (FrameKeep.ctlI sy) (AreaCastle.fbOf P) (AreaCastle.fbOf P) []
    SideRange.wLim 1000000000 { P := { X } }).1.P

/-- **The walk's table**, from the states at the scroll handler's call `starts` -/
def cfgL (sy : Syms) (m0 : Machine) (P : CP) (starts : List AS) : SideRange.CfgR :=
  let S := FrameKeep.spotOf sy m0
  let G := guardL sy m0 P
  let E := PipeEntryRule.envOf m0
  let key := AreaCastle.keyC sy P S G
  let q := FrameKeep.tableOfKW key (searchL sy m0 P starts).X
  { E, ops := (aRows E).toArray, S, G, t := q.1, kl := q.1.map PipeWrites.knownOf, idx := q.2.1, cut := q.2.2, key, W := SideRange.wLim,
    sp := spL sy m0 P E, ok := AreaCastle.okC sy }

/-- what the first walk asks at the scroll handler's call: the walk of this file succeeds, with `finL` at the frame's end -/
def atL (sy : Syms) (m0 : Machine) (P : CP) (C : SideRange.CfgR) (B : AS) : Bool :=
  AreaCastle.walkC C (AreaCastle.fbOf P) (FrameKeep.ctlI sy) (finL sy m0 P) FrameKeep.fuelK (startL sy m0 P B)

/-- the walk of the pause bit up to the cut, then the first walk to the scroll handler's call, then the walk of this file -/
def cfgPL (sy : Syms) (m0 : Machine) (v : UInt8) (q : CtrlKeep.Table) (C1 : FrameKeep.CfgK) (P : CP) (C : SideRange.CfgR) : CtrlKeep.CfgR :=
  { CtrlKeep.cfgPz sy m0 q with
    after := fun B => walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atL sy m0 P C) FrameKeep.fuelK (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B) }

/-- **The check on the ROM of the walk**: the walk of the pause bit up to the cut, from there the first walk of `AfterKeep` to the scroll handler's call, from
there the walk of this file to the frame's end -/
def checkL (sy : Syms) (m0 : Machine) (v : UInt8) (P : CP) : Bool :=
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  let P1 := AfterKeep.q1Search sy m0 v cuts
  let C1 := AfterKeep.q1Cfg sy m0 v P1
  let C := cfgL sy m0 P (P1.stops.toList.map (startL sy m0 P))
  decide (lockI sy m0 < 2048) && (AreaCastle.fbOf P).all (fun i => decide (i < 2048)) && (bytes P).all (fun i => decide (i < 2048)) &&
    CtrlKeep.ctrlCheck1 (cfgPL sy m0 v q C1 P C) && C1.t.all (walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atL sy m0 P C) FrameKeep.fuelK) &&
    AreaCastle.tableOKC C (AreaCastle.fbOf P) (FrameKeep.ctlI sy) (finL sy m0 P) FrameKeep.fuelK

/-- (a program, no part of the proof) the frame of `M` with the input `i`, one instruction at a time: whether it comes to the player's routine, whether from
the first scroll handler's call after that on an instruction breaks `MissL`, and whether at a scroll handler's call after the arrival the high byte of his
height is more than 1, and (round 48, measured for the place byte) whether the injury timer is not 0 there -/
def lockScan (sy : Syms) (m0 : Machine) (M : Machine) (i : UInt8) : Bool × Bool × Bool × Bool := Id.run do
  let t := M.frame + 1
  let mut c : Machine := { M with pad := smbToPad i }
  let mut n := 0
  let mut arr := false
  let mut atQ := false
  let mut missBad := false
  let mut hyBad := false
  let mut injBad := false
  while n < fuelPerFrame && !(decide (c.frame ≥ t) || c.halted) do
    if !arr && c.pc == sy.PlayerCtrlRoutine then arr := true
    if arr && c.pc == sy.PlayerSubs then
      atQ := true
      if decide (1 < peek c sy.Player_Y_HighPos) then hyBad := true
      if peek c sy.InjuryTimer != 0 then injBad := true
    if atQ && !missLB sy m0 c then missBad := true
    c := (PipeTransitionAll.go step c).2
    n := n + 1
  return (arr, missBad, hyBad, injBad)

section Frame
open PipeEntryRule (trace)
open PipeTransition (frame)

variable {m0 : Machine}

/-- **One frame in control that comes to the player's routine ends with the scroll lock 0** (and with `AreaInv.Inv`), when at the scroll handler's call
the scroll lock is 0 and he is not below the screen (the high byte of his height is 0 or 1). The other premises are those of `AreaInv.frame_inv`, and from the
scroll handler's call on the instructions meet `MissL` too. `hr`, `ha`, `hl` are the checks on the ROM. -/
theorem frame_lock {v : UInt8} {P : CP} (hr : check sy m0 v P = true) (ha : SideAcross.check sy m0 v = true) (hl : checkL sy m0 v P = true)
    {m : Machine} {i : UInt8}
    (h0 : FrameKeep.StartK sy m0 m) (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) (hc : CtrlKeep.ctrlCheck sy m0 = true) (hv : CtrlKeep.AreaOK sy v m)
    (hF : SideAcross.FactsAt sy m i) (hsp : peek m sy.JumpspringAnimCtrl = 0) (hI : Inv P m) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine)
    (hA : ∀ k n, n₀ ≤ k → k ≤ n → (trace m i k).pc = sy.PlayerSubs → (trace m i n).frame = m.frame → MissA P (trace m i n))
    (hL : ∀ k n, n₀ ≤ k → k ≤ n → (trace m i k).pc = sy.PlayerSubs → (trace m i n).frame = m.frame → MissL sy m0 (trace m i n))
    (hq : ∀ k, n₀ < k → (trace m i k).pc = sy.PlayerSubs → (∀ j, n₀ < j → j < k → (trace m i j).pc ≠ sy.PlayerSubs) →
      (trace m i k).ram.get! (lockI sy m0) = 0 ∧ (trace m i k).ram.get! (hyI sy) &&& 0xFE = 0)
    (hS : ∀ n, (trace m i n).frame = m.frame → StairIn sy m0 (trace m i n)) :
    (frame m i).ram.get! (lockI sy m0) = 0 ∧ Inv P (frame m i) := by
  obtain ⟨_, hFc⟩ := check_parts hr
  obtain ⟨_, hka⟩ := SideAcross.check_parts ha
  simp only [checkL, Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨hlk, hlf⟩, hlb⟩, hp1⟩, hp2⟩, hp3⟩ := hl
  have hlk' : lockI sy m0 < 2048 := of_decide_eq_true hlk
  have hfb := AreaCastle.fb_lt hlf
  have hbl : ∀ d ∈ bytes P, d < 2048 := by
    intro d hd
    have := List.all_eq_true.1 hlb d hd
    simpa using this
  have hob : ∀ d ∈ offs P, d < 2048 := fun d hd => hbl d (List.mem_append_right _ hd)
  have hcc : P.aol + 2 < 2048 := hfb _ (by simp [AreaCastle.fbOf])
  have hclF : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_E (hcl n)
  have hclK : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_F (hclF n)
  have hx' : ∀ j, FrameKeep.storesTo (FrameKeep.ctlI sy) (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false := hx
  generalize CtrlKeep.cutTable sy m0 true = q at hp1 hp2 hp3
  generalize CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q) = cuts at hp1 hp2 hp3
  generalize AfterKeep.q1Search sy m0 v cuts = P1 at hp1 hp2 hp3
  rcases CtrlKeep.cut_or_end2 (C := cfgPL sy m0 v q (AfterKeep.q1Cfg sy m0 v P1) P (cfgL sy m0 P (P1.stops.toList.map (startL sy m0 P))))
      hp1 rfl rfl rfl (CtrlKeep.cfg_start q _ true h0) hclK with ⟨k₀, a1, a2, _, a4, a5, B, _, hB2, hs⟩ | ⟨hno, _⟩
  · have hk0 : k₀ = n₀ := by
      rcases Nat.lt_trichotomy k₀ n₀ with h | h | h
      · exact absurd a1 (hfirst k₀ h)
      · exact h
      · exact absurd harr (a4 n₀ h)
    subst hk0
    have hV := EdgeStep.watched_at hc h0 hclK hv a1 a2 a4
    have hsA := CtrlKeep.sim_toA (W := CtrlKeep.watchA sy m0 v) hs (CtrlKeep.watchA_lt v) hV
    have hw : walkQ1 (AfterKeep.q1Cfg sy m0 v P1) (FrameKeep.ctlI sy) sy.PlayerSubs (atL sy m0 P (cfgL sy m0 P (P1.stops.toList.map (startL sy m0 P))))
        FrameKeep.fuelK (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B) = true := hB2
    obtain ⟨kq, hkq, hqq, hfq, hdq, hbq, Bq, hatq, hsq⟩ :=
      AfterKeep.q1_run (C := AfterKeep.q1Cfg sy m0 v P1) hp2 rfl rfl (by show 2 ≤ (2 : UInt8).toNat; decide) hw hsA a2 a5 hclF hx'
    -- the six bytes of `Inv` at the scroll handler's call are those of the frame's start
    have hspn : peek (trace m i k₀) sy.JumpspringAnimCtrl = 0 :=
      ((CtrlKeep.ctrl_keep hc h0 hclK a1 a2 a4).keep sy.JumpspringAnimCtrl (by simp [CtrlKeep.keepA])).trans hsp
    have e1 := keep_cutI hFc h0 hclK a1 a2 a4
    have e2 := keep_subsI hc hFc h0 hclF hx hv a1 a2 a4 hspn (Nat.le_of_lt hkq) hqq hbq
    have hIq : Inv P (trace m i kq) := inv_of_eq hI (fun d hd => (e2 d hd).trans (e1 d hd))
    -- the two bytes of `SideAcross.InvB` there
    have f1 := SideAcross.keep_cutA hka h0 hclK a1 a2 a4
    have f2 := SideAcross.keep_subsA hc hka h0 hclF hx hv a1 a2 a4 (Nat.le_of_lt hkq) hqq hbq
    have hIB : SideAcross.InvB sy (trace m i kq) := by
      unfold SideAcross.InvB
      rw [f2 (SideAcross.bcpI sy) (by simp), f2 (SideAcross.sdoI sy) (by simp), f1 (SideAcross.bcpI sy) (by simp), f1 (SideAcross.sdoI sy) (by simp)]
      exact hF.1
    -- the scroll lock and the high byte there
    obtain ⟨hq1, hq2⟩ := hq kq hkq hqq hbq
    have hsS := sim_startL (m0 := m0) (sim_setI (P := P) (SideAcross.sim_setB hsq hIB) hIq) hq1 hq2
    have hw1 : AreaCastle.walkC (cfgL sy m0 P (P1.stops.toList.map (startL sy m0 P))) (AreaCastle.fbOf P) (FrameKeep.ctlI sy) (finL sy m0 P) FrameKeep.fuelK
        (startL sy m0 P Bq) = true := hatq
    obtain ⟨_, Bf, hfin, hsf⟩ := AreaCastle.okC_all (C := cfgL sy m0 P (P1.stops.toList.map (startL sy m0 P))) (H := fun m => MissA P m ∧ StairIn sy m0 m)
      hfb (cov_spL (m0 := m0) hob hcc) hp3 rfl rfl hw1 hsS hfq hdq
      (fun j hj hfj => cleanK_L (hcl j) (hF.2 j hfj) (hA kq j (Nat.le_of_lt hkq) hj hqq hfj) (hL kq j (Nat.le_of_lt hkq) hj hqq hfj))
      (fun j hj hfj => ⟨hA kq j (Nat.le_of_lt hkq) hj hqq hfj, hS j hfj⟩) hx'
    simp only [finL, Bool.and_eq_true, CollideKeep.zeroAt, beq_iff_eq] at hfin
    obtain ⟨hfI, hk, hz⟩ := hfin
    refine ⟨?_, inv_of_fin hbl hsf hfI⟩
    rw [PipeEntryRule.known_eq hk (hsf.ram _ hlk')]
    exact hz
  · exact absurd harr (hno n₀ hf0)

end Frame

end Smbrta.LockWalk
