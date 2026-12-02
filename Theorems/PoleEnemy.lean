import Theorems.PoleSaved

/-!
# Above ground: the block objects' saved bytes at the enemies' stores, with the player's number known

Round 45 (`PoleUpdRun`) asked `PoleUpd.KeepA` of every instruction of the frames up to the touch, up to each frame's first store of the routine, the mode or the
task by its address (the field `PoleJoin.Run.keepA`): a store through an absolute address and an index that `PoleKeepFar.farStore` does not settle and that is not
one of the head's two saves writes no saved row or low byte of the block objects. The walk of `PoleUpd` settled none of those stores: it does not know the index.

Here is a second walk of the whole frame, the walk of `PoleUpd` with four more things:
* the player's number (`PoleTileKeep.curI`) is known to be 0 at the frame's start (`InvC`) and protected in the guard (`guardC`: no store through an index or a
  pointer writes it, the field `keepB` through `PoleTileKeep.KeepB`). So the score's digits (`AddToScore`, which reads the player's number) are written at known
  places, and the enemies' slot (`ObjectOffset`) is not lost there;
* inside the enemies' loop (`ProcELoop`: at its instructions, or with one of its two return addresses on the stack, `inLoop`) the table's key also holds what
  the state knows of `X` and of `ObjectOffset` (`keyA`): the six passes of the loop are not joined;
* at four instructions where the enemies' code takes an enemy slot from the RAM (the other platform of a balance platform, `CheckBalPlatform`; Bowser's other
  half, two places in `CopyFToR`; a vine's object, `KillVine`), the register that holds the slot is split into its values below 6 (`spA`). That the slot is
  below 6 is the one-state condition `SlotsOK`, a new field (`PoleJoin.Run.slots`);
* at each store through an index or a pointer but the head's two saves, the walk asks `PoleNear.missT` of each saved byte, but at the parser's store of a
  column and at the stores of `resAt` (`okA`): the stores into the two screen buffers (their base from 8 bytes before the first buffer's offset byte up to 128
  bytes after it) and the vine's store of its object (`NextVO`, base `VineObjOffset`).

So on a frame that starts with `PoleOffset.InvS` and `InvC`, `InvU` is kept by every instruction that meets `KeepV2`: `KeepA` asked only at the stores of `resAt`,
and at the parser's store no store to a saved byte (`invU_frameA`). The field `keepA` is asked only at the stores of `resAt` on such frames (`AskA`).

What the walk does not know at the stores left: the index of a screen buffer's store is the buffer's offset, a byte that lives across frames; the index of the
vine's store is the vine's count, `VineFlagOffset`.

The search that makes the table is no part of the proof (`searchA`); the check is `aCheck`. There is no game data in this file: the places are symbols and
operands read from the code. Page: `1-1/f-6-17-30-PoleEnemy.md`.
-/

namespace Smbrta.PoleEnemy

open TaintRun (AS Env Sim AB aRows AM Cov)
open PipeTransitionAll (go)
open PipeEntryRule (trace nxt)
open PipeWrites (Guard FrameStart wTarget opAt knownOf)
open FrameKeep (CleanK storesTo)
open PoleBcol (NoW)
open PoleUpd (UP upOf uI saves InvU inRs setOf allIn inU)

variable {sy : Syms}

/-! ## The player's number, the guard, the frame's start -/

/-- the player's number, as a RAM index (`PoleTileKeep.curI`) -/
def cI (sy : Syms) (m0 : Machine) : Nat := PoleTileKeep.curI sy m0

/-- **The frame's start that the walk needs besides `PoleOffset.InvS`** (one state): the player's number is 0 -/
def InvC (sy : Syms) (m0 : Machine) (m : Machine) : Prop := m.ram.get! (cI sy m0) = 0

/-- the walk's guard: that of `PoleUpd` (`PoleOffset.guardO`) with the player's number protected -/
def guardC (sy : Syms) (m0 : Machine) : Guard := { PoleOffset.guardO sy m0 with prot := [cI sy m0] ++ (PoleOffset.guardO sy m0).prot }

/-- the state of a frame's start: that of `PoleUpd` with the player's number known to be 0 -/
def startC (sy : Syms) (m0 : Machine) (late : Bool) : AS := (PoleOffset.startO sy m0 late).setK (cI sy m0) ⟨0, 0xFF⟩

/-- `CleanK` of the walk's guard, from `CleanK` of `FrameKeep.guardE` and `PoleTileKeep.KeepB` -/
theorem cleanK_C {m0 : Machine} {q : UInt16} {m : Machine} (h : CleanK (FrameKeep.guardE sy m0) q m) (hb : PoleTileKeep.KeepB sy m0 m) :
    CleanK (guardC sy m0) q m :=
  PoleTileKeep.cleanK_add (PoleOffset.cleanK_O h (PoleOffset.noW_of_keepB hb)) fun t ht hlt hm =>
    hb t ht hlt (by simp only [List.mem_singleton] at hm; rw [hm]; simp [PoleTileKeep.bI, cI])

/-- **The state of a frame's start covers the machine**, with `InvS` and `InvC` -/
theorem sim_startC {m0 : Machine} {m : Machine} (h : FrameKeep.StartK sy m0 m) (hS : PoleOffset.InvS sy m0 m) (hC : InvC sy m0 m) :
    ∃ b : Bool, Sim (PipeEntryRule.envOf m0) (m.frame, 2) (startC sy m0 b) m := by
  obtain ⟨b, hs⟩ := PoleOffset.sim_startO h hS
  refine ⟨b, PipeEntryRule.sim_setK' hs ?_⟩
  show m.ram.get! (cI sy m0) &&& 0xFF = 0 &&& 0xFF
  rw [hC]

/-! ## The enemies' slots kept in the RAM -/

/-- the four instructions where the enemies' code takes an enemy slot from the RAM -/
structure SlotP where
  /-- `CheckBalPlatform`'s `TAY`: `A` is the other balance platform's slot -/
  bal : UInt16
  /-- `CopyFToR`'s first `STA abs,Y`: `Y` is the slot of Bowser's other half -/
  dupY : UInt16
  /-- `CopyFToR`'s first `STX zp`: `X` is that slot -/
  dupX : UInt16
  /-- `KillVine`'s `JSR`: `X` is the slot of the vine's object -/
  vine : UInt16
  deriving Inhabited

def slotOf (sy : Syms) (m0 : Machine) : SlotP :=
  { bal := sy.CheckBalPlatform, dupY := PipeEntryRule.findOp m0 sy.CopyFToR 0x99 16, dupX := PipeEntryRule.findOp m0 sy.CopyFToR 0x86 64,
    vine := PipeEntryRule.findOp m0 sy.KillVine 0x20 8 }

/-- **The enemies' slots kept in the RAM are slots** (one state; a new field, `PoleJoin.Run.slots`): at each of the four instructions the register that holds the
slot is below 6 -/
def SlotsOK (sy : Syms) (m0 : Machine) (m : Machine) : Prop :=
  (m.pc = (slotOf sy m0).bal → m.a.toNat < 6) ∧ (m.pc = (slotOf sy m0).dupY → m.y.toNat < 6) ∧ (m.pc = (slotOf sy m0).dupX → m.x.toNat < 6) ∧
    (m.pc = (slotOf sy m0).vine → m.x.toNat < 6)

/-- `SlotsOK`, for a program -/
def slotsB (sy : Syms) (m0 : Machine) (m : Machine) : Bool :=
  (m.pc != (slotOf sy m0).bal || decide (m.a.toNat < 6)) && (m.pc != (slotOf sy m0).dupY || decide (m.y.toNat < 6)) &&
    (m.pc != (slotOf sy m0).dupX || decide (m.x.toNat < 6)) && (m.pc != (slotOf sy m0).vine || decide (m.x.toNat < 6))

theorem slots_of_B {m0 m : Machine} (h : slotsB sy m0 m = true) : SlotsOK sy m0 m := by
  simp only [slotsB, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · rcases h1 with h1 | h1
    · exact absurd hp h1
    · exact h1
  · rcases h2 with h2 | h2
    · exact absurd hp h2
    · exact h2
  · rcases h3 with h3 | h3
    · exact absurd hp h3
    · exact h3
  · rcases h4 with h4 | h4
    · exact absurd hp h4
    · exact h4

/-! ## The places where `KeepA` stays asked -/

/-- **The stores where `KeepA` stays asked**, for a program: a store through an absolute address and an index (`PushTimer.absWOps`) whose base is in the two
screen buffers (from 8 bytes before the first buffer's offset byte up to 128 bytes after it) or is the vine's table of objects (`VineObjOffset`) -/
def resAt (sy : Syms) (prg : ByteArray) (mask pc : UInt16) : Bool :=
  PushTimer.absWOps.contains (prg.get! (pc &&& mask).toNat) &&
    ((decide (sy.VRAM_Buffer1_Offset - 8 ≤ PositionKeep.operandAt prg mask pc) && decide (PositionKeep.operandAt prg mask pc < sy.VRAM_Buffer1_Offset + 128)) ||
      PositionKeep.operandAt prg mask pc == sy.VineObjOffset)

/-- **`KeepA` asked only at the stores of `resAt`** (not proved: a part of the field `keepA`) -/
def KeepA2 (sy : Syms) (m0 : Machine) (m : Machine) : Prop :=
  PoleKeepFar.farStore (uI (upOf sy m0)) m = false → m.pc ∉ saves (upOf sy m0) → resAt sy m.prg m.prgMask m.pc = true →
    ∀ t, wTarget (opAt m) m = some t → t < 0x2000 → (t &&& 0x7FF).toNat ∉ uI (upOf sy m0)

/-- `KeepA` gives `KeepA2` -/
theorem keepA2_of_A {m0 m : Machine} (h : PoleUpd.KeepA sy m0 m) : KeepA2 sy m0 m := fun hf hs hr =>
  h hf hs (by simp only [resAt, Bool.and_eq_true] at hr; exact hr.1)

/-- the stores at which the walk does not test the saved bytes: those of `resAt` and the area parser's store of a column -/
def resV2 (sy : Syms) (U : UP) (prg : ByteArray) (mask pc : UInt16) : Bool := pc == U.H.near.store || resAt sy prg mask pc

/-- **What is asked of one instruction for the saved bytes in this walk**: `KeepA2` and, at the parser's store, no store to a saved byte -/
def KeepV2 (sy : Syms) (m0 : Machine) (m : Machine) : Prop :=
  PoleKeepFar.farStore (uI (upOf sy m0)) m = false → m.pc ∉ saves (upOf sy m0) → resV2 sy (upOf sy m0) m.prg m.prgMask m.pc = true →
    ∀ t, wTarget (opAt m) m = some t → t < 0x2000 → (t &&& 0x7FF).toNat ∉ uI (upOf sy m0)

/-- **`KeepV2` from `KeepA2`** and, at the parser's store of a column, no store through an index or a pointer to a saved byte -/
theorem keepV2_of_A2 {m0 m : Machine} (h : KeepA2 sy m0 m) (hp : m.pc = (upOf sy m0).H.near.store → ∀ i ∈ uI (upOf sy m0), NoW i m) : KeepV2 sy m0 m := by
  intro hf hs hr t ht hlt hm
  simp only [resV2, Bool.or_eq_true, beq_iff_eq] at hr
  rcases hr with hr | hr
  · exact hp hr _ hm t ht hlt rfl
  · exact h hf hs hr t ht hlt hm

/-! ## The walk -/

/-- inside the enemies' loop (`ProcELoop`): at its instructions, or with one of the loop's two return addresses within the 48 bytes of the stack above the
pointer (no part of the proof's meaning: only the table's key uses it) -/
def inLoop (sy : Syms) (A : AS) : Bool :=
  let lp := sy.ProcELoop
  let r1 := lp + 4
  let r2 := lp + 7
  (decide (lp ≤ A.pc) && decide (A.pc ≤ lp + 11)) ||
    (List.range (Nat.min 48 (255 - A.s.toNat))).any fun j =>
      let i := 0x100 + A.s.toNat + 1 + j
      let lo := A.getK i
      let hi := A.getK (i + 1)
      decide (i + 1 < 0x200) && lo.isK && hi.isK && ((lo.v == r1.toUInt8 && hi.v == (r1 >>> 8).toUInt8) || (lo.v == r2.toUInt8 && hi.v == (r2 >>> 8).toUInt8))

/-- **The table's key**: that of `PoleUpd` (`PoleHead.keyH`, with the shuffler's place `se` and the places `H`), and inside the enemies' loop also what the
state knows of `X` and of `ObjectOffset` -/
def keyA (sy : Syms) (se : UInt16) (H : PoleHead.HP) (S : FrameKeep.Spot) (G : Guard) (A : AS) : Nat :=
  let k0 := PoleHead.keyH sy se H PoleHead.szH S G A
  if inLoop sy A then ((k0 * 65536 + SideLoop.numB (A.getK (sy.ObjectOffset &&& 0x7FF).toNat)) * 65536 + SideLoop.numB A.x) * 2 + 1 else k0 * 2

/-- **The split**: at the four instructions of `SlotP`, the register that holds the slot into its values below 6 (by `SlotsOK`); elsewhere `PoleUpd.spU` -/
def spA (sy : Syms) (P : SlotP) (U : UP) (E : Env) (A : AS) : List AS :=
  if A.pc == P.bal then (SideRange.valsIn A.a 0 5).map fun v => { A with a := AB.known v }
  else if A.pc == P.dupY then (SideRange.valsIn A.y 0 5).map fun v => { A with y := AB.known v }
  else if A.pc == P.dupX || A.pc == P.vine then (SideRange.valsIn A.x 0 5).map fun v => { A with x := AB.known v }
  else PoleUpd.spU sy U E A

/-- **What the walk asks at a state**: as `PoleUpd.okW`, with the places of `resV2` in place of those of `PoleUpd.resV` -/
def okA (sy : Syms) (S : FrameKeep.Spot) (G : Guard) (E : Env) (ops : Array (AM Unit)) (U : UP) (A : AS) : Bool :=
  StepWrites.keepOK E (inU U) A ||
    (!A.nmi && decide (0x8000 ≤ A.pc) && PushTimer.wOps.contains (SideRange.opA E A) && !(saves U).contains A.pc &&
      (resV2 sy U E.prg E.mask A.pc || (uI U).all fun i => PoleNear.missT i E A)) ||
    (!TaintRun.isRkDec E A.pc (LagFrames.opOf E A) && decide (SideRange.nUnk A.x ≤ 2) && (SideRange.valsIn A.x 0 255).all fun v =>
      (FrameKeep.kstep S G E ops { A with x := AB.known v }).all fun r => match r with
        | none => false
        | some B => (uI U).all fun i => decide (i < 2048) &&
            (StepWrites.keepOK E (fun j => j == i) { A with x := AB.known v } || allIn (setOf U i) (B.getK i)))

/-! ## The search and the table: no part of the proof -/

/-- the search of the whole frame from the two states of a frame's start (`startC`), with the split `spA`, the key `keyA` and the test `ok` (no part of the
proof) -/
def searchA (sy : Syms) (m0 : Machine) (ok : AS → Bool) (cap : Nat) : SideAcross.St × Bool :=
  let S := FrameKeep.spotOf sy m0
  let G := guardC sy m0
  let E := PipeEntryRule.envOf m0
  let U := upOf sy m0
  let key := keyA sy (PoleNear.shufE sy m0) U.H S G
  let keep := SideRange.zKeep ++ [U.H.psI, U.H.csI]
  let X := [startC sy m0 false, startC sy m0 true].foldl (SideRange.routeB S G keep key) {}
  SideAcross.searchI S G E key (aRows E).toArray (spA sy (slotOf sy m0) U E) ok (FrameKeep.ctlI sy) keep SideRange.zKeep [(PoleOffset.sI sy m0, 0xFE), (cI sy m0, 0xFF)]
    SideRange.wLim cap { P := { X } }

/-- **The walk's table** -/
def cfgA (sy : Syms) (m0 : Machine) : SideRange.CfgR :=
  let S := FrameKeep.spotOf sy m0
  let G := guardC sy m0
  let E := PipeEntryRule.envOf m0
  let U := upOf sy m0
  let key := keyA sy (PoleNear.shufE sy m0) U.H S G
  let ok := okA sy S G E (aRows E).toArray U
  let q := FrameKeep.tableOfKW key (searchA sy m0 ok 1000000000).1.P.X
  { E, ops := (aRows E).toArray, S, G, t := q.1, kl := q.1.map knownOf, idx := q.2.1, cut := q.2.2, key, W := SideRange.wLim,
    sp := spA sy (slotOf sy m0) U E, ok }

/-- **The check on the ROM**: the walk up to the first store of the routine, the mode or the task by its address (`SideAcross.walkP` with the cut of
`FrameKeep`) from every piece of every state of the table and from the two states of a frame's start -/
def aCheck (sy : Syms) (m0 : Machine) : Bool :=
  let C := cfgA sy m0
  ((uI (upOf sy m0)).all fun i => decide (512 ≤ i)) &&
  SideAcross.tableOKP C (FrameKeep.ctlI sy) FrameKeep.fuelK && SideAcross.walkP C (FrameKeep.ctlI sy) FrameKeep.fuelK (startC sy m0 false) &&
    SideAcross.walkP C (FrameKeep.ctlI sy) FrameKeep.fuelK (startC sy m0 true)

/-- the search's failures and the table's size, for a program (no part of the proof) -/
def aFails (sy : Syms) (m0 : Machine) : Nat × List (Nat × Nat) × Nat :=
  let E := PipeEntryRule.envOf m0
  let R := (searchA sy m0 (okA sy (FrameKeep.spotOf sy m0) (guardC sy m0) E (aRows E).toArray (upOf sy m0)) 1000000000).1.P
  (R.X.fails, R.X.failPcs.toList, R.X.done.size)

/-! ## The split and the test on the machines -/

/-- **The split covers every machine that meets `SlotsOK`** -/
theorem cov_spA {m0 : Machine} {E : Env} {F : Nat × UInt8} : SideAcross.CovH E F (SlotsOK sy m0) (spA sy (slotOf sy m0) (upOf sy m0) E) := by
  intro A m hH hs
  unfold spA
  split
  · rename_i hc
    have hp : m.pc = (slotOf sy m0).bal := by rw [hs.pc]; exact beq_iff_eq.1 hc
    exact ⟨{ A with a := AB.known m.a }, List.mem_map.2 ⟨m.a, SideRange.mem_valsIn hs.a (Nat.zero_le _) (by have := hH.1 hp; omega), rfl⟩,
      { hs with a := TaintRun.mem_known_self _ }, rfl⟩
  split
  · rename_i hc
    have hp : m.pc = (slotOf sy m0).dupY := by rw [hs.pc]; exact beq_iff_eq.1 hc
    exact ⟨{ A with y := AB.known m.y }, List.mem_map.2 ⟨m.y, SideRange.mem_valsIn hs.y (Nat.zero_le _) (by have := hH.2.1 hp; omega), rfl⟩,
      { hs with y := TaintRun.mem_known_self _ }, rfl⟩
  split
  · rename_i hc
    have hx : m.x.toNat < 6 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with hc | hc
      · exact hH.2.2.1 (by rw [hs.pc]; exact hc)
      · exact hH.2.2.2 (by rw [hs.pc]; exact hc)
    exact ⟨{ A with x := AB.known m.x }, List.mem_map.2 ⟨m.x, SideRange.mem_valsIn hs.x (Nat.zero_le _) (by omega), rfl⟩,
      { hs with x := TaintRun.mem_known_self _ }, rfl⟩
  · exact PoleUpd.cov_spU sy (upOf sy m0) (show (PoleHead.hpOf sy m0).yI < 2048 from PipeTransitionAll.mask_lt _)
      (show (PoleHead.hpOf sy m0).rowI < 2048 from Nat.lt_of_lt_of_le (UInt8.toNat_lt _) (by decide)) A m hs

/-- **One step keeps `InvU`**, at a state where `okA` holds, if the instruction meets `KeepV2` (as `PoleUpd.okW_spec`) -/
theorem okA_spec {S : FrameKeep.Spot} {G : Guard} {E : Env} {F : Nat × UInt8} {ops : Array (AM Unit)} (hops : ops = (aRows E).toArray) {m0 : Machine}
    {A : AS} {m : Machine} (hs : Sim E F A m) (hc : CleanK G S.store m) (h : okA sy S G E ops (upOf sy m0) A = true)
    (hu : (uI (upOf sy m0)).all (fun i => decide (512 ≤ i)) = true)
    (hK : KeepV2 sy m0 m) (hI : ∀ i ∈ uI (upOf sy m0), inRs (setOf (upOf sy m0) i) (m.ram.get! i).toNat = true) :
    ∀ i ∈ uI (upOf sy m0), inRs (setOf (upOf sy m0) i) ((go step m).2.ram.get! i).toNat = true := by
  intro i hi
  have h512 : 512 ≤ i := by have := List.all_eq_true.1 hu i hi; simpa using this
  unfold okA at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · rw [StepWrites.keep_step hs h i (by unfold inU; exact List.contains_iff_mem.2 hi)]
    exact hI i hi
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hn, hp⟩, hw⟩, hsv⟩, hrm⟩ := h
    have hpm : 0x8000 ≤ m.pc := by rw [hs.pc]; exact hp
    have hop : SideRange.opA E A = opAt m := by unfold PipeWrites.opAt SideRange.opA; rw [hs.prg, hs.mask, hs.pc]
    rw [hop] at hw
    obtain ⟨t, ht⟩ := PoleUpd.wTarget_some hw
    have hkeep : i ∉ StepWrites.stepLocs m := by
      cases hf : PoleKeepFar.farStore (uI (upOf sy m0)) m with
      | true => exact PoleKeepFar.far_locs hf (fun j hj => by have := List.all_eq_true.1 hu j hj; simpa using this) i hi
      | false =>
        intro hloc
        rcases PoleUpd.locs_of_target hpm ht i hloc with h1 | h1
        · omega
        · have hsv' : m.pc ∉ saves (upOf sy m0) := by
            rw [hs.pc]; intro hm; rw [List.contains_iff_mem.2 hm] at hsv; cases hsv
          unfold StepWrites.ramIdx at h1
          split at h1
          · rename_i hlt
            simp only [List.mem_singleton] at h1
            rcases Bool.or_eq_true_iff.1 hrm with hrm | hrm
            · have hrm' : resV2 sy (upOf sy m0) m.prg m.prgMask m.pc = true := by rw [hs.prg, hs.mask, hs.pc]; exact hrm
              exact hK hf hsv' hrm' t ht hlt (h1 ▸ hi)
            · have hmt : PoleNear.missT i E A = true := List.all_eq_true.1 hrm i hi
              exact PoleNear.noW_of_missT hs hmt t ht hlt h1.symm
          · simp at h1
    rw [StepWrites.step_ram m i hkeep]
    exact hI i hi
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨hd, _⟩, hall⟩ := h
    have hs' : Sim E F { A with x := AB.known m.x } m := { hs with x := TaintRun.mem_known_self _ }
    obtain ⟨r, hr, hB⟩ := AfterKeep.s_kstepL (A := { A with x := AB.known m.x }) hops hd hc hs'
    have h2 := hall m.x (SideRange.mem_valsAll hs.x) r hr
    cases r with
    | none => simp at h2
    | some B =>
      obtain ⟨hsB, _⟩ := hB B rfl
      simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h2
      obtain ⟨hlt, h3⟩ := h2 i hi
      rcases h3 with h3 | h3
      · rw [StepWrites.keep_step hs' h3 i (by simp)]
        exact hI i hi
      · exact List.all_eq_true.1 h3 _ (SideRange.mem_valsAll (hsB.ram i hlt))

/-! ## The walk with an invariant of machines, for a split that needs `H` -/

section
variable {C : SideRange.CfgR} {l : List Nat} {Fu : Nat} {F : Nat × UInt8}

/-- **The walk carries a property of machines that each step from a covered state with `ok` keeps**, at each instruction that meets `K` and `H` (as
`PoleUpd.inv_prefix`, for a split that covers the machines that meet `H`) -/
theorem inv_prefixH {Inv K H : Machine → Prop} (hsp : SideAcross.CovH C.E F H C.sp) (ht : SideAcross.tableOKP C l Fu = true)
    (hkl : C.kl = C.t.map knownOf) (hops : C.ops = (aRows C.E).toArray) {m : Machine} {i : UInt8} {Fu' : Nat} {A : AS}
    (hw : SideAcross.walkP C l Fu' A = true) (hs : Sim C.E F A (trace m i 0))
    (hcl : ∀ j, (trace m i j).frame = m.frame → CleanK C.G C.S.store (trace m i j)) (hI0 : Inv (trace m i 0))
    (hstep : ∀ (B : AS) (m' : Machine), Sim C.E F B m' → C.ok B = true → CleanK C.G C.S.store m' → K m' → Inv m' → Inv (go step m').2) :
    ∀ d, (∀ j, j < d → storesTo l (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false) → (∀ j, j < d → K (trace m i j)) →
      (∀ j, j < d → H (trace m i j)) →
      Inv (trace m i d) ∧ ((∃ A, SideAcross.LiveP C l F A (trace m i d) ∧ (trace m i d).frame = m.frame) ∨ (trace m i d).frame = m.frame + 1) := by
  intro d
  induction d with
  | zero => exact fun _ _ _ => ⟨hI0, Or.inl ⟨A, ⟨hs, Fu', hw⟩, rfl⟩⟩
  | succ d ih =>
    intro hx hK hH
    obtain ⟨hId, hd⟩ := ih (fun j hj => hx j (by omega)) (fun j hj => hK j (by omega)) (fun j hj => hH j (by omega))
    rcases hd with ⟨A, h1, h2⟩ | h1
    · have hh := h1.1.halted
      have hn : ¬ (((trace m i d).frame ≥ m.frame + 1 || (trace m i d).halted) = true) := by simp [h2, hh]
      have e : trace m i (d + 1) = (go step (trace m i d)).2 := by
        show nxt (m.frame + 1) (trace m i d) = _
        simp only [nxt, if_neg hn]
      rw [e]
      have hst := SideAcross.live_stepP hsp ht hkl hops h1 (hcl d h2) (hH d (by omega)) (hx d (by omega))
      refine ⟨hstep A _ h1.1 hst.1 (hcl d h2) (hK d (by omega)) hId, ?_⟩
      rcases hst.2 with ⟨A', a1, _, a3, _⟩ | a1
      · exact Or.inl ⟨A', a1, by rw [a3, h2]⟩
      · exact Or.inr (by rw [a1, h2])
    · have hst : ((trace m i d).frame ≥ m.frame + 1 || (trace m i d).halted) = true := by simp [h1]
      have e : trace m i (d + 1) = trace m i d := by
        show nxt (m.frame + 1) (trace m i d) = _
        simp only [nxt, if_pos hst]
      rw [e]
      exact ⟨hId, Or.inr h1⟩

end

/-! ## On the ROM: one frame -/

section Frames
variable {m0 : Machine}

/-- **One frame that starts with `PoleOffset.InvS`, `InvC` and `InvU`**: each instruction up to its first store of the routine, the mode or the task by its
address, whose instructions before meet `KeepV2` and `SlotsOK`, has `InvU`. `hc` is the check on the ROM; `hcl` is `CleanK` of `FrameKeep.guardE` on the
instructions of the frame (the field `keep.cleanE`); `hkb` is `PoleTileKeep.KeepB` on them (the field `keepB`) -/
theorem inv_frameA (hc : aCheck sy m0 = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m) (hS : PoleOffset.InvS sy m0 m) (hC : InvC sy m0 m)
    (hcl : ∀ j, (trace m i j).frame = m.frame → CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i j))
    (hkb : ∀ j, (trace m i j).frame = m.frame → PoleTileKeep.KeepB sy m0 (trace m i j)) (hU : InvU sy m0 m) :
    ∀ d, (∀ j, j < d → FrameKeep.CtlStore sy (trace m i j) = false) → (∀ j, j < d → KeepV2 sy m0 (trace m i j)) →
      (∀ j, j < d → SlotsOK sy m0 (trace m i j)) → InvU sy m0 (trace m i d) := by
  simp only [aCheck, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hu, ht⟩, hw0⟩, hw1⟩ := hc
  obtain ⟨b, hs⟩ := sim_startC h0 hS hC
  have hs0 : Sim (PipeEntryRule.envOf m0) (m.frame, 2) (startC sy m0 b) (trace m i 0) := { hs with pad := TaintRun.mem_top _ }
  have hw : SideAcross.walkP (cfgA sy m0) (FrameKeep.ctlI sy) FrameKeep.fuelK (startC sy m0 b) = true := by
    cases b with
    | false => exact hw0
    | true => exact hw1
  have hcl' : ∀ j, (trace m i j).frame = m.frame → CleanK (cfgA sy m0).G (cfgA sy m0).S.store (trace m i j) :=
    fun j hj => cleanK_C (hcl j hj) (hkb j hj)
  have hstep : ∀ (B : AS) (m' : Machine), Sim (cfgA sy m0).E (m.frame, 2) B m' → (cfgA sy m0).ok B = true →
      CleanK (cfgA sy m0).G (cfgA sy m0).S.store m' → KeepV2 sy m0 m' → InvU sy m0 m' → InvU sy m0 (go step m').2 := by
    intro B m' h1 h2 h3 h4 h5
    have h2' : okA sy (FrameKeep.spotOf sy m0) (guardC sy m0) (PipeEntryRule.envOf m0) (aRows (PipeEntryRule.envOf m0)).toArray (upOf sy m0) B = true := h2
    exact okA_spec rfl h1 h3 h2' hu h4 h5
  intro d hx hK hH
  exact (inv_prefixH (C := cfgA sy m0) (Inv := InvU sy m0) (K := KeepV2 sy m0) (H := SlotsOK sy m0) cov_spA ht rfl rfl hw hs0 hcl' hU hstep d hx hK hH).1

end Frames

end Smbrta.PoleEnemy

namespace Smbrta.PoleNear

variable {sy : Syms}

/-- **The check of `PoleNear` from round 43**: the walk of `PoleStair` (`PoleStair.sCheck`, for the control byte), the walk with no cut
(`PoleUncut.uCheck`, for `B`) and the walk of `PoleUpd` (`PoleUpd.dCheck`, for `B` at the head's stores and at the updater's store). In round 42 the third
was `PoleHead.hCheck`; the walk of `PoleUpd` is that walk with more splits and tests. Round 44: also the walk of `PoleErase` (`PoleErase.eCheck`: no frame
before the touch's frame that starts with the coin's map reaches the store of `ErACM`). Round 45: also the walks of `PoleBcol` (`PoleBcol.bcolCheck`, which
know `B` and the parser's store's target), so that `PoleJoin.Run.bNoW` can follow `InvU` and `B` together (`PoleUpdRun`). Round 46: also the walk of
`PoleEnemy` (`PoleEnemy.aCheck`, with the player's number known and the enemies' slots split; this definition moved here from `PoleUpd`) -/
def nCheck (sy : Syms) (m0 : Machine) : Bool :=
  PoleStair.sCheck sy m0 && PoleUncut.uCheck sy m0 && PoleUpd.dCheck sy m0 && PoleErase.eCheck sy m0 && PoleBcol.bcolCheck sy m0 && PoleEnemy.aCheck sy m0

theorem nCheck_s {m0 : Machine} (h : nCheck sy m0 = true) : PoleStair.sCheck sy m0 = true := by
  simp only [nCheck, Bool.and_eq_true] at h
  exact h.1.1.1.1.1

theorem nCheck_u {m0 : Machine} (h : nCheck sy m0 = true) : PoleUncut.uCheck sy m0 = true := by
  simp only [nCheck, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

theorem nCheck_d {m0 : Machine} (h : nCheck sy m0 = true) : PoleUpd.dCheck sy m0 = true := by
  simp only [nCheck, Bool.and_eq_true] at h
  exact h.1.1.1.2

theorem nCheck_e {m0 : Machine} (h : nCheck sy m0 = true) : PoleErase.eCheck sy m0 = true := by
  simp only [nCheck, Bool.and_eq_true] at h
  exact h.1.1.2

theorem nCheck_b {m0 : Machine} (h : nCheck sy m0 = true) : PoleBcol.bcolCheck sy m0 = true := by
  simp only [nCheck, Bool.and_eq_true] at h
  exact h.1.2

theorem nCheck_a {m0 : Machine} (h : nCheck sy m0 = true) : PoleEnemy.aCheck sy m0 = true := by
  simp only [nCheck, Bool.and_eq_true] at h
  exact h.2

/-- the check from its parts: the first two (one private proof), the walk of `PoleUpd` (another), from round 44 the walk of `PoleErase` (a third), from round
45 the walks of `PoleBcol` (a fourth, `Proof.PoleBcol`) and from round 46 the walk of `PoleEnemy` (a fifth, `Proof.PoleEnemy`) -/
theorem nCheck_of {m0 : Machine} (h1 : (PoleStair.sCheck sy m0 && PoleUncut.uCheck sy m0) = true) (h2 : PoleUpd.dCheck sy m0 = true)
    (h3 : PoleErase.eCheck sy m0 = true) (h4 : PoleBcol.bcolCheck sy m0 = true) (h5 : PoleEnemy.aCheck sy m0 = true) : nCheck sy m0 = true := by
  simp only [nCheck, Bool.and_eq_true] at h1 ⊢
  exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩

end Smbrta.PoleNear
