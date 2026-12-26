import Theorems.PoleHead
import Theorems.PoleErase

/-!
# Above ground: the block objects' store into the block buffers, by an invariant across frames on the saved pointer and row

Round 42 (`PoleHead`) asked the field `PoleJoin.Run.bKeep` (a store through an index or a pointer does not write the block buffer's column `B`) at the stores
through a pointer (`STA (zp),Y`) of `PoleHead.ResidH`. One of them is the store of `BlockObjMT_Updater`: it writes the metatile of a block object (a bumped
block, or the bricks' chunks) into the block buffers when the object's flag asks it. Its pointer and row are not those of the frame: the head's collision with a
block (`PlayerHeadCollision`) saves them, for each of the two block objects, as two bytes (the pointer's low byte and the row), and the updater reads them on a
later frame (when the bounce ends) or on the same one (a brick).

The invariant across frames is `InvU` (one state): each saved row is not within 15 of the row of `B` in the second block buffer (so it is a row of the buffer
above `B`'s row, or one of the two rows that wrap above its first row), and each saved low byte is among the first 16 bytes from the low byte of either block
buffer (`UP.rows`, `UP.lows`, from the symbols). Here the walk is that of `PoleHead`, with three more things:
* at the updater's two loads of the saved bytes, `X` is split into its values and the byte that it loads into the blocks of known bits between the ends of
  its allowed ranges (`spU`);
* at the updater's store the walk asks `PoleNear.missT` of `B`, or that a saved byte of the state has no allowed value (`outB`): so the store misses `B` when
  the machine has `InvU` (`upd_frame`);
* at every state the walk asks that the step writes no saved byte (`StepWrites.keepOK`), or that it is a store through an index or a pointer but the head's
  two saves (`KeepU` asks those of the machine), or that each saved byte that the step may write has only allowed values in every successor of the state with
  `X` split into its values (`okW`): the head's two saves store allowed values.

So a step whose instruction meets `KeepU` keeps `InvU` (`okW_spec`), a frame that starts with `InvU` has it at each instruction up to its first store of the
routine, the mode or the task by its address (`upd_frame`), a frame with no such store ends with it (`inv_frame`), and every frame up to the touch's frame
starts with it when the machine at control has it (`invU_frames`, `invU_all`; at control: `PoleUpdCtl.invU₀`). `KeepU` is not proved: the walk of one frame
does not know the index of the stores into the screen's buffers and the enemies' tables in the same page of RAM, which come from bytes that live across frames.

Round 49 (`1-1/f-6-17-32-PoleEToBGRead.md`): a second walk (`rCheck`, part of `dCheck`) with the split `spR`: at the read of `BlockBufferCollision`
through the pointer (`UP.rd`) where `Y` is the row of `B`, it takes `B` below 32 (`refB`, by the one-state premise `RdB`) and splits the pointer's low byte
(`piecesP`); the split covers every machine with `RdB` (`cov_spR`). Its key keeps the row byte and the piece apart near `HandleEToBGCollision` (`keyR`,
`inRg`), and it asks only `PoleNear.missT` of `B` at that store (`okR`). So with `RdB` up to the frame's first store of the routine, the mode or the task,
that store does not write `B` at every row (`e_frame`, `e_framesR`, by `ok_prefixR`), and `ResidU` no longer holds there.

The search that makes the table is no part of the proof (`searchD`); the check is `dCheck`. There is no game data in this file: the places are symbols and
operands read from the code. Page: `1-1/f-6-17-26-PoleUpd.md`.
-/

namespace Smbrta.PoleUpd

open TaintRun (AS Env Sim AB aRows AM Cov)
open PipeTransitionAll (go)
open PipeEntryRule (trace nxt)
open PipeWrites (Guard FrameStart wTarget opAt knownOf)
open FrameKeep (CleanK storesTo)
open PoleBcol (NoW)

variable {sy : Syms}

/-! ## The places and the allowed values -/

/-- the first `LDA abs,X` from `a` on, within `n` bytes, whose next instruction is `STA zp` of the zero page byte `z` -/
def findLdSt (m : Machine) (a : UInt16) (z : UInt8) : Nat → UInt16
  | 0 => a
  | n + 1 => if romByte m a == 0xBD && romByte m (a + 3) == 0x85 && romByte m (a + 4) == z then a else findLdSt m (a + 1) z n

/-- the places, from the code and the symbols -/
structure UP where
  H : PoleHead.HP
  /-- the updater's store: the first `STA (zp),Y` of `BlockObjMT_Updater` -/
  st : UInt16
  /-- the updater's loads (`LDA abs,X`) of the saved low byte (stored next to the pointer's low byte, `HP.ptrI`) and of the saved row (stored next to the
  row's byte, `HP.rowI`) -/
  ldL : UInt16
  ldY : UInt16
  /-- the first RAM index of the saved low bytes and of the saved rows (one byte for each of the two block objects) -/
  lI : Nat
  yI : Nat
  /-- the allowed values, as ranges: of a saved row, those not within 15 of the row of `B` in the second block buffer; of a saved low byte, the first 16
  bytes from the low byte of either block buffer -/
  rows : List (Nat × Nat)
  lows : List (Nat × Nat)
  /-- the head's two saves: the `STA abs,X` of `PlayerHeadCollision` to the saved rows and to the saved low bytes -/
  sY : UInt16
  sL : UInt16
  /-- round 46: the vine's check of its row (the first `CPY #` of `KillVine`'s code) and the vine's store into the block buffers (the first `STA (zp),Y`
  from there) -/
  vCp : UInt16
  vSt : UInt16
  /-- round 48: the store of `HandleEToBGCollision` into the block buffers (its first `STA (zp),Y`: the blank metatile where an enemy hit a block from
  below), the instruction before it (its `LDA #`), the store's zero page byte (the pointer's low byte), and the row of `B` in the second block buffer -/
  eSt : UInt16
  eLd : UInt16
  eZ : Nat
  rowB : Nat
  /-- round 49: the read of the block buffer's routine through the pointer (its first `LDA (zp),Y` after `HP.bbAdc`: the metatile that
  `HandleEToBGCollision` compares with the blank one), the low byte of the second block buffer, and the first instruction of the region of the table's
  key (`inRg`): the call before `HandleEToBGCollision` whose next instruction branches to it -/
  rd : UInt16
  bLo : Nat
  rgLo : UInt16
  /-- round 49: the RAM index of the block buffer's column `B` (`PoleBcol.Bc.bI`) -/
  bI : Nat
  deriving Inhabited

/-- round 49: the first `JSR` from `a` on, within `n` bytes, whose next instruction is a `BNE` to `t` -/
def callBr (m : Machine) (a t : UInt16) : Nat → UInt16
  | 0 => a
  | n + 1 => if romByte m a == 0x20 && romByte m (a + 3) == 0xD0 && a + 5 + (romByte m (a + 4)).toUInt16 == t then a else callBr m (a + 1) t n

def upOf (sy : Syms) (m0 : Machine) : UP :=
  let H := PoleHead.hpOf sy m0
  let ldL := findLdSt m0 sy.BlockObjMT_Updater H.ptrI.toUInt8 64
  let ldY := findLdSt m0 sy.BlockObjMT_Updater H.rowI.toUInt8 64
  { H, st := PipeEntryRule.findOp m0 sy.BlockObjMT_Updater 0x91 64, ldL, ldY,
    lI := (PoleTileKeep.romW m0 (ldL + 1) &&& 0x7FF).toNat, yI := (PoleTileKeep.romW m0 (ldY + 1) &&& 0x7FF).toNat,
    rows := [(0, (sy.BlockBufferColumnPos - sy.Block_Buffer_2).toNat - 16), ((sy.BlockBufferColumnPos - sy.Block_Buffer_2).toNat + 16, 255)],
    lows := [((sy.Block_Buffer_1 &&& 0xFF).toNat, (sy.Block_Buffer_1 &&& 0xFF).toNat + 15), ((sy.Block_Buffer_2 &&& 0xFF).toNat, (sy.Block_Buffer_2 &&& 0xFF).toNat + 15)],
    sY := PoleHead.findAbs m0 sy.PlayerHeadCollision 0x9D (PoleTileKeep.romW m0 (ldY + 1)) 64,
    sL := PoleHead.findAbs m0 sy.PlayerHeadCollision 0x9D (PoleTileKeep.romW m0 (ldL + 1)) 64,
    vCp := PipeEntryRule.findOp m0 sy.KillVine 0xC0 64, vSt := PipeEntryRule.findOp m0 sy.KillVine 0x91 64,
    eSt := PipeEntryRule.findOp m0 sy.HandleEToBGCollision 0x91 64, eLd := PipeEntryRule.findOp m0 sy.HandleEToBGCollision 0x91 64 - 2,
    eZ := (romByte m0 (PipeEntryRule.findOp m0 sy.HandleEToBGCollision 0x91 64 + 1)).toNat,
    rowB := (sy.BlockBufferColumnPos - sy.Block_Buffer_2).toNat,
    rd := PipeEntryRule.findOp m0 H.bbAdc 0xB1 16, bLo := (sy.Block_Buffer_2 &&& 0xFF).toNat,
    rgLo := callBr m0 (sy.HandleEToBGCollision - 16) sy.HandleEToBGCollision 16, bI := (PoleBcol.bcOf sy m0).bI }

/-- the head's two saves -/
def saves (U : UP) : List UInt16 := [U.sY, U.sL]

/-- the saved bytes: the two rows and the two low bytes -/
def uI (U : UP) : List Nat := [U.yI, U.yI + 1, U.lI, U.lI + 1]

/-- a value in one of the ranges -/
def inRs (rs : List (Nat × Nat)) (v : Nat) : Bool := rs.any fun r => decide (r.1 ≤ v) && decide (v ≤ r.2)

/-- the allowed values of a saved byte: the rows' for the two rows, the low bytes' for the others -/
def setOf (U : UP) (i : Nat) : List (Nat × Nat) := if i == U.yI || i == U.yI + 1 then U.rows else U.lows

/-- **The invariant** (one state): each saved byte has one of its allowed values -/
def InvU (sy : Syms) (m0 : Machine) (m : Machine) : Prop := ∀ i ∈ uI (upOf sy m0), inRs (setOf (upOf sy m0) i) (m.ram.get! i).toNat = true

/-- `InvU`, for a program -/
def invUB (U : UP) (m : Machine) : Bool := (uI U).all fun i => inRs (setOf U i) (m.ram.get! i).toNat

/-- every value that the state allows is in the ranges -/
def allIn (rs : List (Nat × Nat)) (b : AB) : Bool := (SideRange.valsIn b 0 255).all fun v => inRs rs v.toNat

/-- no value that the state allows is in the ranges -/
def allOut (rs : List (Nat × Nat)) (b : AB) : Bool := (SideRange.valsIn b 0 255).all fun v => !inRs rs v.toNat

/-! ## The split -/

/-- the ends of the ranges, sorted, each once, with 0 and 256 -/
def cutsOf (rs : List (Nat × Nat)) : List Nat :=
  (((rs.flatMap fun (r : Nat × Nat) => [r.1, r.2 + 1]).filter fun v => decide (0 < v) && decide (v < 256)).foldl (fun (l : List Nat) v => if l.contains v then l else l ++ [v]) [0]
    ++ [256]).mergeSort

/-- the pieces of a saved byte with the allowed ranges `rs`: the blocks of known bits between the ranges' ends -/
def piecesU (rs : List (Nat × Nat)) : List AB := PoleHead.allBlocks (cutsOf rs)

/-- **The split**: at the updater's two loads, `X` into its values (when few of its bits are not known) and the byte that the load reads into `piecesU` of
its allowed ranges; round 46: at the vine's check of its row, `Y` into its values (when at most 4 of its bits are not known), so that the check decides the
branch and the vine's store has its row below the check's bound; elsewhere `PoleHead.spH` -/
def spU (sy : Syms) (U : UP) (E : Env) (A : AS) : List AS :=
  if A.pc == U.vCp && !A.y.isK && decide (SideRange.nUnk A.y ≤ 4) then (SideRange.valsIn A.y 0 255).map fun v => { A with y := AB.known v }
  else if (A.pc == U.ldL || A.pc == U.ldY) && decide (SideRange.nUnk A.x ≤ 2) then
    (SideRange.valsIn A.x 0 255).flatMap fun v =>
      let i := ((SideRange.opnd E A + v.toUInt16) &&& 0x7FF).toNat
      PoleHead.splitB { A with x := AB.known v } i (piecesU (setOf U i))
  else PoleHead.spH sy U.H PoleHead.szH E A

/-- round 49: the pieces of the pointer's low byte at the read of the block buffer's routine (`UP.rd`): the low byte of the second block buffer, and the
blocks of known bits below it and above it -/
def piecesP (U : UP) (b : AB) : List AB := PoleHead.piecesY [0, U.bLo, U.bLo + 1, 256] b

/-- round 49: `B`'s byte with its top three bits known to be 0 (`B` below 32, by `RdB`) -/
def refB (U : UP) (A : AS) : AS := A.setK U.bI ⟨0, 0xE0⟩

/-- round 48: **the split of this walk**: at the instruction before `HandleEToBGCollision`'s store (`UP.eLd`), `Y` (the row of the store) into its values
(when at most 4 of its bits are not known), so that the store has a known row; elsewhere `spU` (the walk of `PoleEnemy` keeps `spU`) -/
def spE (sy : Syms) (U : UP) (E : Env) (A : AS) : List AS :=
  if A.pc == U.eLd && !A.y.isK && decide (SideRange.nUnk A.y ≤ 4) then (SideRange.valsIn A.y 0 255).map fun v => { A with y := AB.known v }
  else spU sy U E A

/-- round 49: **the split of the second walk** (`rCheck`): at the read of the block buffer's routine through the pointer (`UP.rd`) where `Y` is known to be
the row of `B` in the second block buffer, `B`'s byte below 32 (`refB`, by `RdB`) and the pointer's low byte into `piecesP`, so that the piece whose target
is `B` reads a byte below 32, which is not the blank metatile; elsewhere `spE` -/
def spR (sy : Syms) (U : UP) (E : Env) (A : AS) : List AS :=
  if A.pc == U.rd && A.y.isK && A.y.v.toNat == U.rowB then
    PoleHead.splitB (refB U A) (SideRange.zop E A).toNat (piecesP U ((refB U A).getK (SideRange.zop E A).toNat))
  else spE sy U E A

/-- round 48: what the state knows of bit 7 of the zero page byte `z`: 0 (not known), 2 (known 0) or 3 (known 1) -/
def bit7 (A : AS) (z : Nat) : Nat :=
  let b := A.getK z
  if b.k &&& 0x80 != 0 then (if b.v &&& 0x80 != 0 then 3 else 2) else 0

/-- round 49: the region of the table's key: from `UP.rgLo` to `HandleEToBGCollision`'s store, by the pc or by a return address on the stack (no part of
the proof) -/
def inRg (U : UP) (A : AS) : Bool :=
  (decide (U.rgLo ≤ A.pc) && decide (A.pc ≤ U.eSt)) ||
    (List.range 31).any fun d =>
      let l := A.getK (0x100 + (A.s + 1 + d.toUInt8).toNat)
      let h := A.getK (0x100 + (A.s + 2 + d.toUInt8).toNat)
      l.isK && h.isK && (let r := l.v.toUInt16 + h.v.toUInt16 * 256; decide (U.rgLo ≤ r) && decide (r ≤ U.eSt))

/-- round 49: the block of `piecesP` that holds every value of `b`, as its index (100 if none; no part of the proof) -/
def pieceOf (U : UP) (b : AB) : Nat :=
  let ps := PoleHead.allBlocks [0, U.bLo, U.bLo + 1, 256]
  ((List.range ps.length).find? fun j => let p := ps.getD j ⟨0, 0⟩; (p.k &&& ~~~b.k) == 0 && ((b.v ^^^ p.v) &&& p.k) == 0).getD 100

/-- round 48: **the table's key of this walk**: that of `PoleHead` (`PoleHead.keyH`), and what the state knows of bit 7 of the pointer's low byte of
`HandleEToBGCollision`'s store (`UP.eZ`): so the walk does not join a pointer into the first block buffer with one into the second (no part of the proof's
meaning) -/
def keyU (sy : Syms) (se : UInt16) (U : UP) (S : FrameKeep.Spot) (G : Guard) (A : AS) : Nat :=
  PoleHead.keyH sy se U.H PoleHead.szH S G A * 4 + bit7 A U.eZ

/-- round 49: **the table's key of the second walk**: `keyU`, and in the region `inRg` also what the state knows of the row's byte and, where that byte may
be the row of `B`, the block of `piecesP` that holds the pointer's low byte: so the walk keeps the row and the piece from the read (`UP.rd`) to the store (no
part of the proof's meaning) -/
def keyR (sy : Syms) (se : UInt16) (U : UP) (S : FrameKeep.Spot) (G : Guard) (A : AS) : Nat :=
  let k := keyU sy se U S G A
  if inRg U A then
    let b2 := A.getK U.H.rowI
    ((k * 65536 + SideLoop.numB b2) * 101 + (if (b2.v ^^^ U.rowB.toUInt8) &&& b2.k == 0 then pieceOf U (A.getK U.eZ) else 100)) * 2 + 1
  else k * 2

/-! ## The tests -/

/-- at the updater's store: `X` is known and below 2, and the saved low byte or the saved row of that block object has no allowed value in the state -/
def outB (U : UP) (A : AS) : Bool :=
  A.x.isK && decide (A.x.v.toNat < 2) && decide (U.lI + 1 < 2048) && decide (U.yI + 1 < 2048) &&
    (allOut (setOf U (U.lI + A.x.v.toNat)) (A.getK (U.lI + A.x.v.toNat)) || allOut (setOf U (U.yI + A.x.v.toNat)) (A.getK (U.yI + A.x.v.toNat)))

/-- whether a RAM index is a saved byte -/
def inU (U : UP) (i : Nat) : Bool := (uI U).contains i

/-- round 44: **the stores at which the walk does not test the saved bytes** (they are asked of the machine: `KeepV`): a store through an absolute address and
an index (`PushTimer.absWOps`), and the area parser's store of a column -/
def resV (U : UP) (pc : UInt16) (op : UInt8) : Bool := PushTimer.absWOps.contains op || pc == U.H.near.store

/-- **What the walk asks of the saved bytes at a state**: the step writes none of them (`StepWrites.keepOK`), or it is a store through an index or a pointer
(`PushTimer.wOps`) but the head's two saves that is one of `resV` (asked of the machine: `KeepV`) or that misses each saved byte for every target that the
state allows (`PoleNear.missT`; round 44), or, with `X` split into its values, every successor of the step has each saved byte that the step may write with
only allowed values -/
def okW (S : FrameKeep.Spot) (G : Guard) (E : Env) (ops : Array (AM Unit)) (U : UP) (A : AS) : Bool :=
  StepWrites.keepOK E (inU U) A ||
    (!A.nmi && decide (0x8000 ≤ A.pc) && PushTimer.wOps.contains (SideRange.opA E A) && !(saves U).contains A.pc &&
      (resV U A.pc (SideRange.opA E A) || (uI U).all fun i => PoleNear.missT i E A)) ||
    (!TaintRun.isRkDec E A.pc (LagFrames.opOf E A) && decide (SideRange.nUnk A.x ≤ 2) && (SideRange.valsIn A.x 0 255).all fun v =>
      (FrameKeep.kstep S G E ops { A with x := AB.known v }).all fun r => match r with
        | none => false
        | some B => (uI U).all fun i => decide (i < 2048) &&
            (StepWrites.keepOK E (fun j => j == i) { A with x := AB.known v } || allIn (setOf U i) (B.getK i)))

/-- **The places where the field `bKeep` stays asked by this walk**, for a program: those of `PoleHead.residH` but the updater's store and (round 46) the
vine's store -/
def residU (U : UP) (pc : UInt16) (op : UInt8) : Bool := PoleHead.residH U.H [] pc op && pc != U.st && pc != U.vSt && pc != U.eSt

/-- round 48: at `HandleEToBGCollision`'s store, the state knows that `Y` is the row of `B` in the second block buffer (the place that this walk leaves to the
second walk, `okR`) -/
def rowOn (U : UP) (A : AS) : Bool := A.pc == U.eSt && A.y.isK && A.y.v.toNat == U.rowB

/-- **What the walk asks at a state**: as `PoleHead.okH` (nothing at the area parser's store of a column, elsewhere `PoleNear.missT` of `B` or a place of
`residU`), at the updater's store `missT` or `outB`, (round 48) at `HandleEToBGCollision`'s store `missT` or `rowOn`, and `okW` -/
def okU (S : FrameKeep.Spot) (G : Guard) (E : Env) (ops : Array (AM Unit)) (U : UP) (A : AS) : Bool :=
  (A.pc == U.H.near.store || PoleNear.missT U.H.near.bI E A || residU U A.pc (SideRange.opA E A) || (A.pc == U.st && outB U A) || rowOn U A) &&
    okW S G E ops U A

/-- round 49: **what the second walk asks at a state**: at `HandleEToBGCollision`'s store, `PoleNear.missT` of `B`; nothing elsewhere -/
def okR (E : Env) (U : UP) (A : AS) : Bool := A.pc != U.eSt || PoleNear.missT U.H.near.bI E A

/-! ## The search and the table: no part of the proof -/

/-- the search of the whole frame from the two states of a frame's start (`PoleOffset.startO`), as `PoleHead.searchH` with the split `spU` and the test `ok`
(no part of the proof) -/
def searchD (sy : Syms) (m0 : Machine) (ok : AS → Bool) (cap : Nat) : SideAcross.St × Bool :=
  let S := FrameKeep.spotOf sy m0
  let G := PoleOffset.guardO sy m0
  let E := PipeEntryRule.envOf m0
  let U := upOf sy m0
  let P := U.H
  let key := keyU sy (PoleNear.shufE sy m0) U S G
  let keep := SideRange.zKeep ++ [P.psI, P.csI]
  let X := [PoleOffset.startO sy m0 false, PoleOffset.startO sy m0 true].foldl (SideRange.routeB S G keep key) {}
  SideAcross.searchI S G E key (aRows E).toArray (spE sy U E) ok (FrameKeep.ctlI sy) keep SideRange.zKeep [(PoleOffset.sI sy m0, 0xFE)]
    SideRange.wLim cap { P := { X } }

/-- **The walk's table** -/
def cfgD (sy : Syms) (m0 : Machine) : SideRange.CfgR :=
  let S := FrameKeep.spotOf sy m0
  let G := PoleOffset.guardO sy m0
  let E := PipeEntryRule.envOf m0
  let U := upOf sy m0
  let key := keyU sy (PoleNear.shufE sy m0) U S G
  let ok := okU S G E (aRows E).toArray U
  let q := FrameKeep.tableOfKW key (searchD sy m0 ok 1000000000).1.P.X
  { E, ops := (aRows E).toArray, S, G, t := q.1, kl := q.1.map knownOf, idx := q.2.1, cut := q.2.2, key, W := SideRange.wLim,
    sp := spE sy U E, ok }

/-- round 49: the search of the second walk, as `searchD` with the split `spR`, the key `keyR` and the test `okR` (no part of the proof) -/
def searchR (sy : Syms) (m0 : Machine) (cap : Nat) : SideAcross.St × Bool :=
  let S := FrameKeep.spotOf sy m0
  let G := PoleOffset.guardO sy m0
  let E := PipeEntryRule.envOf m0
  let U := upOf sy m0
  let P := U.H
  let key := keyR sy (PoleNear.shufE sy m0) U S G
  let keep := SideRange.zKeep ++ [P.psI, P.csI]
  let X := [PoleOffset.startO sy m0 false, PoleOffset.startO sy m0 true].foldl (SideRange.routeB S G keep key) {}
  SideAcross.searchI S G E key (aRows E).toArray (spR sy U E) (okR E U) (FrameKeep.ctlI sy) keep SideRange.zKeep [(PoleOffset.sI sy m0, 0xFE)]
    SideRange.wLim cap { P := { X } }

/-- round 49: **the second walk's table and configuration** -/
def cfgR (sy : Syms) (m0 : Machine) : SideRange.CfgR :=
  let S := FrameKeep.spotOf sy m0
  let G := PoleOffset.guardO sy m0
  let E := PipeEntryRule.envOf m0
  let U := upOf sy m0
  let key := keyR sy (PoleNear.shufE sy m0) U S G
  let q := FrameKeep.tableOfKW key (searchR sy m0 1000000000).1.P.X
  { E, ops := (aRows E).toArray, S, G, t := q.1, kl := q.1.map knownOf, idx := q.2.1, cut := q.2.2, key, W := SideRange.wLim,
    sp := spR sy U E, ok := okR E U }

/-- round 49: **the check of the second walk**: its table, and the walk from the two states of a frame's start -/
def rCheck (sy : Syms) (m0 : Machine) : Bool :=
  let C := cfgR sy m0
  SideAcross.tableOKP C (FrameKeep.ctlI sy) FrameKeep.fuelK && SideAcross.walkP C (FrameKeep.ctlI sy) FrameKeep.fuelK (PoleOffset.startO sy m0 false) &&
    SideAcross.walkP C (FrameKeep.ctlI sy) FrameKeep.fuelK (PoleOffset.startO sy m0 true)

/-- **The check on the ROM**: the walk up to the first store of the routine, the mode or the task by its address (`SideAcross.walkP` with the cut of
`FrameKeep`) from every piece of every state of the table and from the two states of a frame's start; round 49: and the second walk (`rCheck`) -/
def dCheck (sy : Syms) (m0 : Machine) : Bool :=
  let C := cfgD sy m0
  let U := upOf sy m0
  ((uI U).all fun i => decide (512 ≤ i)) && U.st != U.H.hSt && U.st != U.H.tSt && U.vSt != U.st && U.vSt != U.H.hSt && U.vSt != U.H.tSt &&
  SideAcross.tableOKP C (FrameKeep.ctlI sy) FrameKeep.fuelK && SideAcross.walkP C (FrameKeep.ctlI sy) FrameKeep.fuelK (PoleOffset.startO sy m0 false) &&
    SideAcross.walkP C (FrameKeep.ctlI sy) FrameKeep.fuelK (PoleOffset.startO sy m0 true) &&
    ((uI U).all fun i => (PoleBcol.bcOf sy m0).sv.contains i) &&
    (U.eSt != U.st && U.eSt != U.vSt && U.eSt != U.H.hSt && U.eSt != U.H.tSt && U.eSt != (PoleBcol.bcOf sy m0).store) &&
    rCheck sy m0

/-- the search's failures and the table's size, for a program (no part of the proof) -/
def dFails (sy : Syms) (m0 : Machine) : Nat × List (Nat × Nat) × Nat :=
  let E := PipeEntryRule.envOf m0
  let R := (searchD sy m0 (okU (FrameKeep.spotOf sy m0) (PoleOffset.guardO sy m0) E (aRows E).toArray (upOf sy m0)) 1000000000).1.P
  (R.X.fails, R.X.failPcs.toList, R.X.done.size)

/-! ## The split covers every machine; the tests on the machines -/

/-- **The split covers every machine** -/
theorem cov_spU (sy : Syms) (U : UP) (hy : U.H.yI < 2048) (hr : U.H.rowI < 2048) {E : Env} {F : Nat × UInt8} : Cov E F (spU sy U E) := by
  intro A m hs
  unfold spU
  split
  · exact ⟨{ A with y := AB.known m.y }, List.mem_map.2 ⟨m.y, SideRange.mem_valsAll hs.y, rfl⟩, { hs with y := TaintRun.mem_known_self _ }, rfl⟩
  split
  · have hx := SideRange.mem_valsAll hs.x
    have hs' : Sim E F { A with x := AB.known m.x } m := { hs with x := TaintRun.mem_known_self _ }
    obtain ⟨B, h1, h2, h3⟩ := PoleHead.cov_splitB hs' (PipeTransitionAll.mask_lt _)
      (piecesU (setOf U ((SideRange.opnd E A + m.x.toUInt16) &&& 0x7FF).toNat))
    exact ⟨B, List.mem_flatMap.2 ⟨m.x, hx, h1⟩, h2, h3⟩
  · exact PoleHead.cov_spH sy U.H hy hr PoleHead.szH A m hs

/-- round 49: **`B` is below 32 at the read of the block buffer's routine through the pointer where `Y` is the row of `B` in the second block buffer**
(one state, for the places `U`) -/
def RdBU (U : UP) (m : Machine) : Prop := m.pc = U.rd → m.y.toNat = U.rowB → (m.ram.get! U.bI).toNat < 32

/-- round 49: **`RdBU` on the ROM** (a new field, `PoleJoin.Run.rdB`): at the read of `BlockBufferCollision` through the pointer (`LDA (zp),Y`, `UP.rd`), where
`Y` is the row of `B` in the second block buffer, `B` (`BlockBufferColumnPos`) is below 32, as `PoleBcol.BInv` says at a frame's start -/
def RdB (sy : Syms) (m0 : Machine) (m : Machine) : Prop := RdBU (upOf sy m0) m

theorem mem_lo32 {x : UInt8} (h : x.toNat < 32) : (⟨0, 0xE0⟩ : AB).mem x := by
  have hn : ∀ n, n < 32 → n &&& 224 = 0 := by decide
  show x &&& 0xE0 = 0 &&& 0xE0
  apply UInt8.toNat_inj.1
  rw [UInt8.toNat_and, UInt8.toNat_and]
  show x.toNat &&& 224 = 0 &&& 224
  rw [hn _ h]; rfl

/-- round 48: **the split of this walk covers every machine** -/
theorem cov_spE (sy : Syms) (U : UP) (hy : U.H.yI < 2048) (hr : U.H.rowI < 2048) {E : Env} {F : Nat × UInt8} : Cov E F (spE sy U E) := by
  intro A m hs
  unfold spE
  split
  · exact ⟨{ A with y := AB.known m.y }, List.mem_map.2 ⟨m.y, SideRange.mem_valsAll hs.y, rfl⟩, { hs with y := TaintRun.mem_known_self _ }, rfl⟩
  · exact cov_spU sy U hy hr A m hs

/-- round 49: **the split of the second walk covers every machine with `RdBU`** -/
theorem cov_spR (sy : Syms) (U : UP) (hy : U.H.yI < 2048) (hr : U.H.rowI < 2048) {E : Env} {F : Nat × UInt8} :
    SideAcross.CovH E F (RdBU U) (spR sy U E) := by
  intro A m hH hs
  unfold spR
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    have hb : (m.ram.get! U.bI).toNat < 32 := hH (by rw [hs.pc]; exact h1) (by rw [TaintRun.isK_eq h2 hs.y]; exact h3)
    have hs' : Sim E F (refB U A) m := PipeEntryRule.sim_setK' hs (mem_lo32 hb)
    exact PoleHead.cov_splitB hs' (Nat.lt_of_lt_of_le (UInt8.toNat_lt _) (by decide)) _
  · exact cov_spE sy U hy hr A m hs

/-- round 48: **`rowOn` says that the machine's `Y` is the row of `B`** -/
theorem y_of_rowOn {E : Env} {F : Nat × UInt8} {U : UP} {A : AS} {m : Machine} (hs : Sim E F A m) (h : rowOn U A = true) :
    m.pc = U.eSt ∧ m.y.toNat = U.rowB := by
  simp only [rowOn, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨by rw [hs.pc]; exact h1, ?_⟩
  rw [TaintRun.isK_eq h2 hs.y]
  exact h3

/-- **`outB` says that the machine does not have `InvU`**: a saved byte has no allowed value -/
theorem not_inv_of_outB {E : Env} {F : Nat × UInt8} {U : UP} {A : AS} {m : Machine} (hs : Sim E F A m) (h : outB U A = true) :
    ¬ ∀ i ∈ uI U, inRs (setOf U i) (m.ram.get! i).toNat = true := by
  intro hI
  simp only [outB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_, hx⟩, hl⟩, hy⟩, h⟩ := h
  have hx' : A.x.v.toNat = 0 ∨ A.x.v.toNat = 1 := by omega
  rcases h with h | h
  · have hi : U.lI + A.x.v.toNat ∈ uI U := by
      unfold uI; rcases hx' with e | e <;> rw [e] <;> simp
    have h1 := List.all_eq_true.1 h _ (SideRange.mem_valsAll (hs.ram (U.lI + A.x.v.toNat) (by omega)))
    rw [hI _ hi] at h1
    cases h1
  · have hi : U.yI + A.x.v.toNat ∈ uI U := by
      unfold uI; rcases hx' with e | e <;> rw [e] <;> simp
    have h1 := List.all_eq_true.1 h _ (SideRange.mem_valsAll (hs.ram (U.yI + A.x.v.toNat) (by omega)))
    rw [hI _ hi] at h1
    cases h1

/-- every store through an index or a pointer has a target -/
theorem wTarget_some {op : UInt8} {m : Machine} (h : PushTimer.wOps.contains op = true) : ∃ t, wTarget op m = some t := by
  have h' : op = 0x95 ∨ op = 0x94 ∨ op = 0xD6 ∨ op = 0xF6 ∨ op = 0x9D ∨ op = 0xDE ∨ op = 0xFE ∨ op = 0x7E ∨ op = 0x99 ∨ op = 0x91 := by
    simpa [PushTimer.wOps] using h
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- a step that stores through an index or a pointer writes only its target, or the stack at an interrupt -/
theorem locs_of_target {m : Machine} {t : UInt16} (hp : 0x8000 ≤ m.pc) (h : wTarget (opAt m) m = some t) :
    ∀ i ∈ StepWrites.stepLocs m, (256 ≤ i ∧ i < 512) ∨ i ∈ StepWrites.ramIdx t := by
  intro i hloc
  unfold StepWrites.stepLocs at hloc
  split at hloc
  · exact Or.inl (PositionWriters.stk_range 3 _ _ hloc)
  split at hloc
  · simp at hloc
  rw [PositionWriters.fetchP hp] at hloc
  dsimp only at hloc
  have hop : m.prg.get! (m.pc &&& m.prgMask).toNat = opAt m := rfl
  rw [hop] at hloc
  obtain ⟨c, a, hw, hc⟩ := PoleTileKeep.wOf_of_target h
  rw [hw] at hloc
  simp only [StepWrites.Wr.locs] at hloc
  rw [hc] at hloc
  exact Or.inr hloc

/-- **What is asked of one instruction for the saved bytes** (not proved; with `InvU` at control it gives `InvU` on every frame, `invU_all`): a store
through an index or a pointer that `PoleKeepFar.farStore` does not settle, but the head's two saves, writes no saved byte -/
def KeepU (sy : Syms) (m0 : Machine) (m : Machine) : Prop :=
  PoleKeepFar.farStore (uI (upOf sy m0)) m = false → m.pc ∉ saves (upOf sy m0) →
    ∀ t, wTarget (opAt m) m = some t → t < 0x2000 → (t &&& 0x7FF).toNat ∉ uI (upOf sy m0)

/-- round 44: **`KeepU` asked only at the places of `resV`** (not proved): a store through an absolute address and an index, or the area parser's store of a
column, that `PoleKeepFar.farStore` does not settle and is not one of the head's two saves writes no saved byte. At the other stores through an index or a
pointer the walk proves it (`PoleNear.missT` of each saved byte); at the parser's store the walk of `PoleBcol` does (`PoleBcol.frames_bcol`) -/
def KeepV (sy : Syms) (m0 : Machine) (m : Machine) : Prop :=
  PoleKeepFar.farStore (uI (upOf sy m0)) m = false → m.pc ∉ saves (upOf sy m0) → resV (upOf sy m0) m.pc (opAt m) = true →
    ∀ t, wTarget (opAt m) m = some t → t < 0x2000 → (t &&& 0x7FF).toNat ∉ uI (upOf sy m0)

/-- `KeepV` asks less than round 43's `KeepU` -/
theorem keepV_of_U {m0 m : Machine} (h : KeepU sy m0 m) : KeepV sy m0 m := fun hf hs _ => h hf hs

/-- **One step keeps `InvU`**, at a state where `okW` holds, if the instruction meets `KeepV` -/
theorem okW_spec {S : FrameKeep.Spot} {G : Guard} {E : Env} {F : Nat × UInt8} {ops : Array (AM Unit)} (hops : ops = (aRows E).toArray) {m0 : Machine}
    {A : AS} {m : Machine} (hs : Sim E F A m) (hc : CleanK G S.store m) (h : okW S G E ops (upOf sy m0) A = true) (hu : (uI (upOf sy m0)).all (fun i => decide (512 ≤ i)) = true)
    (hK : KeepV sy m0 m) (hI : ∀ i ∈ uI (upOf sy m0), inRs (setOf (upOf sy m0) i) (m.ram.get! i).toNat = true) :
    ∀ i ∈ uI (upOf sy m0), inRs (setOf (upOf sy m0) i) ((go step m).2.ram.get! i).toNat = true := by
  intro i hi
  have h512 : 512 ≤ i := by have := List.all_eq_true.1 hu i hi; simpa using this
  unfold okW at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · rw [StepWrites.keep_step hs h i (by unfold inU; exact List.contains_iff_mem.2 hi)]
    exact hI i hi
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hn, hp⟩, hw⟩, hsv⟩, hrm⟩ := h
    have hpm : 0x8000 ≤ m.pc := by rw [hs.pc]; exact hp
    have hop : SideRange.opA E A = opAt m := by unfold PipeWrites.opAt SideRange.opA; rw [hs.prg, hs.mask, hs.pc]
    rw [hop] at hw
    obtain ⟨t, ht⟩ := wTarget_some hw
    have hkeep : i ∉ StepWrites.stepLocs m := by
      cases hf : PoleKeepFar.farStore (uI (upOf sy m0)) m with
      | true => exact PoleKeepFar.far_locs hf (fun j hj => by have := List.all_eq_true.1 hu j hj; simpa using this) i hi
      | false =>
        intro hloc
        rcases locs_of_target hpm ht i hloc with h1 | h1
        · omega
        · have hsv' : m.pc ∉ saves (upOf sy m0) := by
            rw [hs.pc]; intro hm; rw [List.contains_iff_mem.2 hm] at hsv; cases hsv
          unfold StepWrites.ramIdx at h1
          split at h1
          · rename_i hlt
            simp only [List.mem_singleton] at h1
            rw [hop, ← hs.pc] at hrm
            rcases Bool.or_eq_true_iff.1 hrm with hrm | hrm
            · exact hK hf hsv' hrm t ht hlt (h1 ▸ hi)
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

/-! ## The walk with an invariant of machines -/

section
variable {C : SideRange.CfgR} {l : List Nat} {Fu : Nat} {F : Nat × UInt8}

/-- **The walk carries a property of machines that each step from a covered state with `ok` keeps**, at each instruction that meets `K`: up to the first
store of a byte of `l` by its address, each instruction of the frame has `Inv` and is covered by a live state of the walk, or the frame has ended (as the
induction of `PoleStair.ok_prefixH`) -/
theorem inv_prefix {H Inv K : Machine → Prop} (hsp : SideAcross.CovH C.E F H C.sp) (hKH : ∀ m', K m' → H m') (ht : SideAcross.tableOKP C l Fu = true)
    (hkl : C.kl = C.t.map knownOf) (hops : C.ops = (aRows C.E).toArray) {m : Machine} {i : UInt8} {Fu' : Nat} {A : AS}
    (hw : SideAcross.walkP C l Fu' A = true) (hs : Sim C.E F A (trace m i 0))
    (hcl : ∀ j, (trace m i j).frame = m.frame → CleanK C.G C.S.store (trace m i j)) (hI0 : Inv (trace m i 0))
    (hstep : ∀ (B : AS) (m' : Machine), Sim C.E F B m' → C.ok B = true → CleanK C.G C.S.store m' → K m' → Inv m' → Inv (go step m').2) :
    ∀ d, (∀ j, j < d → storesTo l (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false) → (∀ j, j < d → K (trace m i j)) →
      Inv (trace m i d) ∧ ((∃ A, SideAcross.LiveP C l F A (trace m i d) ∧ (trace m i d).frame = m.frame) ∨ (trace m i d).frame = m.frame + 1) := by
  intro d
  induction d with
  | zero => exact fun _ _ => ⟨hI0, Or.inl ⟨A, ⟨hs, Fu', hw⟩, rfl⟩⟩
  | succ d ih =>
    intro hx hK
    obtain ⟨hId, hd⟩ := ih (fun j hj => hx j (by omega)) (fun j hj => hK j (by omega))
    rcases hd with ⟨A, h1, h2⟩ | h1
    · have hh := h1.1.halted
      have hn : ¬ (((trace m i d).frame ≥ m.frame + 1 || (trace m i d).halted) = true) := by simp [h2, hh]
      have e : trace m i (d + 1) = (go step (trace m i d)).2 := by
        show nxt (m.frame + 1) (trace m i d) = _
        simp only [nxt, if_neg hn]
      rw [e]
      have hst := SideAcross.live_stepP hsp ht hkl hops h1 (hcl d h2) (hKH _ (hK d (by omega))) (hx d (by omega))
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

/-- round 49: **`PoleStair.ok_prefixH` with `H` asked only up to the first store of a byte of `l` by its address**: up to such a store, each instruction of
the frame is covered by a state that `C.ok` accepts -/
theorem ok_prefixR {H : Machine → Prop} (hsp : SideAcross.CovH C.E F H C.sp) (ht : SideAcross.tableOKP C l Fu = true) (hkl : C.kl = C.t.map knownOf)
    (hops : C.ops = (aRows C.E).toArray) {m : Machine} {i : UInt8} {Fu' : Nat} {A : AS} (hw : SideAcross.walkP C l Fu' A = true)
    (hs : Sim C.E F A (trace m i 0)) (hcl : ∀ j, (trace m i j).frame = m.frame → CleanK C.G C.S.store (trace m i j))
    (hH : ∀ j, (∀ j', j' < j → storesTo l (trace m i j').prg (trace m i j').prgMask (trace m i j').pc = false) → H (trace m i j)) :
    ∀ k, (∀ j, j ≤ k → storesTo l (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false) → (trace m i k).frame = m.frame →
      ∃ B, Sim C.E F B (trace m i k) ∧ C.ok B = true := by
  have key : ∀ d, (∀ j, j < d → storesTo l (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false) →
      (∃ A, SideAcross.LiveP C l F A (trace m i d) ∧ (trace m i d).frame = m.frame) ∨ (trace m i d).frame = m.frame + 1 := by
    intro d
    induction d with
    | zero => exact fun _ => Or.inl ⟨A, ⟨hs, Fu', hw⟩, rfl⟩
    | succ d ih =>
      intro hx
      rcases ih (fun j hj => hx j (by omega)) with ⟨A, h1, h2⟩ | h1
      · have hh := h1.1.halted
        have hn : ¬ (((trace m i d).frame ≥ m.frame + 1 || (trace m i d).halted) = true) := by simp [h2, hh]
        have e : trace m i (d + 1) = (go step (trace m i d)).2 := by
          show nxt (m.frame + 1) (trace m i d) = _
          simp only [nxt, if_neg hn]
        rw [e]
        rcases (SideAcross.live_stepP hsp ht hkl hops h1 (hcl d h2) (hH d fun j' hj' => hx j' (by omega)) (hx d (by omega))).2 with
          ⟨A', a1, _, a3, _⟩ | a1
        · exact Or.inl ⟨A', a1, by rw [a3, h2]⟩
        · exact Or.inr (by rw [a1, h2])
      · have hst : ((trace m i d).frame ≥ m.frame + 1 || (trace m i d).halted) = true := by simp [h1]
        have e : trace m i (d + 1) = trace m i d := by
          show nxt (m.frame + 1) (trace m i d) = _
          simp only [nxt, if_pos hst]
        rw [e]
        exact Or.inr h1
  intro k hx hf
  rcases key k (fun j hj => hx j (by omega)) with ⟨A, h1, h2⟩ | h1
  · exact ⟨A, h1.1, (SideAcross.live_stepP hsp ht hkl hops h1 (hcl k h2) (hH k fun j' hj' => hx j' (by omega)) (hx k (Nat.le_refl _))).1⟩
  · omega

end

/-! ## On the ROM: one frame, and the frames up to the touch's frame -/

/-- **The places where the field `bKeep` stays asked after this walk**, at the instruction `k` of the frame of `M` with the input `i`: those of
`PoleHead.ResidH`, and the updater's store on a frame that does not start with `PoleOffset.InvS`, or after the frame's first store of the routine, the mode or
the task by its address, or where the machine does not have `InvU`; round 46: and the vine's store (from `KillVine`'s code) on a frame that does not start
with `InvS`, or after the frame's first such store; round 48: and `HandleEToBGCollision`'s store on a frame that does not start with `InvS`, or after the
frame's first such store (round 48 also kept it where `Y` is the row of `B` in the second block buffer; round 49 does not) -/
def ResidU (sy : Syms) (m0 : Machine) (M : Machine) (i : UInt8) (k : Nat) : Prop :=
  PoleHead.ResidH sy m0 M i k ∧
    (((trace M i k).pc ≠ (upOf sy m0).st ∧ (trace M i k).pc ≠ (upOf sy m0).vSt ∧ (trace M i k).pc ≠ (upOf sy m0).eSt) ∨ ¬ PoleOffset.InvS sy m0 M ∨
      ((trace M i k).pc ≠ (upOf sy m0).vSt ∧ (trace M i k).pc ≠ (upOf sy m0).eSt ∧ ¬ InvU sy m0 (trace M i k)) ∨
      ∃ j, j < k ∧ FrameKeep.CtlStore sy (trace M i j) = true)

theorem residU_old {m0 M : Machine} {i : UInt8} {k : Nat} (h : ResidU sy m0 M i k) : PoleHead.ResidH sy m0 M i k := h.1

/-- at a place of `PoleHead.ResidH` away from `ResidU`: the updater's store with `InvU`, the vine's store or (round 48) `HandleEToBGCollision`'s store (round
49: at every row), on a frame that starts with `InvS`, before the frame's first store of the routine, the mode or the task by its address -/
theorem of_not_residU {m0 M : Machine} {i : UInt8} {k : Nat} (hh : PoleHead.ResidH sy m0 M i k) (hr : ¬ ResidU sy m0 M i k) :
    ((trace M i k).pc = (upOf sy m0).st ∨ (trace M i k).pc = (upOf sy m0).vSt ∨ (trace M i k).pc = (upOf sy m0).eSt) ∧ PoleOffset.InvS sy m0 M ∧
      ((trace M i k).pc = (upOf sy m0).vSt ∨ (trace M i k).pc = (upOf sy m0).eSt ∨ InvU sy m0 (trace M i k)) ∧
      ∀ j, j < k → FrameKeep.CtlStore sy (trace M i j) = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases Classical.em ((trace M i k).pc = (upOf sy m0).st) with
    | inl h => exact Or.inl h
    | inr h =>
      cases Classical.em ((trace M i k).pc = (upOf sy m0).vSt) with
      | inl h' => exact Or.inr (Or.inl h')
      | inr h' =>
        cases Classical.em ((trace M i k).pc = (upOf sy m0).eSt) with
        | inl h'' => exact Or.inr (Or.inr h'')
        | inr h'' => exact absurd ⟨hh, Or.inl ⟨h, h', h''⟩⟩ hr
  · cases Classical.em (PoleOffset.InvS sy m0 M) with
    | inl h => exact h
    | inr h => exact absurd ⟨hh, Or.inr (Or.inl h)⟩ hr
  · cases Classical.em ((trace M i k).pc = (upOf sy m0).vSt) with
    | inl h => exact Or.inl h
    | inr h =>
      cases Classical.em ((trace M i k).pc = (upOf sy m0).eSt) with
      | inl h' => exact Or.inr (Or.inl h')
      | inr h' =>
        cases Classical.em (InvU sy m0 (trace M i k)) with
        | inl h'' => exact Or.inr (Or.inr h'')
        | inr h'' => exact absurd ⟨hh, Or.inr (Or.inr (Or.inl ⟨h, h', h''⟩))⟩ hr
  · intro j hj
    cases e : FrameKeep.CtlStore sy (trace M i j) with
    | false => rfl
    | true => exact absurd ⟨hh, Or.inr (Or.inr (Or.inr ⟨j, hj, e⟩))⟩ hr

/-- round 45: **at a place of `ResidU` that is the updater's store on a frame that starts with `PoleOffset.InvS`, before the frame's first store of the routine,
the mode or the task by its address, the machine does not have `InvU`** (round 48: with `HandleEToBGCollision`'s store not the updater's, `hne`) -/
theorem notInv_of_residU {m0 M : Machine} {i : UInt8} {k : Nat} (_hne : (upOf sy m0).eSt ≠ (upOf sy m0).st) (h : ResidU sy m0 M i k)
    (h1 : (trace M i k).pc = (upOf sy m0).st) (h2 : PoleOffset.InvS sy m0 M) (h3 : ∀ j, j < k → FrameKeep.CtlStore sy (trace M i j) = false) :
    ¬ InvU sy m0 (trace M i k) := by
  intro hI
  rcases h.2 with e | e | e | ⟨j, hj, e⟩
  · exact e.1 h1
  · exact e h2
  · exact e.2.2 hI
  · rw [h3 j hj] at e
    cases e

/-- round 48: **`ResidU` asks no more than round 46's**: away from `HandleEToBGCollision`'s store it is the same; at that store (none of the updater's
and the vine's, `dCheck_e`) round 46's asked it everywhere -/
theorem residU_46 {m0 M : Machine} {i : UInt8} {k : Nat} (_hne1 : (upOf sy m0).eSt ≠ (upOf sy m0).st) (_hne2 : (upOf sy m0).eSt ≠ (upOf sy m0).vSt)
    (h : ResidU sy m0 M i k) :
    PoleHead.ResidH sy m0 M i k ∧
      (((trace M i k).pc ≠ (upOf sy m0).st ∧ (trace M i k).pc ≠ (upOf sy m0).vSt) ∨ ¬ PoleOffset.InvS sy m0 M ∨
        ((trace M i k).pc ≠ (upOf sy m0).vSt ∧ ¬ InvU sy m0 (trace M i k)) ∨ ∃ j, j < k ∧ FrameKeep.CtlStore sy (trace M i j) = true) := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with e | e | e | e
  · exact Or.inl ⟨e.1, e.2.1⟩
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl ⟨e.1, e.2.2⟩))
  · exact Or.inr (Or.inr (Or.inr e))

section Frames
variable {m0 : Machine} {F : Nat × UInt8}

theorem cov_spUT : SideAcross.CovH (PipeEntryRule.envOf m0) F (fun _ => True) (spU sy (upOf sy m0) (PipeEntryRule.envOf m0)) :=
  fun A m _ hs => cov_spU sy (upOf sy m0) (show (PoleHead.hpOf sy m0).yI < 2048 from PipeTransitionAll.mask_lt _)
    (show (PoleHead.hpOf sy m0).rowI < 2048 from Nat.lt_of_lt_of_le (UInt8.toNat_lt _) (by decide)) A m hs

/-- round 48: the split of this walk (`spE`) covers every machine -/
theorem cov_spET : SideAcross.CovH (PipeEntryRule.envOf m0) F (fun _ => True) (spE sy (upOf sy m0) (PipeEntryRule.envOf m0)) :=
  fun A m _ hs => cov_spE sy (upOf sy m0) (show (PoleHead.hpOf sy m0).yI < 2048 from PipeTransitionAll.mask_lt _)
    (show (PoleHead.hpOf sy m0).rowI < 2048 from Nat.lt_of_lt_of_le (UInt8.toNat_lt _) (by decide)) A m hs

/-- round 49: the split of the second walk (`spR`) covers every machine with `RdB` -/
theorem cov_spRT : SideAcross.CovH (PipeEntryRule.envOf m0) F (RdB sy m0) (spR sy (upOf sy m0) (PipeEntryRule.envOf m0)) :=
  cov_spR sy (upOf sy m0) (show (PoleHead.hpOf sy m0).yI < 2048 from PipeTransitionAll.mask_lt _)
    (show (PoleHead.hpOf sy m0).rowI < 2048 from Nat.lt_of_lt_of_le (UInt8.toNat_lt _) (by decide))

/-- the parts of the check -/
theorem dCheck_parts (hc : dCheck sy m0 = true) :
    ((uI (upOf sy m0)).all fun i => decide (512 ≤ i)) = true ∧ (upOf sy m0).st ≠ (upOf sy m0).H.hSt ∧ (upOf sy m0).st ≠ (upOf sy m0).H.tSt ∧
    SideAcross.tableOKP (cfgD sy m0) (FrameKeep.ctlI sy) FrameKeep.fuelK = true ∧
      ∀ b, SideAcross.walkP (cfgD sy m0) (FrameKeep.ctlI sy) FrameKeep.fuelK (PoleOffset.startO sy m0 b) = true := by
  simp only [dCheck, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
  replace hc := hc.1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu, h1⟩, h2⟩, _⟩, _⟩, _⟩, ht⟩, hw0⟩, hw1⟩, _⟩, _⟩ := hc
  refine ⟨hu, h1, h2, ht, fun b => ?_⟩
  cases b with
  | false => exact hw0
  | true => exact hw1

/-- round 46: the vine's store is none of the head's two stores and not the updater's store, from the check -/
theorem dCheck_v (hc : dCheck sy m0 = true) :
    (upOf sy m0).vSt ≠ (upOf sy m0).st ∧ (upOf sy m0).vSt ≠ (upOf sy m0).H.hSt ∧ (upOf sy m0).vSt ≠ (upOf sy m0).H.tSt := by
  simp only [dCheck, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
  replace hc := hc.1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h3⟩, h4⟩, h5⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
  exact ⟨h3, h4, h5⟩

/-- round 48: `HandleEToBGCollision`'s store is not the updater's store, not the vine's, none of the head's two stores and not the area parser's store of a
column, from the check -/
theorem dCheck_e (hc : dCheck sy m0 = true) :
    (upOf sy m0).eSt ≠ (upOf sy m0).st ∧ (upOf sy m0).eSt ≠ (upOf sy m0).vSt ∧ (upOf sy m0).eSt ≠ (upOf sy m0).H.hSt ∧
      (upOf sy m0).eSt ≠ (upOf sy m0).H.tSt ∧ (upOf sy m0).eSt ≠ (PoleBcol.bcOf sy m0).store := by
  simp only [dCheck, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
  replace hc := hc.1
  obtain ⟨_, ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := hc
  exact ⟨e1, e2, e3, e4, e5⟩

/-- round 44: **the saved bytes are among those that the walk of `PoleBcol` tests at the parser's store** (`PoleBcol.Bc.sv`), from the check -/
theorem dCheck_sv (hc : dCheck sy m0 = true) : ∀ i ∈ uI (upOf sy m0), i ∈ (PoleBcol.bcOf sy m0).sv := by
  simp only [dCheck, Bool.and_eq_true] at hc
  replace hc := hc.1
  intro i hi
  exact List.contains_iff_mem.1 (List.all_eq_true.1 hc.1.2 i hi)

/-- round 49: the parts of the second walk's check -/
theorem dCheck_r (hc : dCheck sy m0 = true) :
    SideAcross.tableOKP (cfgR sy m0) (FrameKeep.ctlI sy) FrameKeep.fuelK = true ∧
      ∀ b, SideAcross.walkP (cfgR sy m0) (FrameKeep.ctlI sy) FrameKeep.fuelK (PoleOffset.startO sy m0 b) = true := by
  have h : rCheck sy m0 = true := by
    simp only [dCheck, Bool.and_eq_true] at hc
    exact hc.2
  simp only [rCheck, Bool.and_eq_true] at h
  obtain ⟨⟨ht, hw0⟩, hw1⟩ := h
  refine ⟨ht, fun b => ?_⟩
  cases b with
  | false => exact hw0
  | true => exact hw1

/-- **One frame that starts with `PoleOffset.InvS`**: (1) if it starts with `InvU`, each instruction up to its first store of the routine, the mode or the
task by its address, whose instructions before meet `KeepV`, has `InvU`; (2) up to that store, each instruction but the parser's store of a column writes `B`
through an index or a pointer only at a place of `residU`, or at the updater's store where the machine does not have `InvU`. `hc` is the check on the ROM;
`hcl` is `CleanK` of `FrameKeep.guardE` on the instructions of the frame (the field `keep.cleanE`); `hkb` is `PoleTileKeep.KeepB` on them (the field
`keepB`) -/
theorem upd_frame (hc : dCheck sy m0 = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m) (hS : PoleOffset.InvS sy m0 m)
    (hcl : ∀ j, (trace m i j).frame = m.frame → CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i j))
    (hkb : ∀ j, (trace m i j).frame = m.frame → PoleTileKeep.KeepB sy m0 (trace m i j)) :
    (InvU sy m0 m → ∀ d, (∀ j, j < d → FrameKeep.CtlStore sy (trace m i j) = false) → (∀ j, j < d → KeepV sy m0 (trace m i j)) →
      InvU sy m0 (trace m i d)) ∧
    ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace m i j) = false) → (trace m i k).frame = m.frame → (trace m i k).pc ≠ (PoleBcol.bcOf sy m0).store →
      residU (upOf sy m0) (trace m i k).pc (opAt (trace m i k)) = false → ((trace m i k).pc ≠ (upOf sy m0).st ∨ InvU sy m0 (trace m i k)) →
      ((trace m i k).pc ≠ (upOf sy m0).eSt ∨ (trace m i k).y.toNat ≠ (upOf sy m0).rowB) →
      NoW (PoleBcol.bcOf sy m0).bI (trace m i k) := by
  obtain ⟨hu, _, _, ht, hw⟩ := dCheck_parts hc
  obtain ⟨b, hs⟩ := PoleOffset.sim_startO h0 hS
  have hs0 : Sim (PipeEntryRule.envOf m0) (m.frame, 2) (PoleOffset.startO sy m0 b) (trace m i 0) := { hs with pad := TaintRun.mem_top _ }
  have hcl' : ∀ j, (trace m i j).frame = m.frame → CleanK (cfgD sy m0).G (cfgD sy m0).S.store (trace m i j) :=
    fun j hj => PoleOffset.cleanK_O (hcl j hj) (PoleOffset.noW_of_keepB (hkb j hj))
  have hstep : ∀ (B : AS) (m' : Machine), Sim (cfgD sy m0).E (m.frame, 2) B m' → (cfgD sy m0).ok B = true →
      CleanK (cfgD sy m0).G (cfgD sy m0).S.store m' → KeepV sy m0 m' → InvU sy m0 m' → InvU sy m0 (go step m').2 := by
    intro B m' h1 h2 h3 h4 h5
    have h2' : okU (FrameKeep.spotOf sy m0) (PoleOffset.guardO sy m0) (PipeEntryRule.envOf m0) (aRows (PipeEntryRule.envOf m0)).toArray (upOf sy m0) B = true := h2
    simp only [okU, Bool.and_eq_true] at h2'
    exact okW_spec rfl h1 h3 h2'.2 hu h4 h5
  refine ⟨fun hU d hx hK => (inv_prefix (C := cfgD sy m0) (Inv := InvU sy m0) (K := KeepV sy m0) cov_spET (fun _ _ => trivial) ht rfl rfl (hw b) hs0 hcl' hU hstep d hx
    hK).1, ?_⟩
  intro k hx hf hpc hr hu' he'
  cases hk : FrameKeep.CtlStore sy (trace m i k) with
  | true => exact PoleNear.noW_of_storesTo hk _
  | false =>
    have hx' : ∀ j, j ≤ k → storesTo (FrameKeep.ctlI sy) (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false := by
      intro j hj
      rcases Nat.lt_or_ge j k with h | h
      · exact hx j h
      · rw [show j = k by omega]; exact hk
    obtain ⟨B, hsB0, hok⟩ := PoleStair.ok_prefixH (C := cfgD sy m0) (H := fun _ => True) cov_spET ht rfl rfl (hw b) hs0 hcl' (fun _ _ => trivial) k hx' hf
    have hsB : Sim (PipeEntryRule.envOf m0) (m.frame, 2) B (trace m i k) := hsB0
    have hB : B.pc ≠ (PoleBcol.bcOf sy m0).store := by rw [← hsB.pc]; exact hpc
    have hop : SideRange.opA (PipeEntryRule.envOf m0) B = opAt (trace m i k) := by
      unfold PipeWrites.opAt SideRange.opA; rw [hsB.prg, hsB.mask, hsB.pc]
    have hok' : okU (FrameKeep.spotOf sy m0) (PoleOffset.guardO sy m0) (PipeEntryRule.envOf m0) (aRows (PipeEntryRule.envOf m0)).toArray (upOf sy m0) B = true := hok
    simp only [okU, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok'
    rcases hok'.1 with (((h | h) | h) | ⟨h1, h2⟩) | h5
    · exact absurd h hB
    · exact PoleNear.noW_of_missT hsB h
    · rw [hsB.pc, ← hop] at hr
      rw [hr] at h
      cases h
    · rcases hu' with hu' | hu'
      · exact absurd (by rw [hsB.pc]; exact h1) hu'
      · exact absurd hu' (not_inv_of_outB hsB h2)
    · obtain ⟨e1, e2⟩ := y_of_rowOn hsB h5
      rcases he' with he' | he'
      · exact absurd e1 he'
      · exact absurd e2 he'

/-- **A frame that starts with `InvS` and `InvU`, whose instructions meet `KeepV`, and with no store of the routine, the mode or the task by its address, ends
with `InvU`** -/
theorem inv_frame (hc : dCheck sy m0 = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m) (hS : PoleOffset.InvS sy m0 m)
    (hcl : ∀ j, (trace m i j).frame = m.frame → CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i j))
    (hkb : ∀ j, (trace m i j).frame = m.frame → PoleTileKeep.KeepB sy m0 (trace m i j)) (hx : ∀ j, FrameKeep.CtlStore sy (trace m i j) = false)
    (hK : ∀ j, KeepV sy m0 (trace m i j)) (hU : InvU sy m0 m) : InvU sy m0 (PipeTransition.frame m i) := by
  rw [PipeEntryRule.frame_trace]
  exact (upd_frame hc h0 hS hcl hkb).1 hU _ (fun j _ => hx j) (fun j _ => hK j)

/-- **On every frame up to the touch's frame that starts with `PoleOffset.InvS`**: `upd_frame`'s two parts. `hcK` is the check of the walk of `FrameKeep`
(every frame starts in control), `hc` the check of this file, `hkb` the field `keepB` -/
theorem upd_frames {Sr : FrameKeep.RealRun} {a g : Nat} {seq : Nat → Machine} (hcK : FrameKeep.keepCheckOf sy m0 = true) (hc : dCheck sy m0 = true)
    (Fr : FrameKeep.Frames sy m0 Sr a g seq) (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    (hkb : ∀ n, n < Fr.ix g → ∀ k, PoleTileKeep.KeepB sy m0 (trace (Fr.all n) (Fr.inp n) k)) :
    ∀ n, n < Fr.ix g → PoleOffset.InvS sy m0 (Fr.all n) →
      (InvU sy m0 (Fr.all n) → ∀ d, (∀ j, j < d → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
        (∀ j, j < d → KeepV sy m0 (trace (Fr.all n) (Fr.inp n) j)) → InvU sy m0 (trace (Fr.all n) (Fr.inp n) d)) ∧
      ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
        (trace (Fr.all n) (Fr.inp n) k).frame = (Fr.all n).frame → (trace (Fr.all n) (Fr.inp n) k).pc ≠ (PoleBcol.bcOf sy m0).store →
        residU (upOf sy m0) (trace (Fr.all n) (Fr.inp n) k).pc (opAt (trace (Fr.all n) (Fr.inp n) k)) = false →
        ((trace (Fr.all n) (Fr.inp n) k).pc ≠ (upOf sy m0).st ∨ InvU sy m0 (trace (Fr.all n) (Fr.inp n) k)) →
        ((trace (Fr.all n) (Fr.inp n) k).pc ≠ (upOf sy m0).eSt ∨ (trace (Fr.all n) (Fr.inp n) k).y.toNat ≠ (upOf sy m0).rowB) →
        NoW (PoleBcol.bcOf sy m0).bI (trace (Fr.all n) (Fr.inp n) k) := by
  intro n hn hS
  obtain ⟨a1, _⟩ := Fr.all_start hcK hs0 h0 n hn
  exact upd_frame (m := Fr.all n) (i := Fr.inp n) hc a1 hS (fun j _ => Fr.cleanE n hn j) (fun j _ => hkb n hn j)

/-- **Every frame up to the touch's frame starts with `InvU`**, if the machine at control has it, every frame starts with `PoleOffset.InvS` and the
instructions of the frames before the touch's frame meet `KeepV`: no frame before the touch's frame stores the routine, the mode or the task by its address
(`Frames.noStore`), so each one ends with `InvU` (`inv_frame`) -/
theorem invU_frames {Sr : FrameKeep.RealRun} {a g : Nat} {seq : Nat → Machine} (hcK : FrameKeep.keepCheckOf sy m0 = true) (hc : dCheck sy m0 = true)
    (Fr : FrameKeep.Frames sy m0 Sr a g seq) (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    (hkb : ∀ n, n < Fr.ix g → ∀ k, PoleTileKeep.KeepB sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hS : ∀ n, n < Fr.ix g → PoleOffset.InvS sy m0 (Fr.all n)) (hK : ∀ n, n + 1 < Fr.ix g → ∀ k, KeepV sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hU0 : InvU sy m0 (seq 0)) : ∀ n, n < Fr.ix g → InvU sy m0 (Fr.all n) := by
  have e0 : seq 0 = Fr.all 0 := by rw [Fr.at_ix 0 (Nat.zero_le _), Fr.ix0]
  intro n
  induction n with
  | zero => exact fun _ => e0 ▸ hU0
  | succ n ih =>
    intro hn
    have hn' : n < Fr.ix g := Nat.lt_of_succ_lt hn
    obtain ⟨a1, _⟩ := Fr.all_start hcK hs0 h0 n hn'
    rw [Fr.next n]
    exact inv_frame hc a1 (hS n hn') (fun j _ => Fr.cleanE n hn' j) (fun j _ => hkb n hn' j) (fun j => Fr.noStore n hn j) (hK n hn) (ih hn')

/-- **`InvU` at each instruction up to the touch's frame**, up to the frame's first store of the routine, the mode or the task by its address: from
`invU_frames` and `upd_frames`, with `KeepV` on the instructions before it in its frame -/
theorem invU_all {Sr : FrameKeep.RealRun} {a g : Nat} {seq : Nat → Machine} (hcK : FrameKeep.keepCheckOf sy m0 = true) (hc : dCheck sy m0 = true)
    (Fr : FrameKeep.Frames sy m0 Sr a g seq) (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    (hkb : ∀ n, n < Fr.ix g → ∀ k, PoleTileKeep.KeepB sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hS : ∀ n, n < Fr.ix g → PoleOffset.InvS sy m0 (Fr.all n)) (hK : ∀ n, n < Fr.ix g → ∀ k, KeepV sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hU0 : InvU sy m0 (seq 0)) :
    ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) → InvU sy m0 (trace (Fr.all n) (Fr.inp n) k) :=
  fun n hn k hx => (upd_frames hcK hc Fr hs0 h0 hkb n hn (hS n hn)).1
    (invU_frames hcK hc Fr hs0 h0 hkb hS (fun n' hn' => hK n' (Nat.lt_of_succ_lt hn')) hU0 n hn) k hx (fun j _ => hK n hn j)

/-- round 49: **one frame that starts with `PoleOffset.InvS`, by the second walk** (`rCheck`): up to the frame's first store of the routine, the mode or
the task by its address, `HandleEToBGCollision`'s store does not write `B`, at every row, if the instructions up to there have `RdB` (`hrd`) -/
theorem e_frame (hc : dCheck sy m0 = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m) (hS : PoleOffset.InvS sy m0 m)
    (hcl : ∀ j, (trace m i j).frame = m.frame → CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i j))
    (hkb : ∀ j, (trace m i j).frame = m.frame → PoleTileKeep.KeepB sy m0 (trace m i j))
    (hrd : ∀ j, (∀ j', j' < j → FrameKeep.CtlStore sy (trace m i j') = false) → RdB sy m0 (trace m i j)) :
    ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace m i j) = false) → (trace m i k).frame = m.frame → (trace m i k).pc = (upOf sy m0).eSt →
      NoW (PoleBcol.bcOf sy m0).bI (trace m i k) := by
  obtain ⟨ht, hw⟩ := dCheck_r hc
  obtain ⟨b, hs⟩ := PoleOffset.sim_startO h0 hS
  have hs0 : Sim (PipeEntryRule.envOf m0) (m.frame, 2) (PoleOffset.startO sy m0 b) (trace m i 0) := { hs with pad := TaintRun.mem_top _ }
  have hcl' : ∀ j, (trace m i j).frame = m.frame → CleanK (cfgR sy m0).G (cfgR sy m0).S.store (trace m i j) :=
    fun j hj => PoleOffset.cleanK_O (hcl j hj) (PoleOffset.noW_of_keepB (hkb j hj))
  intro k hx hf he
  cases hk : FrameKeep.CtlStore sy (trace m i k) with
  | true => exact PoleNear.noW_of_storesTo hk _
  | false =>
    have hx' : ∀ j, j ≤ k → storesTo (FrameKeep.ctlI sy) (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false := by
      intro j hj
      rcases Nat.lt_or_ge j k with h | h
      · exact hx j h
      · rw [show j = k by omega]; exact hk
    obtain ⟨B, hsB0, hok⟩ := ok_prefixR (C := cfgR sy m0) cov_spRT ht rfl rfl (hw b) hs0 hcl' hrd k hx' hf
    have hsB : Sim (PipeEntryRule.envOf m0) (m.frame, 2) B (trace m i k) := hsB0
    have hok' : okR (PipeEntryRule.envOf m0) (upOf sy m0) B = true := hok
    simp only [okR, Bool.or_eq_true, bne_iff_ne, ne_eq] at hok'
    rcases hok' with h | h
    · exact absurd (by rw [← hsB.pc]; exact he) h
    · exact PoleNear.noW_of_missT hsB h

/-- round 49: **on every frame up to the touch's frame that starts with `PoleOffset.InvS`**: `e_frame`, with `RdB` (the field `rdB`, `hrB`) -/
theorem e_framesR {Sr : FrameKeep.RealRun} {a g : Nat} {seq : Nat → Machine} (hcK : FrameKeep.keepCheckOf sy m0 = true) (hc : dCheck sy m0 = true)
    (Fr : FrameKeep.Frames sy m0 Sr a g seq) (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    (hkb : ∀ n, n < Fr.ix g → ∀ k, PoleTileKeep.KeepB sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hrB : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      RdB sy m0 (trace (Fr.all n) (Fr.inp n) k)) :
    ∀ n, n < Fr.ix g → PoleOffset.InvS sy m0 (Fr.all n) → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      (trace (Fr.all n) (Fr.inp n) k).frame = (Fr.all n).frame → (trace (Fr.all n) (Fr.inp n) k).pc = (upOf sy m0).eSt →
      NoW (PoleBcol.bcOf sy m0).bI (trace (Fr.all n) (Fr.inp n) k) := by
  intro n hn hS
  obtain ⟨a1, _⟩ := Fr.all_start hcK hs0 h0 n hn
  exact e_frame (m := Fr.all n) (i := Fr.inp n) hc a1 hS (fun j _ => Fr.cleanE n hn j) (fun j _ => hkb n hn j) (hrB n hn)

end Frames

end Smbrta.PoleUpd

-- round 46: `PoleNear.nCheck` and its parts are in `PoleEnemy` (they also hold the walk of `PoleEnemy`)
