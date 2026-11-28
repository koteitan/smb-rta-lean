import Theorems.PoleStair
import Theorems.PoleUncut

/-!
# Above ground: the head's stores into the block buffers, by a walk that follows the player's height

Round 38 (`PoleUncut`) asked the field `PoleJoin.Run.bKeep` (a store through an index or a pointer does not write the block buffer's column `B`) only at the
stores through a pointer (`STA (zp),Y`) but the area parser's store of a column (`PoleNear.ResidB`). Two of them come from the head's collision with a block:
the store of `PlayerHeadCollision` (the bumped block's cell of the block buffers) and the store of `CheckTopOfBlock` (the coin one row above it). Both store
at the pointer and the row that the block buffer's routine (`BlockBufferCollision`) made from his position, the second one row up. `B` is the byte right
after the second block buffer. The walk of `PoleUncut` does not know the row there.

Here the walk is that of `PoleStair` (up to the frame's first store of the routine, the mode or the task by its address), with the block objects' offset
protected and known at the frame's start (`PoleOffset.guardO`, `PoleOffset.startO`: the head's collision stores to the zero page at that offset, and so the
pointer and the row stay known), and with splits that follow his height through his collision routine (`spH`):
* at each load of the height in the player's collision routine (from `PlayerBGCollision` to `ErACM`) the height is split into the blocks of known bits
  between the heights that the routine compares it with (`HP.thr`, read from the code), so that each comparison is known (the routine goes on only below the
  screen's bottom);
* at each load of the size or of the crouching flag in that routine, the byte is split into 0, 1 and the blocks from 2^j to 2^(j+1) − 1 (`sizeBlocks`), so
  that the size's offset of the block buffer's adders and the index of the head's bound agree; the table keeps the two bytes, and its key holds them up to the
  head's check;
* at the two additions of the block buffer's routines (the height's adder, the buffer's low byte; the second only when the first routine called it) and at an
  addition in the collision routine or the head's collision whose `A` has its four high bits known, `A` and `Y` are split into their values, so that the row
  and the pointer's low byte are known;
* at a load of the row's zero page byte (`HP.rowI`, read from the code) in the collision routine, in the head's collision or at `ErACM`, with few unknown
  bits, that byte is split into its values;
* at the block buffer's routine the row's byte is forgotten, and after the collision routine the height and the row's byte are forgotten.

All the splits cover every machine (`cov_spH`): a split asks the computer that its pieces cover every value that the state allows. The table's key (`keyH`)
is no part of what the walk proves. The search that makes the table is no part of the proof (`searchH`); the check is `hCheck`. There is no game data in this
file: the places are symbols and operands read from the code. Page: `1-1/f-6-17-25-PoleHead.md`.
-/

namespace Smbrta.PoleHead

open TaintRun (AS Env Sim AB aRows AM Cov)
open PipeTransitionAll (go)
open PipeEntryRule (trace nxt)
open PipeWrites (Guard FrameStart wTarget opAt knownOf)
open FrameKeep (CleanK storesTo)
open PoleBcol (NoW)

variable {sy : Syms}

/-! ## The places -/

/-- the places, from the code and the symbols -/
structure HP where
  near : PoleNear.NearP
  /-- the player's height, as a RAM index -/
  yI : Nat
  /-- the `ADC abs,Y` of the block buffer's routine that adds the height's adder, and that of the routine of the block buffer's address -/
  bbAdc : UInt16
  gbAdc : UInt16
  /-- the player's collision routine: from its start to `ErACM` -/
  zLo : UInt16
  zHi : UInt16
  /-- the block buffer's routine: from its first entry (the target of the foot check's call) to its return -/
  bLo : UInt16
  bHi : UInt16
  /-- the instruction after the call of the player's collision routine -/
  ret : UInt16
  /-- the block buffer's routine, and its call of the routine of the block buffer's address -/
  bbc : UInt16
  bbCall : UInt16
  /-- the routine of the block buffer's address: its start and its return -/
  gLo : UInt16
  gHi : UInt16
  /-- the head's store: the first `STA (zp),Y` of the head's collision through the pointer's zero page byte (`ptrI`) -/
  hSt : UInt16
  /-- the store of `CheckTopOfBlock` (the coin above the bumped block): its first `STA (zp),Y` through the pointer's zero page byte -/
  tSt : UInt16
  /-- the player's size and the crouching flag, as RAM indices (the crouching flag from the code: the `LDA abs` right before the collision routine's first
  load of the size), and the collision routine's first `JSR` (the head's check) -/
  psI : Nat
  csI : Nat
  hJsr : UInt16
  /-- the zero page bytes of the row (the `STA zp` after the block buffer's routine's first `SBC #`), of the pointer's low byte (the last store of the routine
  of the block buffer's address), and of the adders' offset (the block buffer's routine's first `STY zp`) -/
  rowI : Nat
  ptrI : Nat
  ofsI : Nat
  /-- the heights that the collision routine compares the height with (from the code: the `CMP #` after a load of the height, a second `CMP #` after a
  `BCC`, and the first two bytes of the table of a `CMP abs,X` after such a load), with 0 and 256 -/
  thr : List Nat
  /-- the row of the block buffer's column `B` in the second block buffer, from the symbols (no part of the proof: the key) -/
  rowB : UInt8
  deriving Inhabited

/-- the first `JSR` to `t` from `a` on, within `n` bytes -/
def findCall (m : Machine) (a t : UInt16) : Nat → UInt16
  | 0 => a
  | n + 1 => if romByte m a == 0x20 && PoleTileKeep.romW m (a + 1) == t then a else findCall m (a + 1) t n

/-- the first instruction `op` with the absolute operand `t` from `a` on, within `n` bytes -/
def findAbs (m : Machine) (a : UInt16) (op : UInt8) (t : UInt16) : Nat → UInt16
  | 0 => a
  | n + 1 => if romByte m a == op && PoleTileKeep.romW m (a + 1) == t then a else findAbs m (a + 1) op t n

/-- the heights of `HP.thr` at the instructions from `a` on, within `n` bytes: after each load of the zero page byte `y` -/
def thrAt (m : Machine) (y : UInt8) : UInt16 → Nat → List Nat
  | _, 0 => []
  | a, n + 1 =>
    let here :=
      if romByte m a == 0xA5 && romByte m (a + 1) == y then
        if romByte m (a + 2) == 0xC9 then
          (romByte m (a + 3)).toNat :: (if romByte m (a + 4) == 0x90 && romByte m (a + 6) == 0xC9 then [(romByte m (a + 7)).toNat] else [])
        else if romByte m (a + 2) == 0xDD then
          let t := PoleTileKeep.romW m (a + 3)
          [(romByte m t).toNat, (romByte m (t + 1)).toNat]
        else []
      else []
    here ++ thrAt m y (a + 1) n

/-- the heights, sorted, each once, with 0 and 256 -/
def thrOf (m : Machine) (y : UInt8) (a : UInt16) (n : Nat) : List Nat :=
  (((thrAt m y a n).filter fun v => decide (0 < v)).foldl (fun (l : List Nat) v => if l.contains v then l else l ++ [v]) [0] ++ [256]).mergeSort

def hpOf (sy : Syms) (m0 : Machine) : HP :=
  { near := PoleNear.nearOf sy m0, yI := (sy.Player_Y_Position &&& 0x7FF).toNat,
    bbAdc := PipeEntryRule.findOp m0 sy.BlockBufferCollision 0x79 64, gbAdc := PipeEntryRule.findOp m0 sy.GetBlockBufferAddr 0x79 32,
    zLo := sy.PlayerBGCollision, zHi := sy.ErACM,
    bLo := PoleTileKeep.romW m0 (PipeEntryRule.findOp m0 sy.DoFootCheck 0x20 16 + 1), bHi := PipeEntryRule.findOp m0 sy.BlockBufferCollision 0x60 96,
    ret := findCall m0 sy.PlayerSubs sy.PlayerBGCollision 64 + 3, bbc := sy.BlockBufferCollision,
    bbCall := findCall m0 sy.BlockBufferCollision sy.GetBlockBufferAddr 32,
    gLo := sy.GetBlockBufferAddr, gHi := PipeEntryRule.findOp m0 sy.GetBlockBufferAddr 0x60 32,
    hSt := ScreenPage.findOpZ m0 sy.PlayerHeadCollision 0x91 (romByte m0 (PipeEntryRule.findOp m0 sy.GetBlockBufferAddr 0x60 32 - 1)) 128,
    tSt := ScreenPage.findOpZ m0 sy.CheckTopOfBlock 0x91 (romByte m0 (PipeEntryRule.findOp m0 sy.GetBlockBufferAddr 0x60 32 - 1)) 64,
    rowI := (romByte m0 (PipeEntryRule.findOp m0 (PipeEntryRule.findOp m0 sy.BlockBufferCollision 0xE9 64) 0x85 8 + 1)).toNat,
    ptrI := (romByte m0 (PipeEntryRule.findOp m0 sy.GetBlockBufferAddr 0x60 32 - 1)).toNat,
    ofsI := (romByte m0 (PipeEntryRule.findOp m0 sy.BlockBufferCollision 0x84 8 + 1)).toNat,
    thr := thrOf m0 (sy.Player_Y_Position &&& 0x7FF).toUInt8 sy.PlayerBGCollision (sy.ErACM - sy.PlayerBGCollision).toNat,
    rowB := (sy.BlockBufferColumnPos - sy.Block_Buffer_2).toUInt8,
    psI := (sy.PlayerSize &&& 0x7FF).toNat, csI := (PoleTileKeep.romW m0 (findAbs m0 sy.PlayerBGCollision 0xAD sy.PlayerSize 128 - 5 + 1) &&& 0x7FF).toNat,
    hJsr := PipeEntryRule.findOp m0 sy.PlayerBGCollision 0x20 128 }

/-! ## The splits -/

/-- the largest block of 2^j values from `lo` that stays below `hi` -/
def bestS (lo hi : Nat) : Nat := ([128, 64, 32, 16, 8, 4, 2, 1].find? fun s => lo % s == 0 && lo + s ≤ hi).getD 1

/-- the values from `lo` to `hi − 1` as blocks of known bits -/
def blocks : Nat → Nat → Nat → List AB
  | 0, _, _ => []
  | f + 1, lo, hi => if hi ≤ lo then [] else ⟨lo.toUInt8, (256 - bestS lo hi).toUInt8⟩ :: blocks f (lo + bestS lo hi) hi

/-- the blocks between the heights `thr` (`HP.thr`) -/
def allBlocks (thr : List Nat) : List AB := (thr.zip thr.tail).flatMap fun (a, b) => blocks 16 a b

/-- the bits of both, if they agree -/
def meet (p b : AB) : Option AB :=
  if (p.v ^^^ b.v) &&& p.k &&& b.k != 0 then none else some ⟨(p.v &&& p.k) ||| (b.v &&& b.k), p.k ||| b.k⟩

/-- the pieces of the height -/
def piecesY (thr : List Nat) (b : AB) : List AB := (allBlocks thr).filterMap fun p => meet p b

/-- the values 0 and 1, and the blocks from 2^j to 2^(j+1) − 1 for j from 1 to 7 -/
def sizeBlocks : List AB := [⟨0, 0xFF⟩, ⟨1, 0xFF⟩] ++ (List.range 7).map fun j => ⟨(1 <<< (j + 1)).toUInt8, (0xFF <<< (j + 1)).toUInt8⟩

/-- the pieces of the size or of the crouching flag -/
def piecesS (b : AB) : List AB := sizeBlocks.filterMap fun p => meet p b

/-- the byte `i` into the pieces `ps`, when they cover every value that the state allows -/
def splitB (A : AS) (i : Nat) (ps : List AB) : List AS :=
  if ps.length > 1 && (SideRange.valsIn (A.getK i) 0 255).all (fun v => ps.any fun p => SideRange.memB p v) then ps.map (A.setK i) else [A]

/-- the routine of the block buffer's address was called by the block buffer's routine: the return address on the stack -/
def fromBBC (P : HP) (A : AS) : Bool :=
  let lo := A.getK (0x100 + (A.s + 1).toNat)
  let hi := A.getK (0x100 + (A.s + 2).toNat)
  lo.isK && hi.isK && lo.v == (P.bbCall + 2).toUInt8 && hi.v == ((P.bbCall + 2) >>> 8).toUInt8

/-- `A` and `Y` into their values -/
def splitAY (A : AS) : List AS :=
  (SideRange.valsIn A.a 0 255).flatMap fun v => (SideRange.valsIn A.y 0 255).map fun w => { A with a := AB.known v, y := AB.known w }

/-- in the player's collision routine -/
def inZ (P : HP) (pc : UInt16) : Bool := decide (P.zLo ≤ pc) && decide (pc < P.zHi)

/-- in the head's collision and the bumped block's routines -/
def inHC (sy : Syms) (pc : UInt16) : Bool := decide (sy.PlayerHeadCollision ≤ pc) && decide (pc < sy.BlockObjectsCore)

/-- **The split**: at a load of the player's height (`LDA zp`) in his collision routine, the row's byte forgotten and the height into the blocks between
the heights the routine compares it with; with `sz`, at a load of the size or of the crouching flag in that routine, the byte into `sizeBlocks`; at the two
`ADC abs,Y` of the block buffer's routines (the second only when called by the first), and at an `ADC abs,Y` of the collision routine or of the head's collision
whose `A` has its high bits known, `A` and `Y` into their values; at a load of the row's byte with few unknown bits in the collision routine, the head's
collision or at `ErACM`, that byte into its values; at the block buffer's routine, the row's byte forgotten; after the collision routine, the height and the
row's byte forgotten; elsewhere `SideLoop.spL` -/
def spH (sy : Syms) (P : HP) (sz : Bool) (E : Env) (A : AS) : List AS :=
  let op := SideRange.opA E A
  if inZ P A.pc && op == 0xA5 && (SideRange.zop E A).toNat == P.yI then splitB (A.setK P.rowI AB.top) P.yI (piecesY P.thr (A.getK P.yI))
  else if sz && inZ P A.pc && (op == 0xAD || op == 0xAE || op == 0xAC) && ((SideRange.opnd E A &&& 0x7FF).toNat == P.psI ||
      (SideRange.opnd E A &&& 0x7FF).toNat == P.csI) then
    splitB A (SideRange.opnd E A &&& 0x7FF).toNat (piecesS (A.getK (SideRange.opnd E A &&& 0x7FF).toNat))
  else if (A.pc == P.bbAdc && !(A.a.isK && A.y.isK) && decide (SideRange.nUnk A.a + SideRange.nUnk A.y ≤ 10)) ||
      (A.pc == P.gbAdc && !(A.a.isK && A.y.isK) && decide (SideRange.nUnk A.a + SideRange.nUnk A.y ≤ 6) && fromBBC P A) ||
      (op == 0x79 && A.y.isK && !A.a.isK && A.a.k &&& 0xF0 == 0xF0 && (inZ P A.pc || inHC sy A.pc)) then splitAY A
  else if (op == 0xA4 || op == 0xA5 || op == 0xA6) && (SideRange.zop E A).toNat == P.rowI && !(A.getK P.rowI).isK && decide (SideRange.nUnk (A.getK P.rowI) ≤ 4) &&
      (inZ P A.pc || inHC sy A.pc || A.pc == sy.ErACM) then
    splitB A P.rowI ((SideRange.valsIn (A.getK P.rowI) 0 255).map AB.known)
  else if A.pc == P.bbc then [A.setK P.rowI AB.top]
  else if A.pc == P.ret then [(A.setK P.yI AB.top).setK P.rowI AB.top]
  else SideLoop.spL sy E A

/-! ## The places where the field stays asked, and the test -/

/-- **The places where the field `bKeep` stays asked by this walk**, for a program: a store through a pointer (`STA (zp),Y`) but the area parser's store of
a column, the head's store and the store of `CheckTopOfBlock`, and but the places `ex` -/
def residH (P : HP) (ex : List UInt16) (pc : UInt16) (op : UInt8) : Bool :=
  PoleNear.residB P.near pc op && pc != P.hSt && pc != P.tSt && !ex.contains pc

/-- **What the walk asks at a state**: nothing at the area parser's store of a column; elsewhere `PoleNear.missT` for `B` or a place of `residH` -/
def okH (P : HP) (ex : List UInt16) (E : Env) (A : AS) : Bool :=
  A.pc == P.near.store || PoleNear.missT P.near.bI E A || residH P ex A.pc (SideRange.opA E A)

/-! ## The search and the table: no part of the proof -/

/-- in the player's collision routine or a routine it called: the return address of its call is on the stack (no part of the proof) -/
def inPBC (P : HP) (A : AS) : Bool :=
  (List.range 31).any fun d =>
    let lo := A.getK (0x100 + (A.s + 1 + d.toUInt8).toNat)
    let hi := A.getK (0x100 + (A.s + 2 + d.toUInt8).toNat)
    lo.isK && hi.isK && lo.v == (P.ret - 1).toUInt8 && hi.v == ((P.ret - 1) >>> 8).toUInt8

/-- **The table's key**: `PoleNear.keyN`; in the player's collision routine and the routines it calls also the bits of `B`'s row (`rowB`) of the row's byte and, in the
routine and in the block buffer's routine, what the state knows of the height; in the block buffer's routine also `X`, `Y` and the adders' offset's byte. No part of
the proof. -/
def keyH (sy : Syms) (se : UInt16) (P : HP) (sz : Bool) (S : FrameKeep.Spot) (G : Guard) (A : AS) : Nat :=
  let k0 := PoleNear.keyN sy se S G A
  let k0 := if sz && decide (P.zLo ≤ A.pc) && decide (A.pc ≤ P.hJsr) then (k0 * 65536 + SideLoop.numB (A.getK P.psI)) * 65536 + SideLoop.numB (A.getK P.csI)
    else k0
  if !inPBC P A then k0 * 2 else
  let b2 := A.getK P.rowI
  let iz := inZ P A.pc
  let inB := (decide (P.bLo ≤ A.pc) && decide (A.pc ≤ P.bHi)) || (decide (P.gLo ≤ A.pc) && decide (A.pc ≤ P.gHi))
  let b6 := A.getK P.ptrI
  let k1 := ((k0 * 65536 + SideLoop.numB ⟨b2.v &&& P.rowB, b2.k &&& P.rowB⟩) * 65536 + (if iz || inB then SideLoop.numB (A.getK P.yI) else 0)) * 4 +
    (b6.k &&& 0x80).toNat / 64 + (b6.v &&& b6.k &&& 0x80).toNat / 128
  let k2 := if inB then ((k1 * 65536 + SideLoop.numB A.x) * 65536 + SideLoop.numB A.y) * 65536 + SideLoop.numB (A.getK P.ofsI) else k1
  k2 * 2 + 1

/-- the cut of the walk: none (`[]`), as in `PoleUncut`; the search may take the cut of `FrameKeep` (`FrameKeep.ctlI`) to compare -/
def cutOf (sy : Syms) (cut : Bool) : List Nat := if cut then FrameKeep.ctlI sy else []

/-- the search of the whole frame from the two states of a frame's start (`PoleOffset.startO`), with `SideRange`'s table, the split `spH`, `SideAcross.fixP`
after each step and the test `ok`; with the splits of the size and the crouching flag its table keeps those two bytes too (no part of the proof) -/
def searchH (sy : Syms) (m0 : Machine) (cut sz : Bool) (ok : AS → Bool) (cap : Nat) : SideAcross.St × Bool :=
  let S := FrameKeep.spotOf sy m0
  let G := PoleOffset.guardO sy m0
  let E := PipeEntryRule.envOf m0
  let P := hpOf sy m0
  let key := keyH sy (PoleNear.shufE sy m0) P sz S G
  let keep := if sz then SideRange.zKeep ++ [P.psI, P.csI] else SideRange.zKeep
  let X := [PoleOffset.startO sy m0 false, PoleOffset.startO sy m0 true].foldl (SideRange.routeB S G keep key) {}
  SideAcross.searchI S G E key (aRows E).toArray (spH sy P sz E) ok (cutOf sy cut) keep SideRange.zKeep [(PoleOffset.sI sy m0, 0xFE)]
    SideRange.wLim cap { P := { X } }

/-- whether the walk splits the size and the crouching flag in the collision routine (`spH`) -/
def szH : Bool := true

/-- **The walk's table** -/
def cfgH (sy : Syms) (m0 : Machine) : SideRange.CfgR :=
  let S := FrameKeep.spotOf sy m0
  let G := PoleOffset.guardO sy m0
  let E := PipeEntryRule.envOf m0
  let P := hpOf sy m0
  let key := keyH sy (PoleNear.shufE sy m0) P szH S G
  let q := FrameKeep.tableOfKW key (searchH sy m0 true szH (okH P [] E) 1000000000).1.P.X
  { E, ops := (aRows E).toArray, S, G, t := q.1, kl := q.1.map knownOf, idx := q.2.1, cut := q.2.2, key, W := SideRange.wLim,
    sp := spH sy P szH E, ok := okH P [] E }

/-- **The check on the ROM**: the walk up to the first store of the routine, the mode or the task by its address (`SideAcross.walkP` with the cut of
`FrameKeep`) from every piece of every state of the table and from the two states of a frame's start -/
def hCheck (sy : Syms) (m0 : Machine) : Bool :=
  let C := cfgH sy m0
  SideAcross.tableOKP C (FrameKeep.ctlI sy) FrameKeep.fuelK && SideAcross.walkP C (FrameKeep.ctlI sy) FrameKeep.fuelK (PoleOffset.startO sy m0 false) &&
    SideAcross.walkP C (FrameKeep.ctlI sy) FrameKeep.fuelK (PoleOffset.startO sy m0 true)

/-- the search's failures and the table's size, for a program (no part of the proof) -/
def hFails (sy : Syms) (m0 : Machine) : Nat × List (Nat × Nat) × Nat :=
  let R := (searchH sy m0 true szH (okH (hpOf sy m0) [] (PipeEntryRule.envOf m0)) 1000000000).1.P
  (R.X.fails, R.X.failPcs.toList, R.X.done.size)

/-! ## The splits cover every machine -/

theorem memB_mem' {b : AB} {x : UInt8} (h : SideRange.memB b x = true) : b.mem x := beq_iff_eq.1 h

theorem cov_splitB {E : Env} {F : Nat × UInt8} {A : AS} {m : Machine} (hs : Sim E F A m) {i : Nat} (hi : i < 2048) (ps : List AB) :
    ∃ B ∈ splitB A i ps, Sim E F B m ∧ B.k = A.k := by
  unfold splitB
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hv := SideRange.mem_valsAll (hs.ram i hi)
    obtain ⟨p, hp, hm⟩ := List.any_eq_true.1 (List.all_eq_true.1 hc.2 _ hv)
    exact ⟨A.setK i p, List.mem_map.2 ⟨p, hp, rfl⟩, PipeEntryRule.sim_setK' hs (memB_mem' hm), rfl⟩
  · exact ⟨A, List.mem_singleton_self _, hs, rfl⟩

theorem cov_splitAY {E : Env} {F : Nat × UInt8} {A : AS} {m : Machine} (hs : Sim E F A m) : ∃ B ∈ splitAY A, Sim E F B m ∧ B.k = A.k :=
  ⟨{ A with a := AB.known m.a, y := AB.known m.y },
    List.mem_flatMap.2 ⟨m.a, SideRange.mem_valsAll hs.a, List.mem_map.2 ⟨m.y, SideRange.mem_valsAll hs.y, rfl⟩⟩,
    { hs with a := TaintRun.mem_known_self _, y := TaintRun.mem_known_self _ }, rfl⟩

/-- **The split covers every machine** -/
theorem cov_spH (sy : Syms) (P : HP) (hy : P.yI < 2048) (hr : P.rowI < 2048) (sz : Bool) {E : Env} {F : Nat × UInt8} : Cov E F (spH sy P sz E) := by
  intro A m hs
  unfold spH
  dsimp only
  split
  · obtain ⟨B, h1, h2, h3⟩ := cov_splitB (PipeEntryRule.sim_setK' (d := P.rowI) hs (TaintRun.mem_top _)) hy (piecesY P.thr (A.getK P.yI))
    exact ⟨B, h1, h2, h3⟩
  · split
    · exact cov_splitB hs (PipeTransitionAll.mask_lt _) _
    · split
      · exact cov_splitAY hs
      · split
        · exact cov_splitB hs hr _
        · split
          · exact ⟨_, List.mem_singleton_self _, PipeEntryRule.sim_setK' hs (TaintRun.mem_top _), rfl⟩
          · split
            · exact ⟨_, List.mem_singleton_self _, PipeEntryRule.sim_setK' (PipeEntryRule.sim_setK' hs (TaintRun.mem_top _)) (TaintRun.mem_top _), rfl⟩
            · exact SideLoop.cov_spL sy A m hs

/-! ## On the ROM: one frame, and the frames up to the touch's frame -/

/-- **The places where the field `bKeep` stays asked after this walk**, at the instruction `k` of the frame of `M` with the input `i`: a place of
`PoleNear.ResidB` but the head's store and the store of `CheckTopOfBlock`, and these two on a frame that does not start with `PoleOffset.InvS` or after the
frame's first store of the routine, the mode or the task by its address -/
def ResidH (sy : Syms) (m0 : Machine) (M : Machine) (i : UInt8) (k : Nat) : Prop :=
  PoleNear.ResidB sy m0 (trace M i k) ∧
    (((trace M i k).pc ≠ (hpOf sy m0).hSt ∧ (trace M i k).pc ≠ (hpOf sy m0).tSt) ∨ ¬ PoleOffset.InvS sy m0 M ∨
      ∃ j, j < k ∧ FrameKeep.CtlStore sy (trace M i j) = true)

theorem residH_old {m0 M : Machine} {i : UInt8} {k : Nat} (h : ResidH sy m0 M i k) : PoleNear.ResidB sy m0 (trace M i k) := h.1

/-- at a place of `PoleNear.ResidB` away from `ResidH`, the walk's test asks the field's condition, the frame starts with `InvS`, and no instruction before
is a store of the routine, the mode or the task by its address -/
theorem of_not_residH {m0 M : Machine} {i : UInt8} {k : Nat} (hb : PoleNear.ResidB sy m0 (trace M i k)) (hr : ¬ ResidH sy m0 M i k) :
    residH (hpOf sy m0) [] (trace M i k).pc (opAt (trace M i k)) = false ∧ PoleOffset.InvS sy m0 M ∧
      ∀ j, j < k → FrameKeep.CtlStore sy (trace M i j) = false := by
  have hp : (trace M i k).pc = (hpOf sy m0).hSt ∨ (trace M i k).pc = (hpOf sy m0).tSt := by
    cases Classical.em ((trace M i k).pc = (hpOf sy m0).hSt) with
    | inl h => exact Or.inl h
    | inr h =>
      cases Classical.em ((trace M i k).pc = (hpOf sy m0).tSt) with
      | inl h' => exact Or.inr h'
      | inr h' => exact absurd ⟨hb, Or.inl ⟨h, h'⟩⟩ hr
  refine ⟨?_, ?_, ?_⟩
  · rcases hp with hp | hp <;> simp [residH, hp]
  · cases Classical.em (PoleOffset.InvS sy m0 M) with
    | inl h => exact h
    | inr h => exact absurd ⟨hb, Or.inr (Or.inl h)⟩ hr
  · intro j hj
    cases e : FrameKeep.CtlStore sy (trace M i j) with
    | false => rfl
    | true => exact absurd ⟨hb, Or.inr (Or.inr ⟨j, hj, e⟩)⟩ hr

section Frames
variable {m0 : Machine} {F : Nat × UInt8}

theorem cov_spHT : SideAcross.CovH (PipeEntryRule.envOf m0) F (fun _ => True) (spH sy (hpOf sy m0) szH (PipeEntryRule.envOf m0)) :=
  fun A m _ hs => cov_spH sy (hpOf sy m0) (PipeTransitionAll.mask_lt _) (Nat.lt_of_lt_of_le (UInt8.toNat_lt _) (by decide)) szH A m hs

/-- **One frame that starts with `PoleOffset.InvS`**: up to its first store of the routine, the mode or the task by its address, each instruction of the
frame but the parser's store of a column writes `B` through an index or a pointer only at a place of `residH` (a store through a pointer but the parser's and
the head's). `hc` is the check on the ROM; `hcl` is `CleanK` of `FrameKeep.guardE` on the instructions of the frame (the field `keep.cleanE`); `hkb` is
`PoleTileKeep.KeepB` on them (the field `keepB`) -/
theorem head_frame (hc : hCheck sy m0 = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m) (hS : PoleOffset.InvS sy m0 m)
    (hcl : ∀ j, (trace m i j).frame = m.frame → CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i j))
    (hkb : ∀ j, (trace m i j).frame = m.frame → PoleTileKeep.KeepB sy m0 (trace m i j)) :
    ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace m i j) = false) → (trace m i k).frame = m.frame → (trace m i k).pc ≠ (PoleBcol.bcOf sy m0).store →
      residH (hpOf sy m0) [] (trace m i k).pc (opAt (trace m i k)) = false → NoW (PoleBcol.bcOf sy m0).bI (trace m i k) := by
  intro k hx hf hpc hr
  cases hk : FrameKeep.CtlStore sy (trace m i k) with
  | true => exact PoleNear.noW_of_storesTo hk _
  | false =>
    simp only [hCheck, Bool.and_eq_true] at hc
    obtain ⟨⟨ht, hw0⟩, hw1⟩ := hc
    obtain ⟨b, hs⟩ := PoleOffset.sim_startO h0 hS
    have hs0 : Sim (PipeEntryRule.envOf m0) (m.frame, 2) (PoleOffset.startO sy m0 b) (trace m i 0) := { hs with pad := TaintRun.mem_top _ }
    have hw : SideAcross.walkP (cfgH sy m0) (FrameKeep.ctlI sy) FrameKeep.fuelK (PoleOffset.startO sy m0 b) = true := by
      cases b with
      | false => exact hw0
      | true => exact hw1
    have hx' : ∀ j, j ≤ k → storesTo (FrameKeep.ctlI sy) (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false := by
      intro j hj
      rcases Nat.lt_or_ge j k with h | h
      · exact hx j h
      · rw [show j = k by omega]; exact hk
    obtain ⟨B, hsB0, hok⟩ := PoleStair.ok_prefixH (C := cfgH sy m0) (H := fun _ => True) cov_spHT ht rfl rfl hw hs0
      (fun j hj => PoleOffset.cleanK_O (hcl j hj) (PoleOffset.noW_of_keepB (hkb j hj))) (fun _ _ => trivial) k hx' hf
    have hsB : Sim (PipeEntryRule.envOf m0) (m.frame, 2) B (trace m i k) := hsB0
    have hB : B.pc ≠ (PoleBcol.bcOf sy m0).store := by rw [← hsB.pc]; exact hpc
    have hop : SideRange.opA (PipeEntryRule.envOf m0) B = opAt (trace m i k) := by
      unfold PipeWrites.opAt SideRange.opA; rw [hsB.prg, hsB.mask, hsB.pc]
    have hok' : okH (hpOf sy m0) [] (PipeEntryRule.envOf m0) B = true := hok
    simp only [okH, Bool.or_eq_true, beq_iff_eq] at hok'
    rcases hok' with (h | h) | h
    · exact absurd h hB
    · exact PoleNear.noW_of_missT hsB h
    · rw [hsB.pc, ← hop] at hr
      rw [hr] at h
      cases h

/-- **On every frame up to the touch's frame that starts with `PoleOffset.InvS`**, up to its first store of the routine, the mode or the task by its
address: no store through an index or a pointer but the parser's store of a column writes `B` but at a place of `residH`. `hcK` is the check of the walk of
`FrameKeep` (every frame starts in control), `hc` the check of this file, `hkb` the field `keepB` -/
theorem head_frames {Sr : FrameKeep.RealRun} {a g : Nat} {seq : Nat → Machine} (hcK : FrameKeep.keepCheckOf sy m0 = true) (hc : hCheck sy m0 = true)
    (Fr : FrameKeep.Frames sy m0 Sr a g seq) (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    (hkb : ∀ n, n < Fr.ix g → ∀ k, PoleTileKeep.KeepB sy m0 (trace (Fr.all n) (Fr.inp n) k)) :
    ∀ n, n < Fr.ix g → PoleOffset.InvS sy m0 (Fr.all n) → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      (trace (Fr.all n) (Fr.inp n) k).frame = (Fr.all n).frame → (trace (Fr.all n) (Fr.inp n) k).pc ≠ (PoleBcol.bcOf sy m0).store →
      residH (hpOf sy m0) [] (trace (Fr.all n) (Fr.inp n) k).pc (opAt (trace (Fr.all n) (Fr.inp n) k)) = false →
      NoW (PoleBcol.bcOf sy m0).bI (trace (Fr.all n) (Fr.inp n) k) := by
  intro n hn hS
  obtain ⟨a1, _⟩ := Fr.all_start hcK hs0 h0 n hn
  exact head_frame (m := Fr.all n) (i := Fr.inp n) hc a1 hS (fun j _ => Fr.cleanE n hn j) (fun j _ => hkb n hn j)

end Frames

end Smbrta.PoleHead

namespace Smbrta.PoleNear

variable {sy : Syms}

/-- **The check of `PoleNear` from round 42**: the walk of `PoleStair` (`PoleStair.sCheck`, for the control byte), the walk with no cut
(`PoleUncut.uCheck`, for `B`) and the walk of this file (`PoleHead.hCheck`, for `B` at the head's store). In rounds 38 to 41 it was the first two, defined in
`PoleUncut` -/
def nCheck (sy : Syms) (m0 : Machine) : Bool := PoleStair.sCheck sy m0 && PoleUncut.uCheck sy m0 && PoleHead.hCheck sy m0

theorem nCheck_s {m0 : Machine} (h : nCheck sy m0 = true) : PoleStair.sCheck sy m0 = true := by
  simp only [nCheck, Bool.and_eq_true] at h
  exact h.1.1

theorem nCheck_u {m0 : Machine} (h : nCheck sy m0 = true) : PoleUncut.uCheck sy m0 = true := by
  simp only [nCheck, Bool.and_eq_true] at h
  exact h.1.2

theorem nCheck_h {m0 : Machine} (h : nCheck sy m0 = true) : PoleHead.hCheck sy m0 = true := by
  simp only [nCheck, Bool.and_eq_true] at h
  exact h.2

/-- the check from its parts: the first two (one private proof) and the walk of this file (another) -/
theorem nCheck_of {m0 : Machine} (h1 : (PoleStair.sCheck sy m0 && PoleUncut.uCheck sy m0) = true) (h2 : PoleHead.hCheck sy m0 = true) :
    nCheck sy m0 = true := by
  simp only [nCheck, Bool.and_eq_true] at h1 ⊢
  exact ⟨h1, h2⟩

end Smbrta.PoleNear
