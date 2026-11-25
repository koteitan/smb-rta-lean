import Theorems.EraseRange

/-!
# The sound routine's loops in the room's walks (round 38)

The room's walks (`LoopTime`) clamp the abstract state's last dot to 9,000 at the back jumps of the sound routine's code (`LoopTime.sndQ`), and the route asks
that each such back jump runs at dot 9,000 or earlier (the fields `roomLateS`, and the sound's half of `roomLateU`). The walk needs the clamp because three loops
of the music handler have no count that the walk knows:

* the search for the song's header shifts the music queue until a set bit: the walk takes the branch "the queue is not 0" with the queue not known, and keeps a
  piece where the shifted byte is known to be 0, which shifts for ever;
* the loop back of an ended song tests the victory music's bit of the event music's buffer with `AND #`; with the bit not known the walk again keeps a piece
  with the byte 0 at the header's search;
* square 1's fetch of its data loops while the byte read is 0, at an offset that the walk does not know.

Here the walk splits the state before three instructions (`sndSplit`):

* at the music handler's load of the event music's queue: the queue by its lowest set bit (`EraseRow.zsplitL`), so that each piece knows whether it is 0 and,
  if not, where its first set bit is;
* at the load of the event music's buffer where an ended song is tested: the buffer's victory bit (`splitBit`);
* at square 1's fetch: square 1's offset into its 256 values (`PipeEntryRule.splitAll`), so that each piece reads a known byte of the song (the walk knows the
  song's pointer from the music table of `RoomMusic`).

After the fetch's loop the search forgets the offset and the registers again (`forgetS`, `aidsS`), so that the pieces meet, and it runs the pieces through the
loop before it stores them (`advS`). With these pieces the walks (ii) and (iii) of `LoopTime` (`LoopTime.walkChkS`) need no clamp at all: on the frames that
are not `BufferRecords.U` the route asks no time (the field `roomLateS` is gone). Walks (i) and (iv) keep the clamp at `LoopTime.scrQ` (the field
`roomLateU`): with the clamp only at the screen update's loop, 2 states of walk (iv) wait for the sprite-0 flag into the next frame. Round 39: walks (i) and
(iv) take this split too and clamp only at the screen update's loop, at dot 7,500 (`SoundTime.walkChkU`, `LoopTime.scrL`).

There is no game data in this file: the places are found from the ROM's code through the symbols (`MusicHandler`, `HandleSquare1Music`) and the RAM names. Page:
`1-1/d-2-4-2-12-SoundLoops.md`.
-/

namespace Smbrta.SoundLoops

open TaintRun
open PipeTransitionAll (Names)
open ScreenPage (Places Aids)
open EraseSplit (SpentKeep)

/-! ## The split -/

/-- the places and bytes of the split -/
structure SndD where
  /-- the music handler's load of the event music's queue, and the queue -/
  mq : UInt16
  qI : Nat
  /-- the load of the event music's buffer where an ended song is tested, the buffer, and the victory music's bit -/
  eb : UInt16
  bI : Nat
  vb : UInt8
  /-- square 1's fetch, square 1's offset, and the place after the fetch's loop -/
  fs : UInt16
  sI : Nat
  fe : UInt16
  deriving Inhabited

/-- **The sound's pieces** before a step -/
def sndSplit (D : SndD) (A : AS) : List AS :=
  if A.pc == D.mq then EraseRow.zsplitL D.qI bitList A
  else if A.pc == D.eb then (if bitList.contains D.vb then splitBit D.bI D.vb A else [A])
  else if A.pc == D.fs then PipeEntryRule.splitAll D.sI A
  else [A]

section
variable {E : Env} {F : Nat × UInt8}

theorem cov_sndSplit {D : SndD} (hq : D.qI < 2048) (hb : D.bI < 2048) (hs : D.sI < 2048) : Cov E F (sndSplit D) := by
  intro A m hA
  unfold sndSplit
  split
  · exact EraseRow.cov_zsplitL hq bitList (fun _ h => h) A m hA
  · split
    · split
      · rename_i h
        exact cov_bit hb (List.elem_iff.1 h) A m hA
      · exact ⟨A, List.mem_singleton.2 rfl, hA, rfl⟩
    · split
      · exact PipeEntryRule.cov_all hs A m hA
      · exact ⟨A, List.mem_singleton.2 rfl, hA, rfl⟩

theorem spent_splitAll (d : Nat) : SpentKeep (PipeEntryRule.splitAll d) := by
  intro A
  unfold PipeEntryRule.splitAll
  have key : ∀ (L : List UInt8) (l : List AS), (∀ C ∈ l, C.spent = A.spent) → ∀ B ∈ L.foldl (fun l b => l.flatMap (splitBit d b)) l, B.spent = A.spent := by
    intro L
    induction L with
    | nil => exact fun l h => h
    | cons b L ih =>
      intro l hl
      apply ih
      intro C hC
      obtain ⟨C0, h0, h1⟩ := List.mem_flatMap.1 hC
      rw [EraseRow.spent_splitBit d b C0 C h1]
      exact hl C0 h0
  exact key bitList [A] (fun C hC => by rw [List.mem_singleton.1 hC])

theorem spent_sndSplit (D : SndD) : SpentKeep (sndSplit D) := by
  intro A B hB
  unfold sndSplit at hB
  split at hB
  · exact EraseRow.spent_zsplitL D.qI bitList A B hB
  · split at hB
    · split at hB
      · exact EraseRow.spent_splitBit D.bI D.vb A B hB
      · rw [List.mem_singleton.1 hB]
    · split at hB
      · exact spent_splitAll D.sI A B hB
      · rw [List.mem_singleton.1 hB]

/-- a split with bounds, then a split without -/
theorem covF_then {f g : AS → List AS} (hf : EraseRange.CovF E F f) (hg : Cov E F g) : EraseRange.CovF E F (fun A => (f A).flatMap g) := by
  intro A m hA hl
  obtain ⟨B, hB, hsB, hkB⟩ := hf A m hA hl
  obtain ⟨C, hC, hsC, hkC⟩ := hg B m hsB
  exact ⟨C, List.mem_flatMap.2 ⟨B, hB, hC⟩, hsC, hkC.trans hkB⟩

theorem spent_then {f g : AS → List AS} (hf : SpentKeep f) (hg : SpentKeep g) : SpentKeep (fun A => (f A).flatMap g) := by
  intro A C hC
  obtain ⟨B, hB, h⟩ := List.mem_flatMap.1 hC
  rw [hg B C h, hf A B hB]

end

/-! ## The places on the ROM -/

/-- the first place from `a` on, within `n` bytes, with the bytes `op`, `lo`, `hi`, `nx` -/
def findAbs (m0 : Machine) (a : UInt16) (op lo hi nx : UInt8) : Nat → UInt16
  | 0 => a
  | n + 1 => if romByte m0 a == op && romByte m0 (a + 1) == lo && romByte m0 (a + 2) == hi && romByte m0 (a + 3) == nx then a else findAbs m0 (a + 1) op lo hi nx n

/-- the first place from `a` on, within `n` bytes, with the bytes `op1`, `z`, `op2`, `z` -/
def findPair (m0 : Machine) (a : UInt16) (op1 z op2 : UInt8) : Nat → UInt16
  | 0 => a
  | n + 1 => if romByte m0 a == op1 && romByte m0 (a + 1) == z && romByte m0 (a + 2) == op2 && romByte m0 (a + 3) == z then a else findPair m0 (a + 1) op1 z op2 n

/-- the target of a relative branch at `a` -/
def brTarget (m0 : Machine) (a : UInt16) : UInt16 :=
  let off := romByte m0 (a + 1)
  a + 2 + off.toUInt16 - (if 0x80 ≤ off then 256 else 0)

/-- **The split's places on the ROM**: the music handler's first instruction (the load of the event music's queue); the `LDA abs` of the event music's buffer
followed by a `CMP #` (where an ended song is tested), and the operand of the `AND #` after it (the victory music's bit); in square 1's music code the `LDY zp`
of its offset followed by the `INC zp` of it (the fetch), and the target of the `BNE` after it (the end of the fetch's loop) -/
def sndData (sy : Syms) (nm : Names) (m0 : Machine) : SndD :=
  let bA := nm.ad "EventMusicBuffer"
  let eb := findAbs m0 sy.MusicHandler 0xAD bA.toUInt8 (bA >>> 8).toUInt8 0xC9 (sy.HandleSquare1Music - sy.MusicHandler).toNat
  let sz := (nm.ad "MusicOffset_Square1").toUInt8
  let fs := findPair m0 sy.HandleSquare1Music 0xA4 sz 0xE6 (sy.HandleTriangleMusic - sy.HandleSquare1Music).toNat
  { mq := sy.MusicHandler, qI := RoomMusic.emq nm, eb, bI := RoomMusic.ix nm "EventMusicBuffer",
    vb := romByte m0 (PipeEntryRule.findOp m0 eb 0x29 16 + 1), fs, sI := RoomMusic.ix nm "MusicOffset_Square1",
    fe := brTarget m0 (PipeEntryRule.findOp m0 fs 0xD0 16) }

theorem sndData_idx (sy : Syms) (nm : Names) (m0 : Machine) :
    (sndData sy nm m0).qI < 2048 ∧ (sndData sy nm m0).bI < 2048 ∧ (sndData sy nm m0).sI < 2048 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [sndData, RoomMusic.emq, RoomMusic.ix] <;> exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- the whole split of the room's walks: `EraseRange.splitD`, then `sndSplit`. It takes its data, so that a walk computes the places once -/
def splitS (d : EraseRange.SplitD) (D : SndD) (A : AS) : List AS := (EraseRange.splitD d A).flatMap (sndSplit D)

/-- the split on the ROM -/
abbrev splitR (sy : Syms) (nm : Names) (m0 : Machine) : AS → List AS :=
  splitS (EraseRange.splitData sy m0 (ScreenPage.placesR sy nm m0)) (sndData sy nm m0)

theorem covF_splitR (sy : Syms) (nm : Names) (m0 : Machine) (E : Env) (F : Nat × UInt8) : EraseRange.CovF E F (splitR sy nm m0) :=
  covF_then (EraseRange.covF_splitRom sy m0 _ E F)
    (cov_sndSplit (sndData_idx sy nm m0).1 (sndData_idx sy nm m0).2.1 (sndData_idx sy nm m0).2.2)

theorem spent_splitR (sy : Syms) (nm : Names) (m0 : Machine) : SpentKeep (splitR sy nm m0) :=
  spent_then (EraseRange.spent_splitRom sy m0 _) (spent_sndSplit _)

/-- **What the search forgets after the fetch's loop**: square 1's offset (with `EraseRange.forgetV`) and the registers (`forgetS`) -/
def forgetS (sy : Syms) (nm : Names) (m0 : Machine) (Z : Aids) : List (UInt16 × List Nat) :=
  EraseRange.forgetV sy m0 Z (ScreenPage.placesR sy nm m0) ++ [((sndData sy nm m0).fe, [(sndData sy nm m0).sI])]

/-- **Where the search runs the pieces on** (no part of the proof): `EraseRange.advAt`, and the fetch's loop, so that the pieces of square 1's offset are
stored only after the loop, where the offset is forgotten -/
def advS (sy : Syms) (nm : Names) (m0 : Machine) : List UInt16 :=
  let D := sndData sy nm m0
  EraseRange.advAt sy m0 (ScreenPage.placesR sy nm m0) ++ (List.range (D.fe - D.fs).toNat).map fun j => D.fs + j.toUInt16

/-- the aids with the registers forgotten after the fetch's loop -/
def aidsS (sy : Syms) (nm : Names) (m0 : Machine) (Z : Aids) : Aids :=
  { Z with cutAY := Z.cutAY ++ [(sndData sy nm m0).fe], regs := Z.regs ++ [(sndData sy nm m0).fe] }

end Smbrta.SoundLoops
