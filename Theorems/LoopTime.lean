import Theorems.ReadTiles
import Theorems.SideRead
import Theorems.SizeKeep
import Theorems.HeadSide
import Theorems.SoundTime
import Theorems.ChainColour
import Theorems.ChainEnd

/-!
# The time of the room's frames from the loops' back jumps

Round 29 (`RoomLate`) proved the time (`SiteParts.Late`) on the room's frames that are not `BufferRecords.U` from one field: each instruction of the sound
routine's code runs at dot `RoomLate.sndDot` (9,000) or earlier (`roomLateS`). On the frames `U` (the room's first frame and the frames after a frame that starts
with the control of the screen's buffers at 6) it kept the whole of `Late` (`roomLate`): there the walks from buffers that they do not know fail at the screen
update, whose loop over the buffer's records has no count that the walk knows.

The walk's time grows for ever only on a loop whose count the walk does not know. Every loop of the code goes back: it has an instruction that branches or jumps
to an address at or before its own (`backJ`). So the walk needs the clamp only at those instructions. Here the walks of `RoomLate` (generalised in round 30 to a
clamp at the instructions that a predicate on the program counter picks) clamp the last dot to `sndDot` only at

* `sndQ`: the back jumps of the sound routine's code (from `SoundEngine` on in the ROM), on the frames that are not `U`;
* `scrQ`: these, and the back jumps of the screen update's loop over the records (from `RepeatByte` to the end of `UpdateScreen`'s test), on the frames `U`.

The four walks of `BufferRecords.recCheck` are all walked with the time (`recCheckB`): (ii) and (iii) from the buffers' patterns with `sndQ`, (i) and (iv) from
buffers that the walk does not know with `scrQ`. So `loop_sites_of_rows` asks no `Late` at all: on the frames `U` it asks `LateS scrQ`, on the others `LateS sndQ`.
The predicate is found from the ROM's bytes at the program counter; it has no address of its own.

The coin's erase (`SiteParts.Erase`: the `STA (zp),Y` that erases a coin writes in the block buffers). At the erase the walks know the pointer's high byte, the
block buffers' page, but neither its low byte nor Y (the row's offset): the walk's `ADC` gives a result only when every bit of both values is known, and the
player's position is not known. So the walks prove that the erase writes in the RAM, at or past the block buffers' start (`eraseOK`, `erase_of_ok`), and the
route asks only that it writes below their end (`EraseEnd`).

Round 31: the four walks split the state before the add of the pointer's low byte (`EraseSplit.splitK` at `EraseSplit.adcAt`, the walk `EraseSplit.walkK`), and the
search keeps the two block buffers apart (`EraseSplit.ptrKey`). Then at the erase through a pointer into the first block buffer the walk knows the low byte at most
15 (the column), and with `Y` at most 255 the erase is below the block buffers' end (`eraseOK2`, `erase_of_ok2`). The route asks `EraseEnd` only of an erase whose
pointer is at or past the second block buffer's start (`EraseTwo`).

Round 32: the walks also split the player's height in the collision routine, with bits 1 to 7 of the size known at each frame's start (`knownS`, from
`SizeKeep.byte_all` in the frames' induction) and the crouch byte split (`EraseRow`). Then they know `Y` at every erase, and the erase is below the block
buffers' end for every pointer (`eraseOK4`, `erase_of_ok4`): the route asks nothing of the erase.

Round 34: the walks also check at every state that its step writes no byte of the block buffers but the coin's erase with the accumulator 0
(`ReadTiles.keepOKB`), and at the block buffer routine's read that the address is in the block buffers (`readInOK`, with the bound of `Y` from
`EraseRange.xferY`). The frames' induction carries the tiles of the block buffers (`RoomMap.TilesIn`) from the room's first control (`RoomMap.tiles_of_rows`)
through every instruction (`ReadTiles.frameVI`): the route asks only the head's half of `SiteParts.Read` (`ReadTiles.ReadH`). And the walks' step has a
fifth piece at the side pipe's read of the position (`EraseRange.pstepX`), and two more checks (`SideRead.xChk`): a frame that reads the position ends with
another routine than the player's (`SideRead.no_xAt`), so the route asks `Xbit` only on the entering frame.

Round 38: the walks (ii) and (iii), from the buffers' patterns, split the music handler's state where its loops need it (`SoundLoops`: the music queue by its
lowest set bit, the victory bit of the event music's buffer, square 1's offset by its values) and clamp nowhere (`walkChkS`, `noQ`). So on the frames that are
not `U` the route asks no time at all (the field `roomLateS` is gone). Walks (i) and (iv) keep the clamp at `scrQ`: with the clamp only at the screen update's
loop, the walk's bound after the sound routine and the timers passes the dot where the sprite-0 flag is set, and the walk waits a frame. Walk (iii) is checked
in two halves of the patterns (`walk3H`), so that the private proof builds them at the same time. Page: `1-1/d-2-4-2-12-SoundLoops.md`.

Round 39: the walks (i) and (iv) also walk the sound routine with the music handler's split and no clamp there, and clamp the last dot only at the back jumps
of the screen update's loop (`scrL`), to `SoundTime.scrDot` = 7,500 (`SoundTime.walkChkU`). With the clamp at 9,000 there the walk's bound after the sound
routine and the timers passes the dot where the sprite-0 flag is set; at 7,500 the bound at the wait is 17,697 at most. So on the frames `U` the route asks only
that the screen update's loop's back jumps run at dot 7,500 or earlier (`LateS scrL scrDot`): nothing of the sound routine, but more of the screen update's loop
than before (7,500 in place of 9,000). Page: `1-1/d-2-4-2-13-SoundTime.md`.

Round 42: walk (iii), the walk of a chain's first frame (a frame from the control at 6 after a frame from 0), ends in a class (`walk3B`, `rec_frame3B`): with the
control at 0 in a pattern of `L` (the patterns of its ends join `L`, and walk (ii) takes the next frame), with the control at 6 in a pattern of `M6` (the first
buffer's offset and the second buffer's records), or with another routine (`ChainRecords.fin0R`; the walks (i) and (ii) too). The walks (vi) (`walk6B`,
`rec_frame6B`, from the patterns of `M6` with the offset below `ChainRecords.offTop`; the offset kept apart, `Off` checked) and (vii) (`walk7B`, `rec_frame7B`,
from the others; `Off` from the field `roomOff₆`) take a chain's second frame from `M6`, with every read through every pointer and the time checked, with no
clamp. `recCheckB`'s last argument is the pair `(L6, M6)`. So `loop_sites_of_rows` asks `roomLateU` and `roomReads` only on the frames `ChainRecords.U2` (the
room's first frame and the frames after two frames from 6), and `Off` only from a chain's third frame on and on a chain's second frame whose offset at its start
is `offTop` or more. Walk (iii)'s search keeps the first free bytes of the patterns of `L6` apart (`ChainRecords.zOF`). `walkChkT` (the table's threshold) is
measured only. Page: `1-1/d-2-4-2-14-ChainRecords.md`.

Round 44: the patterns of `L6` and `M6` hold the game timer's counter when the end knows it (`ChainTimer.gtI`), and the searches of the walks (iii) and (vi)
keep it apart (`ChainTimer.zOFT`). A chain's next frame does not write the timer's record again, so no pattern of `M6` has its offset above 48, and the walk
(vi) proves `Off` from every pattern of `M6`. The walk (vi) is `walk3B` from the patterns of `M6` (`walk6H`, in parts, `partsOf`): it
ends in a class too, `L` (the control at 0; its patterns `N0` join `L`) or `N6` (the control at 6, a chain's third frame), and the walk (viii) takes a
chain's third frame from `N6` with every read through every pointer and the time checked. The walk (vii) is not part of `recCheckB` any more (measured only).
So `loop_sites_of_rows` asks `Off` only from a chain's third frame on, and the time and the reads through the screen update's pointer only on the frames
`ChainTimer.U3` (the room's first frame and the frames after three frames from 6). `recCheckB`'s last argument is the triple `(L6, M6, N6)`. Page:
`1-1/d-2-4-2-15-ChainTimer.md`.

Round 44, the frame counter (`ChainColour`): the patterns hold the frame counter's low three bits when the end knows them, and the walks (ii), (iii), (vi)
and (viii) (`walkChkS`) split the pause byte's bit 0 at its loads and the frame counter at the handler's increment, and keep only its low three bits at the next instruction
(`ChainColour.splitC`). The walk (viii) is `walk8C` (in parts, `walk8H`, `rec_frame8C`): it proves `Off` at every instruction where the state does not know
the control at 6. `gen-proofs` puts the patterns of `N6` with the same kept bytes into one (their common bytes), so each start is walked once. So `loop_sites_of_rows` asks `Off` on a chain's third
frame only where the control is 6 (after a coin taken in that frame), and from a chain's fourth frame on. `walk8B` (no `Off` checked) is measured only.
Page: `1-1/d-2-4-2-16-ChainColour.md`.

Round 46 (`ChainEnd`): the walk (viii) ends in a class too (`walk8E`, `rec_frame8E`): with the control at 0 in a pattern of `L` (the patterns of its ends, `P0`,
join `L`, and the walk (ii) takes the next frame), with the control at 6, or with another routine. Its search keeps the first free bytes of the patterns of
`L6 ++ M6 ++ N6` apart too (`ChainEnd.zOTE`), and `gen-proofs` merges the patterns of `N6` only where these bytes agree too, so that each still knows the
first buffer's record headers. So `loop_sites_of_rows` asks the time and the reads through the screen update's pointer only on the frames `ChainEnd.U4`: the
room's first frame, a chain's fourth frame and later ones, and the frame after a chain of four or more. `walk8C` (no class at its end) is measured only.
Page: `1-1/d-2-4-2-17-ChainEnd.md`.

There is no game data in this file. Page: `1-1/d-2-4-2-4-LoopTime.md`.
-/

namespace Smbrta.LoopTime

open PipeTransition (frame)
open PipeTransitionAll (Names go)
open TaintRun
open PipeEntryRule (trace frame_trace nxt)
open ScreenPage (Places SiteOK PlacesOK CfgS Aids RoomCond clampS weaken coverS startsR writeAddr)
open RoomPause (Reg pstep Ph InCls)
open SiteParts (Late Off)
open RoomLate (LateS timeOK late_of_time RestS sndDot fixCuts chkT siteOK_of_T)
open SideRead (stAtOf rtOK wsetOK finX XInv xinv_step xinv_stop xinv_zero no_xAt xChk xFacts)

/-! ## The loops' back jumps -/

/-- **A back jump**: the instruction at `pc` in the ROM is a relative branch with a negative offset, or a `JMP` to an address at or before `pc` -/
def backJ (m0 : Machine) (pc : UInt16) : Bool :=
  let op := romByte m0 pc
  (op &&& 0x1F == 0x10 && decide (0x80 ≤ romByte m0 (pc + 1))) ||
    (op == 0x4C && decide ((romByte m0 (pc + 1)).toUInt16 ||| ((romByte m0 (pc + 2)).toUInt16 <<< 8) ≤ pc))

/-- the back jumps of the sound routine's code (from `SoundEngine` on in the ROM): the sound routine's loops -/
def sndQ (sy : Syms) (m0 : Machine) (pc : UInt16) : Bool := decide (sy.SoundEngine ≤ pc) && backJ m0 pc

/-- the back jumps of the sound routine's code and of the screen update's loop over the buffer's records (from `RepeatByte` to the end of `UpdateScreen`'s test of
the next record) -/
def scrQ (sy : Syms) (m0 : Machine) (pc : UInt16) : Bool :=
  sndQ sy m0 pc || (decide (sy.RepeatByte ≤ pc) && decide (pc < sy.UpdateScreen + 16) && backJ m0 pc)

/-- round 39: the back jumps of the screen update's loop over the buffer's records only (from `RepeatByte` to the end of `UpdateScreen`'s test of the next
record). The walks (i) and (iv) clamp only here, to `SoundTime.scrDot` (the field `roomLateU`) -/
def scrL (sy : Syms) (m0 : Machine) (pc : UInt16) : Bool :=
  decide (sy.RepeatByte ≤ pc) && decide (pc < sy.UpdateScreen + 16) && backJ m0 pc

theorem lateS_snd {sy : Syms} {m0 m : Machine} {D : Nat} (h : LateS (scrQ sy m0) D m) : LateS (sndQ sy m0) D m := by
  intro hq
  apply h
  simp only [scrQ, hq, Bool.true_or]

/-- round 38: no program counter. The walks (ii) and (iii), from the buffers' patterns, clamp nowhere: with the splits of `SoundLoops` they know the counts of
the sound routine's loops -/
def noQ (_ : UInt16) : Bool := false

/-- with `noQ`, `LateS` asks nothing -/
theorem lateS_noQ (D : Nat) (m : Machine) : LateS noQ D m := fun h => absurd h (by simp [noQ])

/-! ## The coin's erase: the walk knows the pointer's page -/

/-- **The end of the coin's erase**: the `STA (zp),Y` that erases a coin writes below the end of the block buffers. The route asks this; the walk proves the rest
of `SiteParts.Erase` (the address is in the RAM, at or past the block buffers' start) -/
def EraseEnd (P : Places) (m : Machine) : Prop :=
  m.pc = P.erase → (writeAddr m &&& 0x7FF).toNat < P.bufLo + P.bufN

/-- the check at the erase: the pointer's high byte is known, its page with 510 bytes more is inside the RAM (2048 bytes), and it is at or past the block
buffers' start -/
def eraseOK (P : Places) (E : Env) (A : AS) : Bool :=
  A.pc != P.erase ||
    (let z := E.prg.get! ((A.pc + 1) &&& E.mask).toNat
     let h := A.getK ((z + 1).toUInt16 &&& 0x7FF).toNat
     h.isK && decide (h.v.toNat * 256 + 510 < 2048) && decide (P.bufLo ≤ (h.v.toUInt16 <<< 8).toNat) && decide (0x8000 ≤ A.pc + 1))

set_option maxRecDepth 20000 in
/-- a pointer from a low byte and a high byte at most 6: the value, checked for all 7 · 256 of them -/
theorem ptr_val : ∀ lo : Fin 256, ∀ hi : Fin 7,
    ((lo.val.toUInt8).toUInt16 ||| ((hi.val.toUInt8).toUInt16 <<< 8)).toNat = lo.val + 256 * hi.val := by
  decide

/-- **The page of an `STA (zp),Y`**: with the pointer's high byte `hi` at most 6, the address is below `0x800` and at least `256 · hi` -/
theorem addr_page (lo hi y : UInt8) (h : hi ≤ 6) :
    (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + y.toUInt16 < 0x800 ∧ hi.toUInt16 <<< 8 ≤ (lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + y.toUInt16 := by
  have hh : hi.toNat < 7 := by
    have := UInt8.le_iff_toNat_le.1 h
    have e : (6 : UInt8).toNat = 6 := rfl
    omega
  have hl : lo.toNat < 256 := UInt8.toNat_lt lo
  have hy : y.toNat < 256 := UInt8.toNat_lt y
  have hp := ptr_val ⟨lo.toNat, hl⟩ ⟨hi.toNat, hh⟩
  simp only [Nat.toUInt8, UInt8.ofNat_toNat] at hp
  have hs : (hi.toUInt16 <<< 8).toNat = 256 * hi.toNat := by
    rw [UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16]
    have e : (8 : UInt16).toNat % 16 = 8 := rfl
    rw [e, Nat.shiftLeft_eq]
    have : hi.toNat * 2 ^ 8 < 2 ^ 16 := by omega
    rw [Nat.mod_eq_of_lt this]
    omega
  have ha : ((lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + y.toUInt16).toNat = lo.toNat + 256 * hi.toNat + y.toNat := by
    rw [UInt16.toNat_add, hp, UInt8.toNat_toUInt16]
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · rw [UInt16.lt_iff_toNat_lt, ha]
    have e : (0x800 : UInt16).toNat = 2048 := rfl
    omega
  · rw [UInt16.le_iff_toNat_le, ha, hs]
    omega

theorem and7FF_of_lt (a : UInt16) (h : a < 0x800) : a &&& 0x7FF = a := by
  apply UInt16.toNat_inj.1
  rw [UInt16.toNat_and]
  have e : (0x7FF : UInt16).toNat = 2 ^ 11 - 1 := rfl
  rw [e, Nat.and_two_pow_sub_one_eq_mod]
  have h2 := UInt16.lt_iff_toNat_lt.1 h
  have e2 : (0x800 : UInt16).toNat = 2048 := rfl
  rw [e2] at h2
  exact Nat.mod_eq_of_lt h2

theorem and255 (x : UInt8) : x &&& 255 = x := by
  apply UInt8.toNat_inj.1
  rw [UInt8.toNat_and]
  have e : (255 : UInt8).toNat = 2 ^ 8 - 1 := rfl
  rw [e, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (UInt8.toNat_lt x)

/-- the value of a pointer from a low byte and a high byte at most 6, and of the pointer plus `Y` -/
theorem addr_val (lo hi y : UInt8) (h : hi ≤ 6) :
    (lo.toUInt16 ||| (hi.toUInt16 <<< 8)).toNat = lo.toNat + 256 * hi.toNat ∧
    ((lo.toUInt16 ||| (hi.toUInt16 <<< 8)) + y.toUInt16).toNat = lo.toNat + 256 * hi.toNat + y.toNat := by
  have hh : hi.toNat < 7 := by
    have := UInt8.le_iff_toNat_le.1 h
    have e : (6 : UInt8).toNat = 6 := rfl
    omega
  have hl : lo.toNat < 256 := UInt8.toNat_lt lo
  have hy : y.toNat < 256 := UInt8.toNat_lt y
  have hp := ptr_val ⟨lo.toNat, hl⟩ ⟨hi.toNat, hh⟩
  simp only [Nat.toUInt8, UInt8.ofNat_toNat] at hp
  refine ⟨hp, ?_⟩
  rw [UInt16.toNat_add, hp, UInt8.toNat_toUInt16]
  exact Nat.mod_eq_of_lt (by omega)

/-- **The second block buffer's erase** (round 31): an erase whose pointer is at or past the second block buffer's start (the middle of the block buffers) writes
below the block buffers' end. The route asks this; the walk with the split (`EraseSplit`) proves the rest of `SiteParts.Erase` -/
def EraseTwo (P : Places) (m : Machine) : Prop :=
  m.pc = P.erase → P.bufLo + P.bufN / 2 ≤ (RoomBlocks.ptrZ m (RoomBlocks.operand m) &&& 0x7FF).toNat → (writeAddr m &&& 0x7FF).toNat < P.bufLo + P.bufN

theorem eraseTwo_of_end {P : Places} {m : Machine} (h : EraseEnd P m) : EraseTwo P m := fun hp _ => h hp

/-- **The check at the erase** (round 31): `eraseOK`, and the pointer's high byte with the largest value of its low byte, plus 255 (the largest `Y`), is below the
block buffers' end, or the pointer's high byte with the smallest value of its low byte is at or past the second block buffer's start -/
def eraseOK2 (P : Places) (E : Env) (A : AS) : Bool :=
  eraseOK P E A &&
    (A.pc != P.erase ||
      (let z := E.prg.get! ((A.pc + 1) &&& E.mask).toNat
       let l := A.getK (z.toUInt16 &&& 0x7FF).toNat
       let h := A.getK ((z + 1).toUInt16 &&& 0x7FF).toNat
       decide (h.v.toNat * 256 + l.maxv.toNat + 255 < P.bufLo + P.bufN) || decide (P.bufLo + P.bufN / 2 ≤ h.v.toNat * 256 + l.minv.toNat)))

theorem erase_of_ok {E : Env} {F : Nat × UInt8} {P : Places} {A : AS} {m : Machine} (hs : Sim E F A m) (h : eraseOK P E A = true) (he : EraseEnd P m) :
    SiteParts.Erase P m := by
  intro hpc
  have hA : A.pc = P.erase := by rw [← hs.pc]; exact hpc
  simp only [eraseOK] at h
  generalize hz : E.prg.get! ((A.pc + 1) &&& E.mask).toNat = z at h
  generalize hI : ((z + 1).toUInt16 &&& 0x7FF).toNat = I at h
  generalize hb : A.getK I = b at h
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨⟨hk, h5⟩, hbl⟩, hp⟩
  · exact absurd hA h
  · have hmp : m.pc + 1 ≥ 0x8000 := by rw [hs.pc]; exact hp
    have hop : RoomBlocks.operand m = z := by
      unfold RoomBlocks.operand
      rw [hs.prg, hs.mask, hs.pc]
      exact hz
    have hw := RoomBlocks.writeAddr_eq hmp
    rw [hop] at hw
    have hIl : I < 2048 := by
      rw [← hI, UInt16.toNat_and]
      have : ((z + 1).toUInt16.toNat &&& (0x7FF : UInt16).toNat) ≤ (0x7FF : UInt16).toNat := Nat.and_le_right
      have e : (0x7FF : UInt16).toNat = 2047 := rfl
      omega
    have hm := hs.ram I hIl
    rw [hb] at hm
    have hk' : b.k = 0xFF := beq_iff_eq.1 hk
    have hv : m.ram.get! I = b.v := by
      unfold AB.mem at hm
      rw [hk', and255, and255] at hm
      exact hm
    have h5' : b.v ≤ 6 := by
      rw [UInt8.le_iff_toNat_le]
      show b.v.toNat ≤ 6
      have h6 := h5
      generalize b.v.toNat = n at h6 ⊢
      omega
    obtain ⟨a1, a2⟩ := addr_page (m.ram.get! (z.toUInt16 &&& 0x7FF).toNat) b.v m.y h5'
    have hw2 : writeAddr m = ((m.ram.get! (z.toUInt16 &&& 0x7FF).toNat).toUInt16 ||| (b.v.toUInt16 <<< 8)) + m.y.toUInt16 := by
      rw [hw]
      unfold RoomBlocks.ptrZ
      rw [hI, hv]
    rw [← hw2] at a1 a2
    refine ⟨?_, ?_, he hpc⟩
    · exact UInt16.lt_iff_toNat_lt.2 (Nat.lt_of_lt_of_le (UInt16.lt_iff_toNat_lt.1 a1) (by decide))
    · rw [and7FF_of_lt _ a1]
      exact Nat.le_trans hbl (UInt16.le_iff_toNat_le.1 a2)

theorem erase_of_ok2 {E : Env} {F : Nat × UInt8} {P : Places} {A : AS} {m : Machine} (hs : Sim E F A m) (h : eraseOK2 P E A = true) (he : EraseTwo P m) :
    SiteParts.Erase P m := by
  simp only [eraseOK2, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine erase_of_ok hs h1 ?_
  intro hpc
  have hA : A.pc = P.erase := by rw [← hs.pc]; exact hpc
  have h1' := h1
  simp only [eraseOK] at h1'
  generalize hz : E.prg.get! ((A.pc + 1) &&& E.mask).toNat = z at h1' h2
  generalize hI : ((z + 1).toUInt16 &&& 0x7FF).toNat = I at h1' h2
  generalize hJ : (z.toUInt16 &&& 0x7FF).toNat = J at h2
  generalize hb : A.getK I = b at h1' h2
  generalize hl : A.getK J = l at h2
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq] at h1' h2
  rcases h1' with h1' | ⟨⟨⟨hk, h5⟩, _⟩, hp⟩
  · exact absurd hA h1'
  rcases h2 with h2 | h2
  · exact absurd hA h2
  have hmp : m.pc + 1 ≥ 0x8000 := by rw [hs.pc]; exact hp
  have hop : RoomBlocks.operand m = z := by
    unfold RoomBlocks.operand
    rw [hs.prg, hs.mask, hs.pc]
    exact hz
  have hw := RoomBlocks.writeAddr_eq hmp
  rw [hop] at hw
  have hIl : I < 2048 := by
    rw [← hI, UInt16.toNat_and]
    have : ((z + 1).toUInt16.toNat &&& (0x7FF : UInt16).toNat) ≤ (0x7FF : UInt16).toNat := Nat.and_le_right
    have e : (0x7FF : UInt16).toNat = 2047 := rfl
    omega
  have hJl : J < 2048 := by
    rw [← hJ, UInt16.toNat_and]
    have : (z.toUInt16.toNat &&& (0x7FF : UInt16).toNat) ≤ (0x7FF : UInt16).toNat := Nat.and_le_right
    have e : (0x7FF : UInt16).toNat = 2047 := rfl
    omega
  have hm := hs.ram I hIl
  rw [hb] at hm
  have hk' : b.k = 0xFF := beq_iff_eq.1 hk
  have hv : m.ram.get! I = b.v := by
    unfold AB.mem at hm
    rw [hk', and255, and255] at hm
    exact hm
  have hml := hs.ram J hJl
  rw [hl] at hml
  have h5' : b.v ≤ 6 := by
    rw [UInt8.le_iff_toNat_le]
    show b.v.toNat ≤ 6
    have h6 := h5
    generalize b.v.toNat = n at h6 ⊢
    omega
  have hptr : RoomBlocks.ptrZ m z = (m.ram.get! J).toUInt16 ||| (b.v.toUInt16 <<< 8) := by
    unfold RoomBlocks.ptrZ
    rw [hJ, hI, hv]
  have hw2 : writeAddr m = ((m.ram.get! J).toUInt16 ||| (b.v.toUInt16 <<< 8)) + m.y.toUInt16 := by
    rw [hw, hptr]
  obtain ⟨a1, _⟩ := addr_page (m.ram.get! J) b.v m.y h5'
  obtain ⟨v1, v2⟩ := addr_val (m.ram.get! J) b.v m.y h5'
  rw [← hw2] at a1 v2
  rw [and7FF_of_lt _ a1, v2]
  have hy : m.y.toNat < 256 := UInt8.toNat_lt m.y
  rcases h2 with h2 | h2
  · have := le_maxv hml
    omega
  · have hpl : (m.ram.get! J).toUInt16 ||| (b.v.toUInt16 <<< 8) < 0x800 := by
      rw [UInt16.lt_iff_toNat_lt, v1]
      have e : (0x800 : UInt16).toNat = 2048 := rfl
      have hl2 : (m.ram.get! J).toNat < 256 := UInt8.toNat_lt _
      have hh2 : b.v.toNat ≤ 6 := UInt8.le_iff_toNat_le.1 h5'
      omega
    have hge : P.bufLo + P.bufN / 2 ≤ (RoomBlocks.ptrZ m (RoomBlocks.operand m) &&& 0x7FF).toNat := by
      rw [hop, hptr, and7FF_of_lt _ hpl, v1]
      have := minv_le hml
      omega
    have := he hpc hge
    rw [and7FF_of_lt _ a1, v2] at this
    exact this

/-- **The check at the erase** (round 32): `eraseOK`, and the pointer's high byte with the largest values of its low byte and of `Y` is below the block buffers'
end. With the height split in the collision routine (`EraseRow`) the walks know `Y` (the row's offset) at every erase, so no field is asked -/
def eraseOK4 (P : Places) (E : Env) (A : AS) : Bool :=
  eraseOK P E A &&
    (A.pc != P.erase ||
      (let z := E.prg.get! ((A.pc + 1) &&& E.mask).toNat
       let l := A.getK (z.toUInt16 &&& 0x7FF).toNat
       let h := A.getK ((z + 1).toUInt16 &&& 0x7FF).toNat
       decide (h.v.toNat * 256 + l.maxv.toNat + A.y.maxv.toNat < P.bufLo + P.bufN)))

theorem erase_of_ok4 {E : Env} {F : Nat × UInt8} {P : Places} {A : AS} {m : Machine} (hs : Sim E F A m) (h : eraseOK4 P E A = true) :
    SiteParts.Erase P m := by
  simp only [eraseOK4, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine erase_of_ok hs h1 ?_
  intro hpc
  have hA : A.pc = P.erase := by rw [← hs.pc]; exact hpc
  have h1' := h1
  simp only [eraseOK] at h1'
  generalize hz : E.prg.get! ((A.pc + 1) &&& E.mask).toNat = z at h1' h2
  generalize hI : ((z + 1).toUInt16 &&& 0x7FF).toNat = I at h1' h2
  generalize hJ : (z.toUInt16 &&& 0x7FF).toNat = J at h2
  generalize hb : A.getK I = b at h1' h2
  generalize hl : A.getK J = l at h2
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq] at h1' h2
  rcases h1' with h1' | ⟨⟨⟨hk, h5⟩, _⟩, hp⟩
  · exact absurd hA h1'
  rcases h2 with h2 | h2
  · exact absurd hA h2
  have hmp : m.pc + 1 ≥ 0x8000 := by rw [hs.pc]; exact hp
  have hop : RoomBlocks.operand m = z := by
    unfold RoomBlocks.operand
    rw [hs.prg, hs.mask, hs.pc]
    exact hz
  have hw := RoomBlocks.writeAddr_eq hmp
  rw [hop] at hw
  have hIl : I < 2048 := by
    rw [← hI, UInt16.toNat_and]
    have : ((z + 1).toUInt16.toNat &&& (0x7FF : UInt16).toNat) ≤ (0x7FF : UInt16).toNat := Nat.and_le_right
    have e : (0x7FF : UInt16).toNat = 2047 := rfl
    omega
  have hJl : J < 2048 := by
    rw [← hJ, UInt16.toNat_and]
    have : (z.toUInt16.toNat &&& (0x7FF : UInt16).toNat) ≤ (0x7FF : UInt16).toNat := Nat.and_le_right
    have e : (0x7FF : UInt16).toNat = 2047 := rfl
    omega
  have hm := hs.ram I hIl
  rw [hb] at hm
  have hk' : b.k = 0xFF := beq_iff_eq.1 hk
  have hv : m.ram.get! I = b.v := by
    unfold AB.mem at hm
    rw [hk', and255, and255] at hm
    exact hm
  have hml := hs.ram J hJl
  rw [hl] at hml
  have h5' : b.v ≤ 6 := by
    rw [UInt8.le_iff_toNat_le]
    show b.v.toNat ≤ 6
    have h6 := h5
    generalize b.v.toNat = n at h6 ⊢
    omega
  have hptr : RoomBlocks.ptrZ m z = (m.ram.get! J).toUInt16 ||| (b.v.toUInt16 <<< 8) := by
    unfold RoomBlocks.ptrZ
    rw [hJ, hI, hv]
  have hw2 : writeAddr m = ((m.ram.get! J).toUInt16 ||| (b.v.toUInt16 <<< 8)) + m.y.toUInt16 := by
    rw [hw, hptr]
  obtain ⟨a1, _⟩ := addr_page (m.ram.get! J) b.v m.y h5'
  obtain ⟨_, v2⟩ := addr_val (m.ram.get! J) b.v m.y h5'
  rw [← hw2] at a1 v2
  rw [and7FF_of_lt _ a1, v2]
  have := le_maxv hml
  have := le_maxv hs.y
  omega

/-- **The check at the block buffer routine's read** (round 34): the pointer's high byte is known, its page with 510 bytes more is inside the RAM, the pointer
with the smallest value of its low byte is at or past the block buffers' start, and with the largest values of its low byte and of `Y` (from the bounds,
`EraseRange.rhi` of `EraseRange.yI`) the address is below their end -/
def readInOK (P : Places) (E : Env) (A : AS) : Bool :=
  A.pc != P.read ||
    (let z := E.prg.get! ((A.pc + 1) &&& E.mask).toNat
     let l := A.getK (z.toUInt16 &&& 0x7FF).toNat
     let h := A.getK ((z + 1).toUInt16 &&& 0x7FF).toNat
     h.isK && decide (h.v.toNat * 256 + 510 < 2048) && decide (P.bufLo ≤ h.v.toNat * 256 + l.minv.toNat) &&
       decide (h.v.toNat * 256 + l.maxv.toNat + EraseRange.rhi A EraseRange.yI < P.bufLo + P.bufN) && decide (0x8000 ≤ A.pc + 1))

theorem readIn_of_ok {E : Env} {F : Nat × UInt8} {P : Places} {A : AS} {m : Machine} (hs : Sim E F A m) (hf : EraseRange.FOK A.log m)
    (h : readInOK P E A = true) : ReadTiles.ReadIn P m := by
  intro hpc
  have hA : A.pc = P.read := by rw [← hs.pc]; exact hpc
  simp only [readInOK] at h
  generalize hz : E.prg.get! ((A.pc + 1) &&& E.mask).toNat = z at h
  generalize hI : ((z + 1).toUInt16 &&& 0x7FF).toNat = I at h
  generalize hJ : (z.toUInt16 &&& 0x7FF).toNat = J at h
  generalize hb : A.getK I = b at h
  generalize hl : A.getK J = l at h
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨⟨⟨hk, h5⟩, hlo⟩, hhi⟩, hp⟩
  · exact absurd hA h
  have hmp : m.pc + 1 ≥ 0x8000 := by rw [hs.pc]; exact hp
  have hop : RoomBlocks.operand m = z := by
    unfold RoomBlocks.operand
    rw [hs.prg, hs.mask, hs.pc]
    exact hz
  have hw := RoomBlocks.readAddr_eq hmp
  rw [hop] at hw
  have hIl : I < 2048 := by
    rw [← hI, UInt16.toNat_and]
    have : ((z + 1).toUInt16.toNat &&& (0x7FF : UInt16).toNat) ≤ (0x7FF : UInt16).toNat := Nat.and_le_right
    have e : (0x7FF : UInt16).toNat = 2047 := rfl
    omega
  have hJl : J < 2048 := by
    rw [← hJ, UInt16.toNat_and]
    have : (z.toUInt16.toNat &&& (0x7FF : UInt16).toNat) ≤ (0x7FF : UInt16).toNat := Nat.and_le_right
    have e : (0x7FF : UInt16).toNat = 2047 := rfl
    omega
  have hm := hs.ram I hIl
  rw [hb] at hm
  have hk' : b.k = 0xFF := beq_iff_eq.1 hk
  have hv : m.ram.get! I = b.v := by
    unfold AB.mem at hm
    rw [hk', and255, and255] at hm
    exact hm
  have hml := hs.ram J hJl
  rw [hl] at hml
  have h5' : b.v ≤ 6 := by
    rw [UInt8.le_iff_toNat_le]
    show b.v.toNat ≤ 6
    have h6 := h5
    generalize b.v.toNat = n at h6 ⊢
    omega
  have hptr : RoomBlocks.ptrZ m z = (m.ram.get! J).toUInt16 ||| (b.v.toUInt16 <<< 8) := by
    unfold RoomBlocks.ptrZ
    rw [hJ, hI, hv]
  have hw2 : ScreenPage.readAddr m = ((m.ram.get! J).toUInt16 ||| (b.v.toUInt16 <<< 8)) + m.y.toUInt16 := by
    rw [hw, hptr]
  obtain ⟨a1, _⟩ := addr_page (m.ram.get! J) b.v m.y h5'
  obtain ⟨_, v2⟩ := addr_val (m.ram.get! J) b.v m.y h5'
  rw [← hw2] at a1 v2
  have hY := (EraseRange.range_ok hs hf (i := EraseRange.yI) (by decide)).2
  rw [EraseRange.valOf_y] at hY
  have l1 := le_maxv hml
  have l2 := minv_le hml
  refine ⟨UInt16.lt_iff_toNat_lt.2 (Nat.lt_of_lt_of_le (UInt16.lt_iff_toNat_lt.1 a1) (by decide)), ?_, ?_⟩
  · rw [and7FF_of_lt _ a1, v2]
    omega
  · rw [and7FF_of_lt _ a1, v2]
    omega

/-- round 34: the checks of `ReadTiles`: the step keeps the block buffers' tiles, and the block buffer routine's read is in them -/
def tilesChk (P : Places) (E : Env) (A : AS) : Bool := ReadTiles.keepOKB P E A && readInOK P E A

/-! ## The four walks with the time, on the ROM -/

section
open BufferRecords (InPat Pat patOK starts0 starts6 fin0 noRegs zO zOC fpcOf ptrBytes ref6 cond_pat idx_of_all end0 reads_all)
open EntryBuffer (ctlI)
open ScreenPage (placesR envR refR aidsOf)
variable {sy : Syms} {nmS : Names} {m0 : Machine} {T : List StepWrites.SState}

/-- the check of the walks from buffers that the walk does not know: the reads' but at the screen update's pointer (and the offset's from the control at 0),
and the time's -/
def chk1B (P : Places) (E : Env) (Z : List UInt8) (A : AS) : Bool := SiteParts.chk0 P E Z A && timeOK P A && eraseOK2 P E A
def chk4B (P : Places) (E : Env) (Z : List UInt8) (A : AS) : Bool := SiteParts.readsOK E Z A && timeOK P A && eraseOK2 P E A

/-- the check of the walks from the patterns: `RoomLate.chkT` (the offset's, the reads' at every pointer, the time's) and the erase's -/
def chk2B (P : Places) (E : Env) (A : AS) : Bool := chkT P E A && eraseOK2 P E A

/-- round 32: `chk1B`, `chk4B`, `chk2B` with the erase's check `eraseOK4` -/
def chk1R (P : Places) (E : Env) (Z : List UInt8) (A : AS) : Bool := SiteParts.chk0 P E Z A && timeOK P A && eraseOK4 P E A
def chk4R (P : Places) (E : Env) (Z : List UInt8) (A : AS) : Bool := SiteParts.readsOK E Z A && timeOK P A && eraseOK4 P E A
def chk2R (P : Places) (E : Env) (A : AS) : Bool := chkT P E A && eraseOK4 P E A

/-- round 34: `chk1R`, `chk4R`, `chk2R` with the checks of `ReadTiles` (`tilesChk`) -/
def chk1T (P : Places) (E : Env) (Z : List UInt8) (A : AS) : Bool := chk1R P E Z A && tilesChk P E A
def chk4T (P : Places) (E : Env) (Z : List UInt8) (A : AS) : Bool := chk4R P E Z A && tilesChk P E A
def chk2T (P : Places) (E : Env) (A : AS) : Bool := chk2R P E A && tilesChk P E A

/-- **The walk's check on the ROM** (round 33): `EraseRange.walkCheckV`, the walk with bounds on RAM bytes: the height is split at each of its tests in the
collision routine and the pieces meet again after it with a bound (`EraseRange.splitRom`, `EraseRange.rulesOf`); the row's offset's bound is found
from the height's bound through the row's seven instructions (`EraseRange.xferA`) and kept as a bound up to the erase; the adder offset kept through the
collision routine's checks, and the registers forgotten after the erase (`EraseRange.aidsV`) -/
def walkChk (sy : Syms) (nm : Names) (m0 : Machine) (Z : Aids) (G : Reg) (pre : Option UInt16) (fz : List Nat) (RK : List (Machine × List (Nat × UInt8)))
    (fin chk : AS → Bool) (sq : UInt16 → Bool) : Bool :=
  EraseRange.walkCheckV (EraseRange.splitD (EraseRange.splitData sy m0 (placesR sy nm m0)))
    (EraseRange.rulesOf sy m0 (placesR sy nm m0) (EraseRange.aidsV sy m0 (placesR sy nm m0) Z)) (placesR sy nm m0) (EraseRange.aidsV sy m0 (placesR sy nm m0) Z)
    (EraseRange.forgetV sy m0 Z (placesR sy nm m0)) (EraseRange.advAt sy m0 (placesR sy nm m0))
    (envR sy nm m0) (EraseRange.keyL (EraseRange.keyData sy m0 (placesR sy nm m0))) G pre fz RK fin chk sq sndDot

/-- **The walk's check with the sound's pieces** (round 38): `walkChk` with the split of `SoundLoops` (`SoundLoops.splitR`: the music queue by its lowest set
bit, the victory bit of the event music's buffer, square 1's offset by its values), and the offset and the registers forgotten after square 1's fetch
(`SoundLoops.aidsS`, `SoundLoops.forgetS`). The walks (ii) and (iii) use it with no clamp -/
def walkChkS (sy : Syms) (nm : Names) (m0 : Machine) (Z : Aids) (G : Reg) (pre : Option UInt16) (fz : List Nat) (RK : List (Machine × List (Nat × UInt8)))
    (fin chk : AS → Bool) (sq : UInt16 → Bool) : Bool :=
  -- the split's data are computed once: the split is `SoundLoops.splitR` (`splitS` of them); round 44: then the pause byte's bit 0 at its loads and the frame
  -- counter at the handler's increment, and its low bits only at the next instruction (`ChainColour.splitC`)
  let d := EraseRange.splitData sy m0 (placesR sy nm m0)
  let D := SoundLoops.sndData sy nm m0
  let q := ChainColour.incAt sy nm m0
  let g := ChainColour.pzIdx nm
  let f := ChainColour.fcIdx nm
  EraseRange.walkCheckV (fun A => (((SoundLoops.splitS d D A).flatMap (ChainColour.pzSplit m0 g)).flatMap (ChainColour.fcSplit q f)).flatMap
      (ChainColour.fcLow (q + 2) f))
    (EraseRange.rulesOf sy m0 (placesR sy nm m0) (SoundLoops.aidsS sy nm m0 (EraseRange.aidsV sy m0 (placesR sy nm m0) Z))) (placesR sy nm m0)
    (SoundLoops.aidsS sy nm m0 (EraseRange.aidsV sy m0 (placesR sy nm m0) Z))
    (SoundLoops.forgetS sy nm m0 Z) (SoundLoops.advS sy nm m0)
    (envR sy nm m0) (EraseRange.keyL (EraseRange.keyData sy m0 (placesR sy nm m0))) G pre fz RK fin chk sq sndDot

/-- round 42: `walkChkS` with the table's threshold `th` (`EraseRange.walkCheckVt`; `walkChkS` has 2). Walk (iii) keeps more bytes apart (`ChainRecords.zOF`) and
takes every state of its search into the table (`th` = 1) -/
def walkChkT (th : Nat) (sy : Syms) (nm : Names) (m0 : Machine) (Z : Aids) (G : Reg) (pre : Option UInt16) (fz : List Nat) (RK : List (Machine × List (Nat × UInt8)))
    (fin chk : AS → Bool) (sq : UInt16 → Bool) : Bool :=
  let d := EraseRange.splitData sy m0 (placesR sy nm m0)
  let D := SoundLoops.sndData sy nm m0
  EraseRange.walkCheckVt th (SoundLoops.splitS d D)
    (EraseRange.rulesOf sy m0 (placesR sy nm m0) (SoundLoops.aidsS sy nm m0 (EraseRange.aidsV sy m0 (placesR sy nm m0) Z))) (placesR sy nm m0)
    (SoundLoops.aidsS sy nm m0 (EraseRange.aidsV sy m0 (placesR sy nm m0) Z))
    (SoundLoops.forgetS sy nm m0 Z) (SoundLoops.advS sy nm m0)
    (envR sy nm m0) (EraseRange.keyL (EraseRange.keyData sy m0 (placesR sy nm m0))) G pre fz RK fin chk sq sndDot

/-- round 32: the bits that the room's walks know at a frame's start: those of `SiteParts.knownMC`, and bits 1 to 7 of the player's size (`SizeKeep`) -/
def knownS (sy : Syms) (nm : Names) : List (Nat × UInt8) := SiteParts.knownMC nm ++ [(SizeKeep.sizeI sy, 0xFE)]

/-- the starts of the patterns, with the size's bits -/
def starts0S (sy : Syms) (nm : Names) (m0 : Machine) (L : List (List (Nat × UInt8))) : List (Machine × List (Nat × UInt8)) :=
  L.map fun s => (BufferRecords.refPat (refR m0) s, BufferRecords.knownPat (knownS sy nm) s)

def starts6S (sy : Syms) (nm : Names) (m0 : Machine) (L6 : List (List (Nat × UInt8))) : List (Machine × List (Nat × UInt8)) :=
  L6.map fun s => (BufferRecords.refPat (ref6 nm m0) s, BufferRecords.knownPat (knownS sy nm) s)

/-- the checks for the size's bits: the two references have bits 1 to 7 of the size 0, and the patterns' bytes are not the size -/
def sizeCheck (sy : Syms) (nm : Names) (m0 : Machine) (L L6 : List (List (Nat × UInt8))) : Bool :=
  decide ((refR m0).ram.get! (SizeKeep.sizeI sy) &&& 0xFE = 0) && decide ((ref6 nm m0).ram.get! (SizeKeep.sizeI sy) &&& 0xFE = 0) &&
    L.all (patOK (knownS sy nm)) && L6.all (patOK (knownS sy nm))

theorem size_parts {nm : Names} {L L6 : List (List (Nat × UInt8))} (h : sizeCheck sy nm m0 L L6 = true) :
    (refR m0).ram.get! (SizeKeep.sizeI sy) &&& 0xFE = 0 ∧ (ref6 nm m0).ram.get! (SizeKeep.sizeI sy) &&& 0xFE = 0 ∧
    (∀ s ∈ L, patOK (knownS sy nm) s = true) ∧ (∀ s ∈ L6, patOK (knownS sy nm) s = true) := by
  simp only [sizeCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- the room's condition with the size's bits -/
theorem cond_size {E : Env} {r m : Machine} {K : List (Nat × UInt8)} (hm : RoomCond E r K m) (hr : r.ram.get! (SizeKeep.sizeI sy) &&& 0xFE = 0)
    (hz : m.ram.get! (SizeKeep.sizeI sy) &&& 0xFE = 0) : RoomCond E r (K ++ [(SizeKeep.sizeI sy, 0xFE)]) m :=
  RoomMusic.roomCond_append hm (fun p hp => by
    rw [List.mem_singleton.1 hp]
    show m.ram.get! (SizeKeep.sizeI sy) &&& 0xFE = r.ram.get! (SizeKeep.sizeI sy) &&& 0xFE
    rw [hz, hr])

/-- round 34: the walks' checks with those of the side pipe's read (`xChk`), and the frame's end out of `xAt` to `stAt` (`finX`). The places are arguments, so
that a walk computes them once -/
def chk1X (P : Places) (E : Env) (Z : List UInt8) (G : Reg) (sp : AS → List AS) (st : UInt16) (v : UInt8) (A : AS) : Bool :=
  chk1T P E Z A && xChk P E G sp st v A
def chk2X (P : Places) (E : Env) (G : Reg) (sp : AS → List AS) (st : UInt16) (v : UInt8) (A : AS) : Bool := chk2T P E A && xChk P E G sp st v A
def chk4X (P : Places) (E : Env) (Z : List UInt8) (G : Reg) (sp : AS → List AS) (st : UInt16) (v : UInt8) (A : AS) : Bool :=
  chk4T P E Z A && xChk P E G sp st v A
def finAnd (f g : AS → Bool) (B : AS) : Bool := f B && g B

/-- the arguments of the side pipe's checks, on the room -/
abbrev spR (sy : Syms) (nm : Names) (m0 : Machine) : AS → List AS := EraseRange.splitD (EraseRange.splitData sy m0 (placesR sy nm m0))
abbrev stR (sy : Syms) (nm : Names) (m0 : Machine) : UInt16 := stAtOf sy m0 (placesR sy nm m0)
abbrev rtR (sy : Syms) (nm : Names) (m0 : Machine) : UInt8 := (refR m0).ram.get! (placesR sy nm m0).rtI

/-- (i) with the time: from the control at 0, nothing known of the buffers; round 39: with the sound's pieces, clamped only at the screen update's loop
(`scrL`), to `SoundTime.scrDot` (`SoundTime.walkChkU`) -/
def walk1B (sy : Syms) (nm : Names) (m0 : Machine) (T : List StepWrites.SState) (L L6 : List (List (Nat × UInt8))) : Bool :=
  sizeCheck sy nm m0 L L6 && xFacts sy nm m0 && ReadTiles.headSub (placesR sy nm m0) && HeadSide.checkX sy nm m0 && SoundTime.walkChkU sy nm m0 (fixCuts m0 (zO sy nm m0)) (RoomMusic.regM sy m0 nm T) none [] [(refR m0, knownS sy nm)]
    (finAnd (ChainRecords.fin0R (ctlI nm) L L6 (placesR sy nm m0) (rtR sy nm m0)) (finX (placesR sy nm m0) (stR sy nm m0)))
    (chk1X (placesR sy nm m0) (envR sy nm m0) (SiteParts.ptrS sy m0) (RoomMusic.regM sy m0 nm T) (spR sy nm m0) (stR sy nm m0) (rtR sy nm m0)) (scrL sy m0)

/-- (ii) with the time: from the patterns of `L`, the control at 0 -/
def walk2B (sy : Syms) (nm : Names) (m0 : Machine) (T : List StepWrites.SState) (L L6 : List (List (Nat × UInt8))) : Bool :=
  walkChkS sy nm m0 (fixCuts m0 (noRegs (zO sy nm m0))) (RoomMusic.regM sy m0 nm T) (some (fpcOf sy m0)) (ptrBytes sy m0)
    (starts0S sy nm m0 L) (finAnd (ChainRecords.fin0R (ctlI nm) L L6 (placesR sy nm m0) (rtR sy nm m0)) (finX (placesR sy nm m0) (stR sy nm m0)))
    (chk2X (placesR sy nm m0) (envR sy nm m0) (RoomMusic.regM sy m0 nm T) (spR sy nm m0) (stR sy nm m0) (rtR sy nm m0)) noQ

/-- (iii) with the time: from the patterns of `L6`, the control at 6 (a chain's first frame); round 42: the frame ends with the control at 0 in a pattern of
`L`, or with it at 6 in a pattern of `M6`, or with another routine (`ChainRecords.fin0R`): the walk (ii) (from `L`) and the walks (vi) and (vii) (from `M6`)
take the frame after it from there. The search keeps the first free bytes of the patterns of `Lk` apart (`ChainRecords.zOF`; `Lk` is the whole list `L6`, the halves start from parts of it),
so that it does not join two ends with records in another order; round 44: and the game timer's counter (`ChainTimer.zOFT`). Round 44: the walk (vi) is this
walk from the patterns of `M6` (`L6` := a part of `M6`, `Lk` := `M6`) with `N6` in place of `M6` at its end (`walk6H`) -/
def walk3B (sy : Syms) (nm : Names) (m0 : Machine) (T : List StepWrites.SState) (L Lk L6 M6 : List (List (Nat × UInt8))) : Bool :=
  walkChkS sy nm m0 (fixCuts m0 (noRegs (ChainColour.zOFP sy nm m0 Lk))) (RoomMusic.regM sy m0 nm T) (some (fpcOf sy m0)) (ptrBytes sy m0)
    (starts6S sy nm m0 L6) (finAnd (ChainRecords.fin0R (ctlI nm) L M6 (placesR sy nm m0) (rtR sy nm m0)) (finX (placesR sy nm m0) (stR sy nm m0)))
    (chk2X (placesR sy nm m0) (envR sy nm m0) (RoomMusic.regM sy m0 nm T) (spR sy nm m0) (stR sy nm m0) (rtR sy nm m0)) noQ

/-- (iv) with the time: from the control at 6, nothing known of the buffers; round 39: as (i), `SoundTime.walkChkU` with `scrL` -/
def walk4B (sy : Syms) (nm : Names) (m0 : Machine) (T : List StepWrites.SState) : Bool :=
  SoundTime.walkChkU sy nm m0 (fixCuts m0 (aidsOf sy nm m0)) (RoomMusic.regM sy m0 nm T) none [] [(ref6 nm m0, knownS sy nm)]
    (finX (placesR sy nm m0) (stR sy nm m0))
    (chk4X (placesR sy nm m0) (envR sy nm m0) (SiteParts.ptrS sy m0) (RoomMusic.regM sy m0 nm T) (spR sy nm m0) (stR sy nm m0) (rtR sy nm m0)) (scrL sy m0)

/-- round 42 (measured only since round 44: the walk (vi) takes every pattern of `M6`): **(vii)** from the patterns of `M6` whose first buffer's offset is
`ChainRecords.offTop` or more (a chain's second frame), the control at 6: the second buffer's records are known; the search does not keep the first buffer's
offset apart. Every read through every pointer and the time are checked, with no clamp; `Off` is not checked (round 42: the field `roomOff₆`). At the end
nothing is asked -/
def walk7B (sy : Syms) (nm : Names) (m0 : Machine) (T : List StepWrites.SState) (M6 : List (List (Nat × UInt8))) : Bool :=
  walkChkS sy nm m0 (fixCuts m0 (noRegs (aidsOf sy nm m0))) (RoomMusic.regM sy m0 nm T) (some (fpcOf sy m0)) (ptrBytes sy m0)
    (starts6S sy nm m0 (ChainRecords.highOf (placesR sy nm m0) M6)) (finX (placesR sy nm m0) (stR sy nm m0))
    (chk4X (placesR sy nm m0) (envR sy nm m0) [] (RoomMusic.regM sy m0 nm T) (spR sy nm m0) (stR sy nm m0) (rtR sy nm m0)) noQ

/-- round 44 (measured only since `ChainColour`: the walk (viii) of `recCheckB` is `walk8C`): **(viii)** from the patterns of `N6` (a chain's third frame: the
ends with the control at 6 of the walk (vi)), the control at 6: the second buffer's
records are known; the search does not keep the first buffer's offset apart. Every read through every pointer and the time are checked, with no clamp; `Off` is
not checked (the field `roomOff₆`). At the end nothing is asked -/
def walk8B (sy : Syms) (nm : Names) (m0 : Machine) (T : List StepWrites.SState) (N6 : List (List (Nat × UInt8))) : Bool :=
  walkChkS sy nm m0 (fixCuts m0 (noRegs (aidsOf sy nm m0))) (RoomMusic.regM sy m0 nm T) (some (fpcOf sy m0)) (ptrBytes sy m0)
    (starts6S sy nm m0 N6) (finX (placesR sy nm m0) (stR sy nm m0))
    (chk4X (placesR sy nm m0) (envR sy nm m0) [] (RoomMusic.regM sy m0 nm T) (spR sy nm m0) (stR sy nm m0) (rtR sy nm m0)) noQ

/-- round 44: the checks of a chain's third frame: those of `chk4X` (every read through every pointer, the time) and the offset's check where the state does
not know the control at 6 (`ChainColour.offOK6`) -/
def chk8X (c : Nat) (P : Places) (E : Env) (G : Reg) (sp : AS → List AS) (st : UInt16) (v : UInt8) (A : AS) : Bool :=
  chk4X P E [] G sp st v A && ChainColour.offOK6 c P A

/-- round 44 (`ChainColour`): **(viii)** from the patterns of `N6` (a chain's third frame), the control at 6: the search keeps the offset, the control, the game
timer's counter, the frame counter and the pause byte apart (`ChainColour.zOTF`); every read through every pointer and the time are checked, with no clamp,
and `Off` where the state does not know the control at 6 (`chk8X`). At the end nothing is asked. Round 46: measured only (`walk8E` asks a class at the end) -/
def walk8C (sy : Syms) (nm : Names) (m0 : Machine) (T : List StepWrites.SState) (N6 : List (List (Nat × UInt8))) : Bool :=
  walkChkS sy nm m0 (fixCuts m0 (noRegs (ChainColour.zOTF sy nm m0))) (RoomMusic.regM sy m0 nm T) (some (fpcOf sy m0)) (ptrBytes sy m0)
    (starts6S sy nm m0 N6) (finX (placesR sy nm m0) (stR sy nm m0))
    (chk8X (ctlI nm) (placesR sy nm m0) (envR sy nm m0) (RoomMusic.regM sy m0 nm T) (spR sy nm m0) (stR sy nm m0) (rtR sy nm m0)) noQ

/-- round 46 (`ChainEnd`): **(viii) with classes at its end**: `walk8C`, and the search keeps the first free bytes of the patterns of `Lk` apart too
(`ChainEnd.zOTE`); the frame ends with the control at 0 in a pattern of `L` (the walk (ii) takes the next frame), or with it at 6 (`ChainEnd.anyEnd`: a chain's
fourth frame, no class), or with another routine (`ChainRecords.fin0R`) -/
def walk8E (sy : Syms) (nm : Names) (m0 : Machine) (T : List StepWrites.SState) (L Lk N6 : List (List (Nat × UInt8))) : Bool :=
  walkChkS sy nm m0 (fixCuts m0 (noRegs (ChainEnd.zOTE sy nm m0 Lk))) (RoomMusic.regM sy m0 nm T) (some (fpcOf sy m0)) (ptrBytes sy m0)
    (starts6S sy nm m0 N6) (finAnd (ChainRecords.fin0R (ctlI nm) L ChainEnd.anyEnd (placesR sy nm m0) (rtR sy nm m0)) (finX (placesR sy nm m0) (stR sy nm m0)))
    (chk8X (ctlI nm) (placesR sy nm m0) (envR sy nm m0) (RoomMusic.regM sy m0 nm T) (spR sy nm m0) (stR sy nm m0) (rtR sy nm m0)) noQ

/-- round 44: the parts of `l`, `k` at a time, `n + 1` of them (the last one holds the rest) -/
def partsOf {α : Type} (k : Nat) : Nat → List α → List (List α)
  | 0, l => [l]
  | n + 1, l => l.take k :: partsOf k n (l.drop k)

/-- a member of a list is in its first `k` or in the rest -/
theorem mem_take_or_drop {α : Type} {l : List α} {s : α} (k : Nat) (h : s ∈ l) : s ∈ l.take k ∨ s ∈ l.drop k := by
  rw [← List.take_append_drop k l] at h
  exact List.mem_append.1 h

/-- a member of a list is in one of its parts -/
theorem mem_partsOf {α : Type} (k : Nat) : ∀ (n : Nat) {l : List α} {s : α}, s ∈ l → ∃ p ∈ partsOf k n l, s ∈ p
  | 0, l, _, h => ⟨l, List.mem_singleton_self _, h⟩
  | n + 1, l, s, h => by
    rcases mem_take_or_drop k h with e | e
    · exact ⟨_, List.mem_cons_self .., e⟩
    · obtain ⟨p, hp, hs⟩ := mem_partsOf k n e
      exact ⟨p, List.mem_cons_of_mem _ hp, hs⟩

/-- round 44: walk (viii) in parts of `N6` (`partsOf k n`), so that the private proof checks them at the same time; round 46: each part by `walk8E`, with
the classes `L` at its end and the first free bytes of the patterns of `Lk` kept apart -/
def walk8H (sy : Syms) (nm : Names) (m0 : Machine) (T : List StepWrites.SState) (k n : Nat) (L Lk N6 : List (List (Nat × UInt8))) : Bool :=
  (partsOf k n N6).all (walk8E sy nm m0 T L Lk)

/-- round 44: the size of the parts of `walk8H` in `recCheckB` (`gen-proofs` puts the patterns of `N6` with the same kept bytes into one); round 46: one
pattern a part (a start at offset 48 costs about 200 s natively, and two in a part passed 450 s in the private build) -/
def part8 : Nat := 1

/-- round 44: the number of parts of `walk8H` in `recCheckB`, less one; round 46: the patterns of `N6` are merged only where the walk (viii) keeps the same
bytes apart, the first free bytes too (`ChainEnd.zOTE`): 28 patterns -/
def parts8 : Nat := 27

/-- round 42: **(vi)** from the patterns of `M6` (a chain's second frame), the first buffer's offset kept apart: every read, the time and `Off` are checked, as
round 41's walk (iii). Round 42 ran it from the patterns whose offset is below `ChainRecords.offTop`. Round 44: measured only (the search keeps the game timer's
counter apart too, `ChainTimer.zOT`): the walk (vi) of `recCheckB` is `walk3B` from `M6`, which also asks a class at the frame's end (`walk6H`) -/
def walk6B (sy : Syms) (nm : Names) (m0 : Machine) (T : List StepWrites.SState) (M6 : List (List (Nat × UInt8))) : Bool :=
  walkChkS sy nm m0 (fixCuts m0 (noRegs (ChainTimer.zOT sy nm m0))) (RoomMusic.regM sy m0 nm T) (some (fpcOf sy m0)) (ptrBytes sy m0)
    (starts6S sy nm m0 M6) (finX (placesR sy nm m0) (stR sy nm m0))
    (chk2X (placesR sy nm m0) (envR sy nm m0) (RoomMusic.regM sy m0 nm T) (spR sy nm m0) (stR sy nm m0) (rtR sy nm m0)) noQ

/-- round 42: walk (vi) in three parts of the patterns of `M6` (of those below `offTop`, by `walk6B`); round 44: in parts of all of `M6` (`partsOf k n`), each
part by `walk3B` from its patterns of `M6` (the search keeps the counter and the first free bytes of the patterns of `Lk` apart, `ChainTimer.zOFT`;
`recCheckB` takes `Lk` = `L6 ++ M6`) with the classes `L` (the control at 0) and `N6` (the control at 6, a chain's third frame) at its end, so that the private
proof checks them at the same time -/
def walk6H (sy : Syms) (nm : Names) (m0 : Machine) (T : List StepWrites.SState) (k n : Nat) (L Lk M6 N6 : List (List (Nat × UInt8))) : Bool :=
  (partsOf k n M6).all fun S => walk3B sy nm m0 T L Lk S N6

/-- round 44: the size of the parts of `walk6H` in `recCheckB` -/
def part6 : Nat := 2

/-- round 44: the number of parts of `walk6H` in `recCheckB`, less one -/
def parts6 : Nat := 5

theorem walk6H_zero {nm : Names} {k : Nat} {L Lk M6 N6 : List (List (Nat × UInt8))} (h : walk3B sy nm m0 T L Lk M6 N6 = true) :
    walk6H sy nm m0 T k 0 L Lk M6 N6 = true := by
  simp only [walk6H, partsOf, List.all_cons, List.all_nil, h, Bool.and_self]

theorem walk6H_succ {nm : Names} {k n : Nat} {L Lk M6 N6 : List (List (Nat × UInt8))} (h1 : walk3B sy nm m0 T L Lk (M6.take k) N6 = true)
    (h2 : walk6H sy nm m0 T k n L Lk (M6.drop k) N6 = true) : walk6H sy nm m0 T k (n + 1) L Lk M6 N6 = true := by
  simp only [walk6H, partsOf, List.all_cons] at h2 ⊢
  rw [h1, h2]
  rfl

/-- a pattern of `M6` is a start of one of the parts -/
theorem walk6H_mem {nm : Names} {k n : Nat} {L Lk M6 N6 : List (List (Nat × UInt8))} (h : walk6H sy nm m0 T k n L Lk M6 N6 = true) {s : List (Nat × UInt8)}
    (hs : s ∈ M6) : ∃ M', walk3B sy nm m0 T L Lk M' N6 = true ∧ s ∈ M' := by
  obtain ⟨p, hp, hsp⟩ := mem_partsOf k n hs
  exact ⟨p, List.all_eq_true.1 h p hp, hsp⟩

theorem walk8H_zero {nm : Names} {k : Nat} {L Lk N6 : List (List (Nat × UInt8))} (h : walk8E sy nm m0 T L Lk N6 = true) :
    walk8H sy nm m0 T k 0 L Lk N6 = true := by
  simp only [walk8H, partsOf, List.all_cons, List.all_nil, h, Bool.and_self]

theorem walk8H_succ {nm : Names} {k n : Nat} {L Lk N6 : List (List (Nat × UInt8))} (h1 : walk8E sy nm m0 T L Lk (N6.take k) = true)
    (h2 : walk8H sy nm m0 T k n L Lk (N6.drop k) = true) : walk8H sy nm m0 T k (n + 1) L Lk N6 = true := by
  simp only [walk8H, partsOf, List.all_cons] at h2 ⊢
  rw [h1, h2]
  rfl

/-- a pattern of `N6` is a start of one of the parts -/
theorem walk8H_mem {nm : Names} {k n : Nat} {L Lk N6 : List (List (Nat × UInt8))} (h : walk8H sy nm m0 T k n L Lk N6 = true) {s : List (Nat × UInt8)}
    (hs : s ∈ N6) : ∃ N', walk8E sy nm m0 T L Lk N' = true ∧ s ∈ N' := by
  obtain ⟨p, hp, hsp⟩ := mem_partsOf k n hs
  exact ⟨p, List.all_eq_true.1 h p hp, hsp⟩

/-- round 38: walk (iii) in two halves, from the first three patterns of `L6` and from the rest, so that the private proof checks them at the same time;
round 42: the first two and the rest -/
def walk3H (sy : Syms) (nm : Names) (m0 : Machine) (T : List StepWrites.SState) (L L6 M6 : List (List (Nat × UInt8))) : Bool :=
  walk3B sy nm m0 T L L6 (L6.take 2) M6 && walk3B sy nm m0 T L L6 (L6.drop 2) M6

theorem walk3H_of {nm : Names} {L L6 M6 : List (List (Nat × UInt8))} (ha : walk3B sy nm m0 T L L6 (L6.take 2) M6 = true)
    (hb : walk3B sy nm m0 T L L6 (L6.drop 2) M6 = true) : walk3H sy nm m0 T L L6 M6 = true := by
  simp only [walk3H, ha, hb, Bool.and_self]

/-- a pattern of `L6` is a start of one of the two halves -/
theorem walk3H_mem {nm : Names} {L L6 M6 : List (List (Nat × UInt8))} (h : walk3H sy nm m0 T L L6 M6 = true) {s : List (Nat × UInt8)} (hs : s ∈ L6) :
    ∃ L6', walk3B sy nm m0 T L L6 L6' M6 = true ∧ s ∈ L6' := by
  simp only [walk3H, Bool.and_eq_true] at h
  have hs' : s ∈ L6.take 2 ++ L6.drop 2 := by rw [List.take_append_drop]; exact hs
  rcases List.mem_append.1 hs' with e | e
  · exact ⟨_, h.1, e⟩
  · exact ⟨_, h.2, e⟩

/-- the parts of `recCheckB` that are not walks; round 42: the bytes of the patterns of `M6` are RAM bytes not otherwise known, and each gives the first
buffer's offset; round 44: the bytes of the patterns of `N6` are RAM bytes not otherwise known -/
def recSmall (sy : Syms) (nm : Names) (m0 : Machine) (L L6 M6 N6 : List (List (Nat × UInt8))) : Bool :=
  (RoomMusic.knownM nm).all (fun p => p.1 != ctlI nm) && decide (ctlI nm < 2048) && L.all (patOK (SiteParts.knownMC nm)) &&
    L6.all (patOK (SiteParts.knownMC nm)) && M6.all (patOK (knownS sy nm)) && ChainRecords.hasOff (placesR sy nm m0) M6 && N6.all (patOK (knownS sy nm))

/-- **The check on the ROM**: `BufferRecords.recCheck` with all four walks with the time, clamped only at the loops' back jumps; round 31: each walk with the split
of `EraseSplit` and the check `eraseOK2` at the erase; round 38: walk (iii) in two halves (`walk3H`); round 42: the patterns are `L` (the control at 0),
`W.1` (`L6`, the control at 6, a chain's first frame) and `W.2` (`M6`, the control at 6, a chain's second frame), walk (iii) ends in `L` or `M6`, and the walks
(vi) and (vii) from `M6`; round 44: the patterns are `L`, `W.1` (`L6`), `W.2.1` (`M6`) and `W.2.2` (`N6`, the control at 6, a chain's third frame): the walk (vi)
from all of `M6` ends in `L` or `N6` (`walk6H`), no walk (vii), and the walk (viii) from `N6` (round 44, `ChainColour`: `walk8H`, with `Off` where the state does not
know the control at 6) -/
def recCheckB (sy : Syms) (nm : Names) (m0 : Machine) (T : List StepWrites.SState) (L : List (List (Nat × UInt8)))
    (W : List (List (Nat × UInt8)) × List (List (Nat × UInt8)) × List (List (Nat × UInt8))) : Bool :=
  recSmall sy nm m0 L W.1 W.2.1 W.2.2 && walk1B sy nm m0 T L W.1 && walk2B sy nm m0 T L W.1 && walk3H sy nm m0 T L W.1 W.2.1 && walk4B sy nm m0 T &&
    walk6H sy nm m0 T part6 parts6 L (W.1 ++ W.2.1) W.2.1 W.2.2 && walk8H sy nm m0 T part8 parts8 L (W.1 ++ W.2.1 ++ W.2.2) W.2.2

/-- `recCheckB` from its parts: the private proof checks the walks apart, so that they are built at the same time -/
theorem recCheckB_of {nm : Names} {L L6 M6 N6 : List (List (Nat × UInt8))} (h0 : recSmall sy nm m0 L L6 M6 N6 = true) (h1 : walk1B sy nm m0 T L L6 = true)
    (h2 : walk2B sy nm m0 T L L6 = true) (h3 : walk3H sy nm m0 T L L6 M6 = true) (h4 : walk4B sy nm m0 T = true)
    (h6 : walk6H sy nm m0 T part6 parts6 L (L6 ++ M6) M6 N6 = true) (h8 : walk8H sy nm m0 T part8 parts8 L (L6 ++ M6 ++ N6) N6 = true) :
    recCheckB sy nm m0 T L (L6, M6, N6) = true := by
  show (recSmall sy nm m0 L L6 M6 N6 && walk1B sy nm m0 T L L6 && walk2B sy nm m0 T L L6 && walk3H sy nm m0 T L L6 M6 && walk4B sy nm m0 T &&
    walk6H sy nm m0 T part6 parts6 L (L6 ++ M6) M6 N6 && walk8H sy nm m0 T part8 parts8 L (L6 ++ M6 ++ N6) N6) = true
  rw [h0, h1, h2, h3, h4, h6, h8]
  rfl

theorem recB_parts {L L6 M6 N6 : List (List (Nat × UInt8))} (h : recCheckB sy nmS m0 T L (L6, M6, N6) = true) :
    (RoomMusic.knownM nmS).all (fun p => p.1 != ctlI nmS) = true ∧ ctlI nmS < 2048 ∧ (∀ s ∈ L, patOK (SiteParts.knownMC nmS) s = true) ∧
    (∀ s ∈ L6, patOK (SiteParts.knownMC nmS) s = true) ∧ walk1B sy nmS m0 T L L6 = true ∧ walk2B sy nmS m0 T L L6 = true ∧
    walk3H sy nmS m0 T L L6 M6 = true ∧ walk4B sy nmS m0 T = true ∧ (∀ s ∈ M6, patOK (knownS sy nmS) s = true) ∧
    ChainRecords.hasOff (placesR sy nmS m0) M6 = true ∧ (∀ s ∈ N6, patOK (knownS sy nmS) s = true) ∧ walk6H sy nmS m0 T part6 parts6 L (L6 ++ M6) M6 N6 = true ∧
    walk8H sy nmS m0 T part8 parts8 L (L6 ++ M6 ++ N6) N6 = true := by
  simp only [recCheckB, recSmall, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h9⟩, h11⟩, h13⟩, h5⟩, h6⟩, h7⟩, h8⟩, h12⟩, h14⟩ := h
  exact ⟨List.all_eq_true.2 h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h13, h12, h14⟩

theorem walk1B_parts {L L6 : List (List (Nat × UInt8))} (h : walk1B sy nmS m0 T L L6 = true) : sizeCheck sy nmS m0 L L6 = true ∧
    SoundTime.walkChkU sy nmS m0 (fixCuts m0 (zO sy nmS m0)) (RoomMusic.regM sy m0 nmS T) none [] [(refR m0, knownS sy nmS)]
      (finAnd (ChainRecords.fin0R (ctlI nmS) L L6 (placesR sy nmS m0) (rtR sy nmS m0)) (finX (placesR sy nmS m0) (stR sy nmS m0)))
      (chk1X (placesR sy nmS m0) (envR sy nmS m0) (SiteParts.ptrS sy m0) (RoomMusic.regM sy m0 nmS T) (spR sy nmS m0) (stR sy nmS m0) (rtR sy nmS m0))
      (scrL sy m0) = true := by
  simp only [walk1B, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.2⟩

theorem walk1B_x {L L6 : List (List (Nat × UInt8))} (h : walk1B sy nmS m0 T L L6 = true) : xFacts sy nmS m0 = true := by
  simp only [walk1B, Bool.and_eq_true] at h
  exact h.1.1.1.2

/-- the routine byte is a RAM byte -/
theorem rtI_lt (hx : xFacts sy nmS m0 = true) : (placesR sy nmS m0).rtI < 2048 := by
  simp only [xFacts, Bool.and_eq_true, decide_eq_true_eq] at hx
  exact hx.1.2

/-- round 35: the check `ReadTiles.headSub` is part of walk (i) -/
theorem walk1B_h {L L6 : List (List (Nat × UInt8))} (h : walk1B sy nmS m0 T L L6 = true) : ReadTiles.headSub (placesR sy nmS m0) = true := by
  simp only [walk1B, Bool.and_eq_true] at h
  exact h.1.1.2

/-- round 35: the check `HeadSide.checkX` (the walk that proves `Xbit` from the head's cell) is part of walk (i) -/
theorem walk1B_c {L L6 : List (List (Nat × UInt8))} (h : walk1B sy nmS m0 T L L6 = true) : HeadSide.checkX sy nmS m0 = true := by
  simp only [walk1B, Bool.and_eq_true] at h
  exact h.1.2

/-- what the route asks on each instruction of a frame `U` that the walks (i) and (iv) follow: `Reads` through the pointers `Z`, the head's cell free in the map
`M` (round 34: the rest of `Read` is proved, `ReadTiles`; round 35: `ReadTiles.HeadFree` in place of the head's
half of `Read`), and `LateS` -/
structure RestU (P : Places) (M : Machine) (Z : List UInt8) (sq : UInt16 → Bool) (D : Nat) (m : Machine) : Prop where
  reads : SiteParts.ReadsAt Z m
  headFree : ReadTiles.HeadFree P M m
  lateS : LateS sq D m

/-- what the route asks on each instruction of a frame that the walks (ii) and (iii) follow: `LateS` and the head's cell free in the map `M` (round 32: the erase
is proved; round 34: the rest of `Read`, and `Xbit` apart; round 35: `HeadFree` in place of the head's half of `Read`) -/
structure RestB (P : Places) (M : Machine) (sq : UInt16 → Bool) (D : Nat) (m : Machine) : Prop where
  lateS : LateS sq D m
  headFree : ReadTiles.HeadFree P M m

/-- round 35: the walks' invariant of the block buffers: the tiles of the list, and the map's bits -/
abbrev MapIn (sy : Syms) (nmS : Names) (m0 : Machine) (m : Machine) : Prop :=
  RoomMap.TilesIn (placesR sy nmS m0) m ∧ ReadTiles.ZeroIn (placesR sy nmS m0) (RoomMap.mapRef m0) m

/-- round 34: `Read` from the checks of `ReadTiles` at a state, the block buffers' tiles and the head's half -/
theorem read_of_chk {E : Env} {F : Nat × UInt8} {P : Places} {A : AS} {m : Machine} (hs : Sim E F A m) (hf : EraseRange.FOK A.log m)
    (hc : tilesChk P E A = true) (ht : RoomMap.TilesIn P m) (hh : ReadTiles.ReadH P m) : SiteParts.Read P m := by
  simp only [tilesChk, Bool.and_eq_true] at hc
  exact ReadTiles.read_of ht (readIn_of_ok hs hf hc.2) hh

/-- round 35: `Read` from the checks of `ReadTiles` at a state, the block buffers' tiles and the map's bits, and the head's cell free in the map -/
theorem read_of_chkF {E : Env} {F : Nat × UInt8} {P : Places} {M : Machine} {A : AS} {m : Machine} (hs : Sim E F A m) (hf : EraseRange.FOK A.log m)
    (hc : tilesChk P E A = true) (hh : ReadTiles.headSub P = true) (ht : RoomMap.TilesIn P m) (hz : ReadTiles.ZeroIn P M m)
    (hfr : ReadTiles.HeadFree P M m) : SiteParts.Read P m := by
  simp only [tilesChk, Bool.and_eq_true] at hc
  have hi := readIn_of_ok hs hf hc.2
  exact ReadTiles.read_of ht hi (ReadTiles.readH_of_free hh ht hz hi hfr)

/-- round 35: the read is in the block buffers, from the checks of `ReadTiles` at a state -/
theorem readIn_of_chk {E : Env} {F : Nat × UInt8} {P : Places} {A : AS} {m : Machine} (hs : Sim E F A m) (hf : EraseRange.FOK A.log m)
    (hc : tilesChk P E A = true) : ReadTiles.ReadIn P m := by
  simp only [tilesChk, Bool.and_eq_true] at hc
  exact readIn_of_ok hs hf hc.2

/-- round 34: the step of a state with the checks of `ReadTiles` keeps the block buffers' tiles -/
theorem tiles_of_chk {E : Env} {F : Nat × UInt8} {P : Places} {A : AS} {m : Machine} (hO : PlacesOK E P) (h0 : (0 : UInt8) ∈ P.tiles) (hs : Sim E F A m)
    (hc : tilesChk P E A = true) (hh : EraseRange.SiteX P m) (ht : RoomMap.TilesIn P m) : RoomMap.TilesIn P (go step m).2 := by
  simp only [tilesChk, Bool.and_eq_true] at hc
  exact ReadTiles.tiles_step hO h0 hs hc.1 hh ht

theorem zero_tiles (sy : Syms) (nmS : Names) (m0 : Machine) : (0 : UInt8) ∈ (placesR sy nmS m0).tiles :=
  ReadTiles.zero_mem_tilesOf _ _ _

/-- the check of the walks from the patterns gives `SiteX` from `RestB` and the block buffers' tiles -/
theorem siteX_of_B {sy : Syms} {nmS : Names} {m0 : Machine} {F : Nat × UInt8} {A : AS} {m : Machine} (hI : (ScreenPage.placesR sy nmS m0).offI < 2048)
    (hs : Sim (ScreenPage.envR sy nmS m0) F A m) (hf : EraseRange.FOK A.log m) (hc : chk2T (ScreenPage.placesR sy nmS m0) (ScreenPage.envR sy nmS m0) A = true)
    (hh : ReadTiles.headSub (ScreenPage.placesR sy nmS m0) = true)
    {sq : UInt16 → Bool} {D : Nat} (hr : RestB (ScreenPage.placesR sy nmS m0) (RoomMap.mapRef m0) sq D m) (ht : MapIn sy nmS m0 m) :
    EraseRange.SiteX (ScreenPage.placesR sy nmS m0) m := by
  simp only [chk2T, chk2R, chkT, SiteParts.chk0, Bool.and_eq_true] at hc
  exact ⟨late_of_time hs hc.1.1.2, BufferRecords.reads_all hs hc.1.1.1.2, read_of_chkF hs hf hc.2 hh ht.1 ht.2 hr.headFree, erase_of_ok4 hs hc.1.2,
    SiteParts.off_of_ok hI hs hc.1.1.1.1⟩

/-- the tiles' step for the walks: the check `chk` includes `tilesChk` -/
theorem tilesI_of {sy : Syms} {nmS : Names} {m0 : Machine} {chk : AS → Bool} (hO : PlacesOK (envR sy nmS m0) (placesR sy nmS m0))
    (hc : ∀ A, chk A = true → tilesChk (placesR sy nmS m0) (envR sy nmS m0) A = true) {R : Machine → Prop} :
    ∀ {F : Nat × UInt8} {A : AS} {m : Machine}, Sim (envR sy nmS m0) F A m → EraseRange.FOK A.log m → chk A = true → R m →
      RoomMap.TilesIn (placesR sy nmS m0) m → EraseRange.SiteX (placesR sy nmS m0) m → RoomMap.TilesIn (placesR sy nmS m0) (go step m).2 :=
  fun hs _ hc2 _ ht hh => tiles_of_chk hO (zero_tiles sy nmS m0) hs (hc _ hc2) hh ht

/-- round 35: the step of the walks' invariant `MapIn`: the check `chk` includes `tilesChk` -/
theorem mapI_of {sy : Syms} {nmS : Names} {m0 : Machine} {chk : AS → Bool} (hO : PlacesOK (envR sy nmS m0) (placesR sy nmS m0))
    (hc : ∀ A, chk A = true → tilesChk (placesR sy nmS m0) (envR sy nmS m0) A = true) {R : Machine → Prop} :
    ∀ {F : Nat × UInt8} {A : AS} {m : Machine}, Sim (envR sy nmS m0) F A m → EraseRange.FOK A.log m → chk A = true → R m →
      MapIn sy nmS m0 m → EraseRange.SiteX (placesR sy nmS m0) m → MapIn sy nmS m0 (go step m).2 := by
  intro F A m hs _ hc2 _ ht hh
  have hc3 := hc _ hc2
  refine ⟨tiles_of_chk hO (zero_tiles sy nmS m0) hs hc3 hh ht.1, ?_⟩
  simp only [tilesChk, Bool.and_eq_true] at hc3
  exact ReadTiles.zero_step hO hs hc3.1 hh ht.2

/-- the invariant `XInv` on the room: with the places of the side pipe's read and the reference's routine -/
abbrev XInvR (sy : Syms) (nmS : Names) (m0 : Machine) (m : Machine) (i : UInt8) (j : Nat) : Prop :=
  XInv (placesR sy nmS m0) (stAtOf sy m0 (placesR sy nmS m0)) ((refR m0).ram.get! (placesR sy nmS m0).rtI) m i j

/-- the step of `XInvR` for the walks: the check `chk` includes `xChk` -/
theorem xJ_of {sp : AS → List AS} {Ru : EraseRange.Rules} {RK : List (Machine × List (Nat × UInt8))} {C : CfgS} {fin chk : AS → Bool} {sq : UInt16 → Bool} {D : Nat}
    (w : EraseRange.VOK sp Ru (envR sy nmS m0) (placesR sy nmS m0)
      (RoomMusic.regM sy m0 nmS T) RK C fin chk sq D)
    (hx : xFacts sy nmS m0 = true)
    (hc : ∀ A, chk A = true → xChk (placesR sy nmS m0) (envR sy nmS m0) (RoomMusic.regM sy m0 nmS T) (spR sy nmS m0) (stR sy nmS m0) (rtR sy nmS m0) A = true) {R I : Machine → Prop} {m : Machine} {i : UInt8} :
    ∀ j {A : AS}, Sim (envR sy nmS m0) (m.frame, 2) A (trace m i j) → EraseRange.FOK A.log (trace m i j) → Ph (RoomMusic.regM sy m0 nmS T) A (trace m i j) →
      chk A = true → R (trace m i j) → I (trace m i j) → EraseRange.SiteX (placesR sy nmS m0) (trace m i j) → (trace m i j).frame = m.frame →
      trace m i (j + 1) = (go step (trace m i j)).2 → XInvR sy nmS m0 m i j → XInvR sy nmS m0 m i (j + 1) := by
  intro j A hs hf hp hc2 _ _ hh _ e hJ
  simp only [xFacts, Bool.and_eq_true, decide_eq_true_eq] at hx
  have hx2 := hc A hc2
  simp only [xChk, Bool.and_eq_true] at hx2
  exact xinv_step hx.1.1 hx.1.2 hx.2 (EraseRange.covF_splitRom sy m0 _ _ _) (EraseRange.spent_splitRom sy m0 _) w.places (show 2 ≤ (2 : UInt8).toNat by decide)
    w.tab w.gI w.keepI
    hs hf hp hx2.1 hx2.2 hh e hJ

theorem xJs_of {m : Machine} {i : UInt8} :
    ∀ j, trace m i (j + 1) = trace m i j → XInvR sy nmS m0 m i j → XInvR sy nmS m0 m i (j + 1) :=
  fun _ e h => xinv_stop e h

theorem xJ0_of (hx : xFacts sy nmS m0 = true) {m : Machine} {i : UInt8} : XInvR sy nmS m0 m i 0 := by
  simp only [xFacts, Bool.and_eq_true, decide_eq_true_eq] at hx
  exact xinv_zero hx.1.1

/-- **What a frame of the four walks gives** (round 34): `SiteX` on each instruction, the block buffers' tiles at each instruction, `XInvR` at each
instruction, the frame's end by `fuelPerFrame`, and the end's place out of `xAt` to `stAt` -/
structure FrameOut (sy : Syms) (nmS : Names) (m0 : Machine) (m : Machine) (i : UInt8) : Prop where
  sites : ∀ j, EraseRange.SiteX (placesR sy nmS m0) (trace m i j)
  tiles : ∀ j, MapIn sy nmS m0 (trace m i j)
  xinv : ∀ j, XInvR sy nmS m0 m i j
  fend : (trace m i fuelPerFrame).frame = m.frame + 1
  pcOut : ¬ ((placesR sy nmS m0).xAt ≤ (frame m i).pc ∧ (frame m i).pc ≤ stAtOf sy m0 (placesR sy nmS m0))
  /-- round 35: the block buffer routine's read is in the block buffers -/
  readIn : ∀ j, ReadTiles.ReadIn (placesR sy nmS m0) (trace m i j)

theorem pcOut_of {F : Nat × UInt8} {B : AS} {m : Machine} (hs : Sim (envR sy nmS m0) F B m) (h : finX (placesR sy nmS m0) (stR sy nmS m0) B = true) :
    ¬ ((placesR sy nmS m0).xAt ≤ m.pc ∧ m.pc ≤ stAtOf sy m0 (placesR sy nmS m0)) := by
  simp only [finX, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  rw [hs.pc]
  intro ⟨h1, h2⟩
  rcases h with h | h
  · exact h h1
  · exact h h2

/-- **(ii) with the time: a frame from the control at 0 in a pattern of `L`**: from `RestB` with `noQ` (round 38; it was `sndQ`), `FrameOut`, and the frame ends in the
class of `L` or of `L6`; round 34: the block buffers' tiles and `XInvR` -/
theorem rec_frame2B (hK : BufferControl.keepCheck sy nmS m0 = true) {L L6 M6 N6 : List (List (Nat × UInt8))} (hO : recCheckB sy nmS m0 T L (L6, M6, N6) = true)
    {m : Machine} {i : UInt8} (hm : RoomCond (envR sy nmS m0) (refR m0) (RoomMusic.knownM nmS) m) (hc : InCls (RoomMusic.regM sy m0 nmS T) m)
    (hp : InPat (ctlI nmS) 0 L m) (hk : ∀ j, RestB (placesR sy nmS m0) (RoomMap.mapRef m0) noQ sndDot (trace m i j))
    (hz : m.ram.get! (SizeKeep.sizeI sy) &&& 0xFE = 0) (hV : MapIn sy nmS m0 m) :
    FrameOut sy nmS m0 m i ∧ (InPat (ctlI nmS) 0 L (frame m i) ∨ InPat (ctlI nmS) 6 L6 (frame m i) ∨
      (frame m i).ram.get! (placesR sy nmS m0).rtI ≠ rtR sy nmS m0) := by
  obtain ⟨_, h2, _, _, _⟩ := BufferControl.keep_parts hK
  obtain ⟨_, hc6, hL, hL6, w1, w2, _, _⟩ := recB_parts hO
  obtain ⟨hsc, w1'⟩ := walk1B_parts w1
  have hx := walk1B_x w1
  have hh := walk1B_h w1
  obtain ⟨hr0, _, hLS, _⟩ := size_parts hsc
  have w := EraseRange.vok_of_check w2
  have hsz : (refR m0).ram.size = 2048 := ((EraseRange.vok_of_check w1').starts _ (List.mem_singleton_self _)).1.szR
  have hI : (placesR sy nmS m0).offI < 2048 := w.places.offI
  obtain ⟨hv, s, hs1, hs2⟩ := hp
  have hm1 := cond_size (BufferControl.cond0 hm (hv.trans h2.symm)) hr0 hz
  have hm2 := cond_pat s hm1 hsz (hLS s hs1) hs2
  obtain ⟨h1, ⟨B, hf, hs⟩, h3, h4, h5, h6⟩ := ReadTiles.frameVI (R := RestB (placesR sy nmS m0) (RoomMap.mapRef m0) noQ sndDot)
    (I := MapIn sy nmS m0)
    (J := XInvR sy nmS m0 m i) (ChainColour.covF_splitC sy nmS m0 _) (ChainColour.spent_splitC sy nmS m0) w
    (fun hs hf hc2 hr ht => siteX_of_B hI hs hf (by simp only [chk2X, Bool.and_eq_true] at hc2; exact hc2.1) hh hr ht)
    (mapI_of w.places (fun A hA => by simp only [chk2X, chk2T, Bool.and_eq_true] at hA; exact hA.1.2)) (fun hr => hr.lateS)
    (List.mem_map_of_mem (f := fun s => (BufferRecords.refPat (refR m0) s, BufferRecords.knownPat (knownS sy nmS) s)) hs1) hm2 hc hk hV
    (xJ_of w hx (fun A hA => by simp only [chk2X, Bool.and_eq_true] at hA; exact hA.2)) xJs_of (xJ0_of hx)
  have h7 : ∀ j, ReadTiles.ReadIn (placesR sy nmS m0) (trace m i j) := fun j => by
    obtain ⟨A, a1, a2, a3⟩ := h6 j
    simp only [chk2X, chk2T, Bool.and_eq_true] at a3
    exact readIn_of_chk a1 a2 a3.1.2
  simp only [finAnd, Bool.and_eq_true] at hf
  exact ⟨⟨h1, h3, h4, h5, pcOut_of hs hf.2, h7⟩, ChainRecords.end0R hc6 (rtI_lt hx) (idx_of_all hL) (idx_of_all hL6) hf.1 hs⟩

/-- **(iii) with the time: a frame from the control at 6 in a pattern of `L6`** (a chain's first frame): from `RestB` with `noQ` (round 38; it was `sndQ`),
`FrameOut`; the half of `walk3H` that starts from the frame's pattern. Round 42: the frame ends in the class of `L` (the control at 0) or of `M6` (the
control at 6) -/
theorem rec_frame3B (hK : BufferControl.keepCheck sy nmS m0 = true) {L L6 M6 N6 : List (List (Nat × UInt8))} (hO : recCheckB sy nmS m0 T L (L6, M6, N6) = true)
    {m : Machine} {i : UInt8} (hm : RoomCond (envR sy nmS m0) (refR m0) (RoomMusic.knownM nmS) m) (hc : InCls (RoomMusic.regM sy m0 nmS T) m)
    (hp : InPat (ctlI nmS) 6 L6 m) (hk : ∀ j, RestB (placesR sy nmS m0) (RoomMap.mapRef m0) noQ sndDot (trace m i j))
    (hz : m.ram.get! (SizeKeep.sizeI sy) &&& 0xFE = 0) (hV : MapIn sy nmS m0 m) :
    FrameOut sy nmS m0 m i ∧ (InPat (ctlI nmS) 0 L (frame m i) ∨ InPat (ctlI nmS) 6 M6 (frame m i) ∨
      (frame m i).ram.get! (placesR sy nmS m0).rtI ≠ rtR sy nmS m0) := by
  obtain ⟨_, _, h3, _, _⟩ := BufferControl.keep_parts hK
  obtain ⟨hk1, hc6, hL, _, w1, _, w3h, _, hM6, _⟩ := recB_parts hO
  obtain ⟨hsc, w1'⟩ := walk1B_parts w1
  have hx := walk1B_x w1
  have hh := walk1B_h w1
  obtain ⟨_, hr6, _, hL6S⟩ := size_parts hsc
  obtain ⟨hv, s, hs0, hs2⟩ := hp
  -- round 38: the half of walk (iii) that starts from the frame's pattern
  obtain ⟨L6', w3, hs1⟩ := walk3H_mem w3h hs0
  have w := EraseRange.vok_of_check w3
  have hsz0 : (refR m0).ram.size = 2048 := ((EraseRange.vok_of_check w1').starts _ (List.mem_singleton_self _)).1.szR
  have hI : (placesR sy nmS m0).offI < 2048 := w.places.offI
  have hm1 := cond_size (r := ref6 nmS m0) (BufferControl.cond6 hm hk1 (by rw [hsz0]; exact h3) hv) hr6 hz
  have hsz : (ref6 nmS m0).ram.size = 2048 := by
    show ((refR m0).ram.set! (ctlI nmS) 6).size = 2048
    rw [PipeTransitionAll.ba_size_set, hsz0]
  have hm2 := cond_pat s hm1 hsz (hL6S s hs0) hs2
  obtain ⟨h1, ⟨B, hf, hs⟩, h3, h4, h5, h6⟩ := ReadTiles.frameVI (R := RestB (placesR sy nmS m0) (RoomMap.mapRef m0) noQ sndDot)
    (I := MapIn sy nmS m0)
    (J := XInvR sy nmS m0 m i) (ChainColour.covF_splitC sy nmS m0 _) (ChainColour.spent_splitC sy nmS m0) w
    (fun hs hf hc2 hr ht => siteX_of_B hI hs hf (by simp only [chk2X, Bool.and_eq_true] at hc2; exact hc2.1) hh hr ht)
    (mapI_of w.places (fun A hA => by simp only [chk2X, chk2T, Bool.and_eq_true] at hA; exact hA.1.2)) (fun hr => hr.lateS)
    (List.mem_map_of_mem (f := fun s => (BufferRecords.refPat (ref6 nmS m0) s, BufferRecords.knownPat (knownS sy nmS) s)) hs1) hm2 hc hk hV
    (xJ_of w hx (fun A hA => by simp only [chk2X, Bool.and_eq_true] at hA; exact hA.2)) xJs_of (xJ0_of hx)
  have h7 : ∀ j, ReadTiles.ReadIn (placesR sy nmS m0) (trace m i j) := fun j => by
    obtain ⟨A, a1, a2, a3⟩ := h6 j
    simp only [chk2X, chk2T, Bool.and_eq_true] at a3
    exact readIn_of_chk a1 a2 a3.1.2
  simp only [finAnd, Bool.and_eq_true] at hf
  exact ⟨⟨h1, h3, h4, h5, pcOut_of hs hf.2, h7⟩, ChainRecords.end0R hc6 (rtI_lt hx) (idx_of_all hL) (idx_of_all hM6) hf.1 hs⟩

/-- **(vi) with the time: a frame from the control at 6 in a pattern of `M6`** (round 42: a chain's second frame, the offset below `ChainRecords.offTop`;
round 44: any pattern of `M6`): from `RestB` with `noQ`, `FrameOut`; `Off` is proved (the walk keeps the offset and the game timer's counter apart); the part
of `walk6H` that starts from the frame's pattern. Round 44: the frame ends in the class of `L` (the control at 0) or of `N6` (the control at 6) -/
theorem rec_frame6B (hK : BufferControl.keepCheck sy nmS m0 = true) {L L6 M6 N6 : List (List (Nat × UInt8))} (hO : recCheckB sy nmS m0 T L (L6, M6, N6) = true)
    {m : Machine} {i : UInt8} (hm : RoomCond (envR sy nmS m0) (refR m0) (RoomMusic.knownM nmS) m) (hc : InCls (RoomMusic.regM sy m0 nmS T) m)
    (hp : InPat (ctlI nmS) 6 M6 m) (hk : ∀ j, RestB (placesR sy nmS m0) (RoomMap.mapRef m0) noQ sndDot (trace m i j))
    (hz : m.ram.get! (SizeKeep.sizeI sy) &&& 0xFE = 0) (hV : MapIn sy nmS m0 m) :
    FrameOut sy nmS m0 m i ∧ (InPat (ctlI nmS) 0 L (frame m i) ∨ InPat (ctlI nmS) 6 N6 (frame m i) ∨
      (frame m i).ram.get! (placesR sy nmS m0).rtI ≠ rtR sy nmS m0) := by
  obtain ⟨_, _, h3, _, _⟩ := BufferControl.keep_parts hK
  obtain ⟨hk1, hc6, hL, _, w1, _, _, _, hM6, _, hN6, w6h, _⟩ := recB_parts hO
  obtain ⟨hsc, w1'⟩ := walk1B_parts w1
  have hx := walk1B_x w1
  have hh := walk1B_h w1
  obtain ⟨_, hr6, _, _⟩ := size_parts hsc
  obtain ⟨hv, s, hs0, hs2⟩ := hp
  -- the part of walk (vi) that starts from the frame's pattern
  obtain ⟨M', w6, hs1⟩ := walk6H_mem w6h hs0
  have w := EraseRange.vok_of_check w6
  have hsz0 : (refR m0).ram.size = 2048 := ((EraseRange.vok_of_check w1').starts _ (List.mem_singleton_self _)).1.szR
  have hI : (placesR sy nmS m0).offI < 2048 := w.places.offI
  have hm1 := cond_size (r := ref6 nmS m0) (BufferControl.cond6 hm hk1 (by rw [hsz0]; exact h3) hv) hr6 hz
  have hsz : (ref6 nmS m0).ram.size = 2048 := by
    show ((refR m0).ram.set! (ctlI nmS) 6).size = 2048
    rw [PipeTransitionAll.ba_size_set, hsz0]
  have hm2 := cond_pat s hm1 hsz (hM6 s hs0) hs2
  obtain ⟨h1, ⟨B, hf, hs⟩, h3, h4, h5, h6⟩ := ReadTiles.frameVI (R := RestB (placesR sy nmS m0) (RoomMap.mapRef m0) noQ sndDot)
    (I := MapIn sy nmS m0)
    (J := XInvR sy nmS m0 m i) (ChainColour.covF_splitC sy nmS m0 _) (ChainColour.spent_splitC sy nmS m0) w
    (fun hs hf hc2 hr ht => siteX_of_B hI hs hf (by simp only [chk2X, Bool.and_eq_true] at hc2; exact hc2.1) hh hr ht)
    (mapI_of w.places (fun A hA => by simp only [chk2X, chk2T, Bool.and_eq_true] at hA; exact hA.1.2)) (fun hr => hr.lateS)
    (List.mem_map_of_mem (f := fun s => (BufferRecords.refPat (ref6 nmS m0) s, BufferRecords.knownPat (knownS sy nmS) s)) hs1) hm2 hc hk hV
    (xJ_of w hx (fun A hA => by simp only [chk2X, Bool.and_eq_true] at hA; exact hA.2)) xJs_of (xJ0_of hx)
  have h7 : ∀ j, ReadTiles.ReadIn (placesR sy nmS m0) (trace m i j) := fun j => by
    obtain ⟨A, a1, a2, a3⟩ := h6 j
    simp only [chk2X, chk2T, Bool.and_eq_true] at a3
    exact readIn_of_chk a1 a2 a3.1.2
  simp only [finAnd, Bool.and_eq_true] at hf
  exact ⟨⟨h1, h3, h4, h5, pcOut_of hs hf.2, h7⟩, ChainRecords.end0R hc6 (rtI_lt hx) (idx_of_all hL) (idx_of_all hN6) hf.1 hs⟩

/-- **(viii) with the time: a frame from the control at 6 in a pattern of `N6`** (round 44: a chain's third frame): from `RestB` with `noQ`, and `Off` on
each instruction where the control of the screen's buffers is 6, `FrameOut` (round 44, `ChainColour`: `Off` where the control is not 6 is proved: the walk knows the
game timer's counter and the frame counter's low bits). Round 46 (`ChainEnd`, the walk `walk8E`): the frame ends in the class of `L` (the control at 0), or
with the control at 6, or with another routine -/
theorem rec_frame8E (hK : BufferControl.keepCheck sy nmS m0 = true) {L L6 M6 N6 : List (List (Nat × UInt8))} (hO : recCheckB sy nmS m0 T L (L6, M6, N6) = true)
    {m : Machine} {i : UInt8} (hm : RoomCond (envR sy nmS m0) (refR m0) (RoomMusic.knownM nmS) m) (hc : InCls (RoomMusic.regM sy m0 nmS T) m)
    (hp : InPat (ctlI nmS) 6 N6 m) (hk : ∀ j, RestB (placesR sy nmS m0) (RoomMap.mapRef m0) noQ sndDot (trace m i j))
    (ho : ∀ j, (trace m i j).ram.get! (ctlI nmS) = 6 → SiteParts.Off (placesR sy nmS m0) (trace m i j)) (hz : m.ram.get! (SizeKeep.sizeI sy) &&& 0xFE = 0)
    (hV : MapIn sy nmS m0 m) : FrameOut sy nmS m0 m i ∧ (InPat (ctlI nmS) 0 L (frame m i) ∨ (frame m i).ram.get! (ctlI nmS) = 6 ∨
      (frame m i).ram.get! (placesR sy nmS m0).rtI ≠ rtR sy nmS m0) := by
  obtain ⟨_, _, h3, _, _⟩ := BufferControl.keep_parts hK
  obtain ⟨hk1, hc6, hL, _, w1, _, _, _, _, _, hN6, _, w8h⟩ := recB_parts hO
  obtain ⟨hsc, w1'⟩ := walk1B_parts w1
  have hx := walk1B_x w1
  have hh := walk1B_h w1
  obtain ⟨_, hr6, _, _⟩ := size_parts hsc
  obtain ⟨hv, s, hs0, hs2⟩ := hp
  obtain ⟨N', w8, hs1⟩ := walk8H_mem w8h hs0
  have w := EraseRange.vok_of_check w8
  have hsz0 : (refR m0).ram.size = 2048 := ((EraseRange.vok_of_check w1').starts _ (List.mem_singleton_self _)).1.szR
  have hI : (placesR sy nmS m0).offI < 2048 := w.places.offI
  have hm1 := cond_size (r := ref6 nmS m0) (BufferControl.cond6 hm hk1 (by rw [hsz0]; exact h3) hv) hr6 hz
  have hsz : (ref6 nmS m0).ram.size = 2048 := by
    show ((refR m0).ram.set! (ctlI nmS) 6).size = 2048
    rw [PipeTransitionAll.ba_size_set, hsz0]
  have hm2 := cond_pat s hm1 hsz (hN6 s hs0) hs2
  have hQ : ∀ {F : Nat × UInt8} {A : AS} {m' : Machine}, Sim (envR sy nmS m0) F A m' → EraseRange.FOK A.log m' →
      chk8X (ctlI nmS) (placesR sy nmS m0) (envR sy nmS m0) (RoomMusic.regM sy m0 nmS T) (spR sy nmS m0) (stR sy nmS m0) (rtR sy nmS m0) A = true →
      (RestB (placesR sy nmS m0) (RoomMap.mapRef m0) noQ sndDot m' ∧ (m'.ram.get! (ctlI nmS) = 6 → SiteParts.Off (placesR sy nmS m0) m')) →
      MapIn sy nmS m0 m' → EraseRange.SiteX (placesR sy nmS m0) m' := by
    intro F A m' hs hf hc2 hr ht
    simp only [chk8X, Bool.and_eq_true] at hc2
    obtain ⟨hc4, h6⟩ := hc2
    simp only [chk4X, chk4T, chk4R, Bool.and_eq_true] at hc4
    exact ⟨late_of_time hs hc4.1.1.1.2, BufferRecords.reads_all hs hc4.1.1.1.1, read_of_chkF hs hf hc4.1.2 hh ht.1 ht.2 hr.1.headFree,
      erase_of_ok4 hs hc4.1.1.2, ChainColour.off_of_ok6 hc6 hI hs h6 hr.2⟩
  obtain ⟨h1, ⟨B, hf, hs⟩, h3, h4, h5, h6⟩ := ReadTiles.frameVI
    (R := fun m' => RestB (placesR sy nmS m0) (RoomMap.mapRef m0) noQ sndDot m' ∧ (m'.ram.get! (ctlI nmS) = 6 → SiteParts.Off (placesR sy nmS m0) m'))
    (I := MapIn sy nmS m0) (J := XInvR sy nmS m0 m i) (ChainColour.covF_splitC sy nmS m0 _) (ChainColour.spent_splitC sy nmS m0) w hQ
    (mapI_of (chk := chk8X (ctlI nmS) (placesR sy nmS m0) (envR sy nmS m0) (RoomMusic.regM sy m0 nmS T) (spR sy nmS m0) (stR sy nmS m0) (rtR sy nmS m0))
      (R := fun m' => RestB (placesR sy nmS m0) (RoomMap.mapRef m0) noQ sndDot m' ∧ (m'.ram.get! (ctlI nmS) = 6 → SiteParts.Off (placesR sy nmS m0) m'))
      w.places (fun A hA => by simp only [chk8X, chk4X, chk4T, Bool.and_eq_true] at hA; exact hA.1.1.2)) (fun hr => hr.1.lateS)
    (List.mem_map_of_mem (f := fun s => (BufferRecords.refPat (ref6 nmS m0) s, BufferRecords.knownPat (knownS sy nmS) s)) hs1) hm2 hc
    (fun j => ⟨hk j, ho j⟩) hV
    (xJ_of (chk := chk8X (ctlI nmS) (placesR sy nmS m0) (envR sy nmS m0) (RoomMusic.regM sy m0 nmS T) (spR sy nmS m0) (stR sy nmS m0) (rtR sy nmS m0))
      (R := fun m' => RestB (placesR sy nmS m0) (RoomMap.mapRef m0) noQ sndDot m' ∧ (m'.ram.get! (ctlI nmS) = 6 → SiteParts.Off (placesR sy nmS m0) m'))
      (I := MapIn sy nmS m0) w hx (fun A hA => by simp only [chk8X, chk4X, Bool.and_eq_true] at hA; exact hA.1.2)) xJs_of (xJ0_of hx)
  have h7 : ∀ j, ReadTiles.ReadIn (placesR sy nmS m0) (trace m i j) := fun j => by
    obtain ⟨A, a1, a2, a3⟩ := h6 j
    simp only [chk8X, chk4X, chk4T, Bool.and_eq_true] at a3
    exact readIn_of_chk a1 a2 a3.1.1.2
  simp only [finAnd, Bool.and_eq_true] at hf
  refine ⟨⟨h1, h3, h4, h5, pcOut_of hs hf.2, h7⟩, ?_⟩
  rcases ChainRecords.end0R hc6 (rtI_lt hx) (idx_of_all hL) ChainEnd.anyEnd_idx hf.1 hs with e | e | e
  · exact Or.inl e
  · exact Or.inr (Or.inl e.1)
  · exact Or.inr (Or.inr e)

/-- **(i) with the time at the back jumps: a frame from the control at 0** with nothing known of the buffers: from `RestU` with `scrL` and `SoundTime.scrDot`
(round 39; it was `scrQ` and `sndDot`), `FrameOut`, and the frame ends in the class of `L` or of `L6` -/
theorem rec_frame1B (hK : BufferControl.keepCheck sy nmS m0 = true) {L L6 M6 N6 : List (List (Nat × UInt8))} (hO : recCheckB sy nmS m0 T L (L6, M6, N6) = true)
    {m : Machine} {i : UInt8} (hm : RoomCond (envR sy nmS m0) (refR m0) (RoomMusic.knownM nmS) m) (hc : InCls (RoomMusic.regM sy m0 nmS T) m)
    (hv : m.ram.get! (ctlI nmS) = 0) (hk : ∀ j, RestU (placesR sy nmS m0) (RoomMap.mapRef m0) (SiteParts.ptrS sy m0) (scrL sy m0) SoundTime.scrDot (trace m i j))
    (hz : m.ram.get! (SizeKeep.sizeI sy) &&& 0xFE = 0) (hV : MapIn sy nmS m0 m) :
    FrameOut sy nmS m0 m i ∧ (InPat (ctlI nmS) 0 L (frame m i) ∨ InPat (ctlI nmS) 6 L6 (frame m i) ∨
      (frame m i).ram.get! (placesR sy nmS m0).rtI ≠ rtR sy nmS m0) := by
  obtain ⟨_, h2, _, _, _⟩ := BufferControl.keep_parts hK
  obtain ⟨_, hc6, hL, hL6, w1, _, _, _⟩ := recB_parts hO
  obtain ⟨hsc, w1'⟩ := walk1B_parts w1
  have hx := walk1B_x w1
  have hh := walk1B_h w1
  obtain ⟨hr0, _, _, _⟩ := size_parts hsc
  have w := EraseRange.vok_of_check w1'
  have hI : (placesR sy nmS m0).offI < 2048 := w.places.offI
  have hQ : ∀ {F : Nat × UInt8} {A : AS} {m' : Machine}, Sim (envR sy nmS m0) F A m' → EraseRange.FOK A.log m' →
      chk1X (placesR sy nmS m0) (envR sy nmS m0) (SiteParts.ptrS sy m0) (RoomMusic.regM sy m0 nmS T) (spR sy nmS m0) (stR sy nmS m0) (rtR sy nmS m0) A = true →
      RestU (placesR sy nmS m0) (RoomMap.mapRef m0) (SiteParts.ptrS sy m0) (scrL sy m0) SoundTime.scrDot m' → MapIn sy nmS m0 m' →
      EraseRange.SiteX (placesR sy nmS m0) m' := by
    intro F A m' hs hf hc2 hr ht
    simp only [chk1X, chk1T, chk1R, SiteParts.chk0, Bool.and_eq_true] at hc2
    exact ⟨late_of_time hs hc2.1.1.1.2, SiteParts.reads_of_ok hs hc2.1.1.1.1.2 hr.reads, read_of_chkF hs hf hc2.1.2 hh ht.1 ht.2 hr.headFree,
      erase_of_ok4 hs hc2.1.1.2, SiteParts.off_of_ok hI hs hc2.1.1.1.1.1⟩
  obtain ⟨h1, ⟨B, hf, hs⟩, h3, h4, h5, h6⟩ := ReadTiles.frameVI (R := RestU (placesR sy nmS m0) (RoomMap.mapRef m0) (SiteParts.ptrS sy m0) (scrL sy m0) SoundTime.scrDot)
    (I := MapIn sy nmS m0) (J := XInvR sy nmS m0 m i) (SoundLoops.covF_splitR sy nmS m0 _) (SoundLoops.spent_splitR sy nmS m0) w hQ
    (mapI_of w.places (fun A hA => by simp only [chk1X, chk1T, Bool.and_eq_true] at hA; exact hA.1.2)) (fun hr => hr.lateS)
    (List.mem_singleton_self _) (cond_size (BufferControl.cond0 hm (hv.trans h2.symm)) hr0 hz) hc hk hV
    (xJ_of w hx (fun A hA => by simp only [chk1X, Bool.and_eq_true] at hA; exact hA.2)) xJs_of (xJ0_of hx)
  have h7 : ∀ j, ReadTiles.ReadIn (placesR sy nmS m0) (trace m i j) := fun j => by
    obtain ⟨A, a1, a2, a3⟩ := h6 j
    simp only [chk1X, chk1T, Bool.and_eq_true] at a3
    exact readIn_of_chk a1 a2 a3.1.2
  simp only [finAnd, Bool.and_eq_true] at hf
  exact ⟨⟨h1, h3, h4, h5, pcOut_of hs hf.2, h7⟩, ChainRecords.end0R hc6 (rtI_lt hx) (idx_of_all hL) (idx_of_all hL6) hf.1 hs⟩

/-- **(iv) with the time at the back jumps: a frame from the control at 6** with nothing known of the buffers: from `RestU` with `scrL` and `SoundTime.scrDot`
(round 39; it was `scrQ` and `sndDot`) and `Off`, `FrameOut` -/
theorem rec_frame4B (hK : BufferControl.keepCheck sy nmS m0 = true) {L L6 M6 N6 : List (List (Nat × UInt8))} (hO : recCheckB sy nmS m0 T L (L6, M6, N6) = true)
    {m : Machine} {i : UInt8} (hm : RoomCond (envR sy nmS m0) (refR m0) (RoomMusic.knownM nmS) m) (hc : InCls (RoomMusic.regM sy m0 nmS T) m)
    (hv : m.ram.get! (ctlI nmS) = 6) (hk : ∀ j, RestU (placesR sy nmS m0) (RoomMap.mapRef m0) (SiteParts.ptrS sy m0) (scrL sy m0) SoundTime.scrDot (trace m i j))
    (ho : ∀ j, SiteParts.Off (placesR sy nmS m0) (trace m i j)) (hz : m.ram.get! (SizeKeep.sizeI sy) &&& 0xFE = 0)
    (hV : MapIn sy nmS m0 m) : FrameOut sy nmS m0 m i := by
  obtain ⟨_, _, h3, _, _⟩ := BufferControl.keep_parts hK
  obtain ⟨hk1, _, _, _, w1, _, _, w4, _⟩ := recB_parts hO
  obtain ⟨hsc, w1'⟩ := walk1B_parts w1
  have hx := walk1B_x w1
  have hh := walk1B_h w1
  obtain ⟨_, hr6, _, _⟩ := size_parts hsc
  have w := EraseRange.vok_of_check w4
  have hsz0 : (refR m0).ram.size = 2048 := ((EraseRange.vok_of_check w1').starts _ (List.mem_singleton_self _)).1.szR
  have hm1 := cond_size (r := ref6 nmS m0) (BufferControl.cond6 hm hk1 (by rw [hsz0]; exact h3) hv) hr6 hz
  have hQ : ∀ {F : Nat × UInt8} {A : AS} {m' : Machine}, Sim (envR sy nmS m0) F A m' → EraseRange.FOK A.log m' →
      chk4X (placesR sy nmS m0) (envR sy nmS m0) (SiteParts.ptrS sy m0) (RoomMusic.regM sy m0 nmS T) (spR sy nmS m0) (stR sy nmS m0) (rtR sy nmS m0) A = true →
      (RestU (placesR sy nmS m0) (RoomMap.mapRef m0) (SiteParts.ptrS sy m0) (scrL sy m0) SoundTime.scrDot m' ∧ SiteParts.Off (placesR sy nmS m0) m') →
      MapIn sy nmS m0 m' → EraseRange.SiteX (placesR sy nmS m0) m' := by
    intro F A m' hs hf hc2 hr ht
    simp only [chk4X, chk4T, chk4R, Bool.and_eq_true] at hc2
    exact ⟨late_of_time hs hc2.1.1.1.2, SiteParts.reads_of_ok hs hc2.1.1.1.1 hr.1.reads, read_of_chkF hs hf hc2.1.2 hh ht.1 ht.2 hr.1.headFree,
      erase_of_ok4 hs hc2.1.1.2, hr.2⟩
  obtain ⟨h1, ⟨B, hf, hs⟩, h3, h4, h5, h6⟩ := ReadTiles.frameVI
    (R := fun m' => RestU (placesR sy nmS m0) (RoomMap.mapRef m0) (SiteParts.ptrS sy m0) (scrL sy m0) SoundTime.scrDot m' ∧ SiteParts.Off (placesR sy nmS m0) m')
    (I := MapIn sy nmS m0) (J := XInvR sy nmS m0 m i) (SoundLoops.covF_splitR sy nmS m0 _) (SoundLoops.spent_splitR sy nmS m0) w hQ
    (mapI_of (chk := chk4X (placesR sy nmS m0) (envR sy nmS m0) (SiteParts.ptrS sy m0) (RoomMusic.regM sy m0 nmS T) (spR sy nmS m0) (stR sy nmS m0) (rtR sy nmS m0))
      (R := fun m' => RestU (placesR sy nmS m0) (RoomMap.mapRef m0) (SiteParts.ptrS sy m0) (scrL sy m0) SoundTime.scrDot m' ∧ SiteParts.Off (placesR sy nmS m0) m') w.places
      (fun A hA => by simp only [chk4X, chk4T, Bool.and_eq_true] at hA; exact hA.1.2)) (fun hr => hr.1.lateS)
    (List.mem_singleton_self _) hm1 hc (fun j => ⟨hk j, ho j⟩) hV
    (xJ_of (chk := chk4X (placesR sy nmS m0) (envR sy nmS m0) (SiteParts.ptrS sy m0) (RoomMusic.regM sy m0 nmS T) (spR sy nmS m0) (stR sy nmS m0) (rtR sy nmS m0))
      (R := fun m' => RestU (placesR sy nmS m0) (RoomMap.mapRef m0) (SiteParts.ptrS sy m0) (scrL sy m0) SoundTime.scrDot m' ∧ SiteParts.Off (placesR sy nmS m0) m')
      (I := MapIn sy nmS m0) w hx (fun A hA => by simp only [chk4X, Bool.and_eq_true] at hA; exact hA.2)) xJs_of (xJ0_of hx)
  have h7 : ∀ j, ReadTiles.ReadIn (placesR sy nmS m0) (trace m i j) := fun j => by
    obtain ⟨A, a1, a2, a3⟩ := h6 j
    simp only [chk4X, chk4T, Bool.and_eq_true] at a3
    exact readIn_of_chk a1 a2 a3.1.2
  exact ⟨h1, h3, h4, h5, pcOut_of hs hf, h7⟩

end

/-! ## The room's frames -/

section
open PipeChangeEnd (Data InRowsT)
open BufferRecords (U InPat)
open ChainRecords (U2 u2_next)
open ChainEnd (U4 u4_six u4_four)
open EntryBuffer (ctlI)
open ScreenPage (placesR envR refR)
variable {sy : Syms} {nm nmS : Names} {d : Data} {m0 : Machine}

/-- **`SiteOK` on every instruction of every frame of the room, with the time from the walks at the loops' back jumps**: as `RoomLate.late_sites_of_rows`, but
no `Late` is asked. On the frames `U` (the room's first frame and the frames after a frame that starts with the control at 6) until round 38 the back jumps of the
screen update's loop and of the sound routine run at dot `sndDot` or earlier (`LateS scrQ`), and from round 39 the back jumps of the screen update's loop at dot
`SoundTime.scrDot` or earlier (`LateS scrL scrDot`); on the other frames, until round 37, the back jumps of the sound routine
(`LateS sndQ`), and from round 38 nothing (`SoundLoops`, `noQ`). Round 34:
of `Read` only the head's half is asked (`ReadTiles.ReadH`): the block buffers hold tiles of the list at the room's first control (`RoomMap.tiles_of_rows`)
and the walks carry it through every instruction of every frame. Round 35: in place of the head's half, the head's cell free in the map (`ReadTiles.HeadFree`;
the walks carry the map's bits too, `ReadTiles.ZeroIn`, `MapIn`), and no `Xbit`: before the entering frame the side pipe's read is not run (`SideRead.no_xAt`),
and on the entering frame `Xbit` comes from the walk of `HeadSide` (its check is part of walk (i), `walk1B_c`). Round 42: the time and the reads through the
screen update's pointer are asked only on the frames `U2` (the room's first frame and the frames after two frames that start with the control at 6): a chain's
first frame ends in the class of `L` or of `M6` (`rec_frame3B`), and a chain's second frame is walked from `M6` (`rec_frame6B`, round 42 also `rec_frame7B`).
Round 44: `Off` is asked only from a chain's third frame on: the walk (vi) takes every pattern of `M6` (its search keeps the game timer's counter apart), and
it ends in the class of `L` or of `N6` (`rec_frame6B`); a chain's third frame is walked from `N6` (`rec_frame8C`, `ChainColour`: `Off` from `off6` only where the
control is 6, that is after a coin in that frame; else proved); so the time and the reads
through the screen update's pointer are asked only on the frames `U3` (the room's first frame and the frames after three frames that start with the control at
6). Round 46 (`ChainEnd`): a chain's third frame ends in the class of `L` or with the control at 6 (`rec_frame8E`), so the time and the reads are asked only
on the frames `U4` (the room's first frame, a chain's fourth frame and later ones, and the frame after a chain of four or more). -/
theorem loop_sites_of_rows {V : List (Machine × List Nat)} {T : List StepWrites.SState} {L L6 M6 N6 : List (List (Nat × UInt8))}
    (hF : RoomMap.MapFacts sy nmS m0) (hc : RoomMap.startCheckT sy nm d (PipeTransition.entry m0) nmS m0 = true) (hK : BufferControl.keepCheck sy nmS m0 = true)
    (hs : BufferControl.startCheckC sy nm d (PipeTransition.entry m0) nmS m0 = true) (hM : RoomMusic.Facts sy m0 nm d V nmS T)
    (hO : recCheckB sy nmS m0 T L (L6, M6, N6) = true)
    {seq : Nat → Machine} {inp : Nat → UInt8} (next : ∀ n, seq (n + 1) = frame (seq n) (inp n)) {b a : Nat}
    (hin : InRowsT sy nm d (PipeTransition.entry m0) (seq b)) (hctl : controllable sy (seq b) = true) (h0 : ScreenPage.Room sy nmS m0 (seq b))
    (rest : ∀ n, b ≤ n → n < a → ∀ j, ReadTiles.HeadFree (placesR sy nmS m0) (RoomMap.mapRef m0) (trace (seq n) (inp n) j))
    (lateU : ∀ n, b ≤ n → n < a → U4 (ctlI nmS) seq b n → ∀ j, LateS (scrL sy m0) SoundTime.scrDot (trace (seq n) (inp n) j))
    (reads : ∀ n, b ≤ n → n < a → U4 (ctlI nmS) seq b n → ∀ j, SiteParts.ReadsAt (SiteParts.ptrS sy m0) (trace (seq n) (inp n) j))
    (off6 : ∀ n, b < n → n < a → (seq n).ram.get! (ctlI nmS) = 6 → (seq (n - 1)).ram.get! (ctlI nmS) = 6 →
      (b + 1 < n ∧ (seq (n - 2)).ram.get! (ctlI nmS) = 6) → ∀ j,
      ((b + 2 < n ∧ (seq (n - 3)).ram.get! (ctlI nmS) = 6) ∨ (trace (seq n) (inp n) j).ram.get! (ctlI nmS) = 6) →
      Off (placesR sy nmS m0) (trace (seq n) (inp n) j))
    (stay : ∀ n, b ≤ n → n < a → (seq n).ram.get! (placesR sy nmS m0).rtI = (refR m0).ram.get! (placesR sy nmS m0).rtI)
    (hkR : SizeKeep.KeepOK sy nmS m0 (SizeKeep.sizeI sy) (SizeKeep.refSize sy m0)) (hk0 : SizeKeep.KeepOK sy nmS m0 (SizeKeep.sizeI sy) 0)
    (hsz : (seq b).ram.get! (SizeKeep.sizeI sy) = SizeKeep.refSize sy m0 ∨ (seq b).ram.get! (SizeKeep.sizeI sy) = 0) :
    ∀ n, b ≤ n → n < a → ∀ j, SiteOK (placesR sy nmS m0) (trace (seq n) (inp n) j) := by
  have hr0 : (refR m0).ram.get! (SizeKeep.sizeI sy) &&& 0xFE = 0 := (size_parts (walk1B_parts (recB_parts hO).2.2.2.2.1).1).1
  have hq : RoomMusic.emq nmS < 2048 := by
    have : RoomMusic.emq nmS ≤ 0x7FF := Nat.and_le_right
    omega
  obtain ⟨hx, ht⟩ := RoomMusic.start_of_invL hq hM.bit hM.start hin hctl
  have hm0 : RoomCond (envR sy nmS m0) (refR m0) (RoomMusic.knownM nmS) (seq b) := RoomMusic.roomCond_append h0 hx
  have hb0 : (seq b).ram.get! (ctlI nmS) = 0 := (BufferControl.start_ctl hs hin hctl).trans (BufferControl.keep_parts hK).2.1
  have key : ∀ k, b + k ≤ a → (∀ n, b ≤ n → n < b + k → ∀ j, SiteOK (placesR sy nmS m0) (trace (seq n) (inp n) j)) ∧
      (b + k < a → RoomCond (envR sy nmS m0) (refR m0) (RoomMusic.knownM nmS) (seq (b + k)) ∧ InCls (RoomMusic.regM sy m0 nmS T) (seq (b + k)) ∧
        (InPat (ctlI nmS) 0 L (seq (b + k)) ∨ InPat (ctlI nmS) 6 L6 (seq (b + k)) ∨
          (InPat (ctlI nmS) 6 M6 (seq (b + k)) ∧ b < b + k ∧ (seq (b + k - 1)).ram.get! (ctlI nmS) = 6) ∨
          (InPat (ctlI nmS) 6 N6 (seq (b + k)) ∧ b + 1 < b + k ∧ (seq (b + k - 1)).ram.get! (ctlI nmS) = 6 ∧ (seq (b + k - 2)).ram.get! (ctlI nmS) = 6) ∨
          U4 (ctlI nmS) seq b (b + k)) ∧
        MapIn sy nmS m0 (seq (b + k))) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun n h1 h2 => by omega, fun _ => ⟨hm0, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by rw [Nat.add_zero]; exact ⟨RoomMap.tiles_of_rows hc hin hctl, ReadTiles.zero_of_rows hF hc hin hctl⟩⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨sites, hmk⟩ := ih (by omega)
      obtain ⟨hmc, hcls, hC, hV⟩ := hmk (by omega)
      have hctl06 := BufferControl.ctl_of_rows hF hc hK hs next hin hctl (a := b + k) sites (fun q a1 a2 => stay q a1 (by omega)) (b + k) (by omega) (Nat.le_refl _)
      have hR := rest (b + k) (by omega) (by omega)
      -- the size at the frame's start: the frames before keep it (`SizeKeep.byte_all`)
      have hz : (seq (b + k)).ram.get! (SizeKeep.sizeI sy) &&& 0xFE = 0 := by
        rcases hsz with e0 | e0
        · rw [SizeKeep.byte_all hkR next h0 e0 sites (fun q a1 a2 => stay q a1 (by omega)) (b + k) (by omega) (Nat.le_refl _)]
          exact hr0
        · rw [SizeKeep.byte_all hk0 next h0 e0 sites (fun q a1 a2 => stay q a1 (by omega)) (b + k) (by omega) (Nat.le_refl _)]
          rfl
      have hRS : U4 (ctlI nmS) seq b (b + k) → ∀ j, RestU (placesR sy nmS m0) (RoomMap.mapRef m0) (SiteParts.ptrS sy m0) (scrL sy m0) SoundTime.scrDot (trace (seq (b + k)) (inp (b + k)) j) :=
        fun hu j => ⟨reads (b + k) (by omega) (by omega) hu j, hR j, lateU (b + k) (by omega) (by omega) hu j⟩
      have hRT : ∀ j, RestB (placesR sy nmS m0) (RoomMap.mapRef m0) noQ sndDot (trace (seq (b + k)) (inp (b + k)) j) := fun j =>
        ⟨lateS_noQ sndDot _, hR j⟩
      -- the class of the next frame (round 42: also `M6` after a chain's first frame; round 44: `N6` after a chain's second frame, and `U3` after a chain's
      -- third frame; round 46: `L` after a chain's third frame that ends with the control at 0, `U4` after one that ends with it at 6 and after a chain's
      -- fourth frame or a later one)
      -- the frame `b + k`: `FrameOut`, and the class of the next frame; the block buffers' tiles at its end
      have hnow0 : FrameOut sy nmS m0 (seq (b + k)) (inp (b + k)) ∧
          (InPat (ctlI nmS) 0 L (frame (seq (b + k)) (inp (b + k))) ∨ InPat (ctlI nmS) 6 L6 (frame (seq (b + k)) (inp (b + k))) ∨
            (InPat (ctlI nmS) 6 M6 (frame (seq (b + k)) (inp (b + k))) ∧ (seq (b + k)).ram.get! (ctlI nmS) = 6) ∨
            (InPat (ctlI nmS) 6 N6 (frame (seq (b + k)) (inp (b + k))) ∧ (seq (b + k)).ram.get! (ctlI nmS) = 6 ∧ b < b + k ∧
              (seq (b + k - 1)).ram.get! (ctlI nmS) = 6) ∨ U4 (ctlI nmS) seq b (b + k + 1) ∨
            (frame (seq (b + k)) (inp (b + k))).ram.get! (placesR sy nmS m0).rtI ≠ rtR sy nmS m0) ∧
          MapIn sy nmS m0 (frame (seq (b + k)) (inp (b + k))) := by
        by_cases hu : U4 (ctlI nmS) seq b (b + k)
        · rcases hctl06 with h0' | h6
          · obtain ⟨h1, h2⟩ := rec_frame1B hK hO hmc hcls h0' (hRS hu) hz hV
            refine ⟨h1, ?_, ReadTiles.inv_end h1.tiles⟩
            rcases h2 with h2 | h2 | h2
            · exact Or.inl h2
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))
          · -- the three frames before started with the control at 6 too
            have hprev : b + 2 < b + k ∧ (seq (b + k - 1)).ram.get! (ctlI nmS) = 6 ∧ (seq (b + k - 2)).ram.get! (ctlI nmS) = 6 ∧
                (seq (b + k - 3)).ram.get! (ctlI nmS) = 6 := by
              rcases hu with e | ⟨e1, e2, e3, e4, _⟩
              · exfalso
                have hk0 : k = 0 := by omega
                rw [hk0, Nat.add_zero, hb0] at h6
                exact absurd h6 (by decide)
              · exact ⟨e1, e2, e3, e4⟩
            -- round 44: a chain's fourth frame or later, `Off` from `off6` on every instruction
            have h1 := rec_frame4B hK hO hmc hcls h6 (hRS hu)
              (fun j => off6 (b + k) (by omega) (by omega) h6 hprev.2.1 ⟨by omega, hprev.2.2.1⟩ j (Or.inl ⟨hprev.1, hprev.2.2.2⟩)) hz hV
            exact ⟨h1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (u4_four hprev.1 h6 hprev.2.1 hprev.2.2.1 hprev.2.2.2))))), ReadTiles.inv_end h1.tiles⟩
        · rcases hC with hp0 | hp6 | ⟨hp7, hb7, hc7⟩ | ⟨hp8, hb8, hc8, hd8⟩ | hu'
          · obtain ⟨h1, h2⟩ := rec_frame2B hK hO hmc hcls hp0 hRT hz hV
            refine ⟨h1, ?_, ReadTiles.inv_end h1.tiles⟩
            rcases h2 with h2 | h2 | h2
            · exact Or.inl h2
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))
          · obtain ⟨h1, h2⟩ := rec_frame3B hK hO hmc hcls hp6 hRT hz hV
            refine ⟨h1, ?_, ReadTiles.inv_end h1.tiles⟩
            rcases h2 with h2 | h2 | h2
            · exact Or.inl h2
            · exact Or.inr (Or.inr (Or.inl ⟨h2, hp6.1⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))
          · -- a chain's second frame: the walk (vi) from its pattern (`Off` proved; round 44: from every pattern of `M6`, and it ends in `L` or `N6`)
            obtain ⟨h1, h2⟩ := rec_frame6B hK hO hmc hcls hp7 hRT hz hV
            refine ⟨h1, ?_, ReadTiles.inv_end h1.tiles⟩
            rcases h2 with h2 | h2 | h2
            · exact Or.inl h2
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, hp7.1, hb7, hc7⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))
          · -- round 44: a chain's third frame: the walk (viii) from its pattern; `Off` from `off6` only where the control is 6 (`ChainColour`)
            -- round 46: it ends in the class of `L`, or with the control at 6 (then the next frame is in `U4`), or with another routine
            obtain ⟨h1, h2⟩ := rec_frame8E hK hO hmc hcls hp8 hRT (fun j h => off6 (b + k) (by omega) (by omega) hp8.1 hc8 ⟨hb8, hd8⟩ j (Or.inr h)) hz hV
            refine ⟨h1, ?_, ReadTiles.inv_end h1.tiles⟩
            rcases h2 with h2 | h2 | h2
            · exact Or.inl h2
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (u4_six hb8 hp8.1 hc8 hd8 (by rw [next]; exact h2))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))
          · exact absurd hu' hu
      -- round 34: `Xbit` on the frame: before the entering frame the side pipe's read is not run (the frame ends with the reference's routine)
      have hxb : ∀ j, SiteParts.Xbit (placesR sy nmS m0) (trace (seq (b + k)) (inp (b + k)) j) := by
        by_cases hl : b + k + 1 < a
        · have hrt : (frame (seq (b + k)) (inp (b + k))).ram.get! (placesR sy nmS m0).rtI = (refR m0).ram.get! (placesR sy nmS m0).rtI := by
            rw [← next]
            exact stay (b + k + 1) (by omega) hl
          have hno := no_xAt hnow0.1.xinv hnow0.1.fend hnow0.1.pcOut hrt
          exact fun j hpc => absurd hpc (hno j)
        · -- round 35: on the entering frame, from the head's cell free in the map, by the walk of `HeadSide` (its check is part of walk (i))
          have hr0 := (size_parts (walk1B_parts (recB_parts hO).2.2.2.2.1).1).1
          exact HeadSide.xbit_of_check (walk1B_c (recB_parts hO).2.2.2.2.1) (cond_size hmc hr0 hz) hnow0.1.sites (fun j => (hnow0.1.tiles j).2)
            hnow0.1.readIn hR
      have hsite : ∀ j, SiteOK (placesR sy nmS m0) (trace (seq (b + k)) (inp (b + k)) j) := fun j => EraseRange.siteOK_of_X (hnow0.1.sites j) (hxb j)
      refine ⟨fun n h1 h2 => ?_, fun hlt => ?_⟩
      · rcases Nat.lt_or_ge n (b + k) with h3 | h3
        · exact sites n h1 h3
        · have e : n = b + k := by omega
          rw [e]
          exact hsite
      · have hstep := RoomPause.pause_step hM.walk hmc hsite hcls
        have e1 : b + (k + 1) = b + k + 1 := rfl
        have hcond : RoomCond (envR sy nmS m0) (refR m0) (RoomMusic.knownM nmS) (seq (b + k + 1)) := by
          rw [next]
          rcases hstep.2 with h3 | ⟨h3, _⟩
          · exact h3
          · exfalso
            apply h3
            rw [← next]
            exact stay (b + k + 1) (by omega) (by omega)
        rw [e1]
        refine ⟨hcond, by rw [next]; exact hstep.1, ?_, by rw [next]; exact hnow0.2.2⟩
        have e2 : b + k + 1 - 1 = b + k := by omega
        rcases hnow0.2.1 with h3 | h3 | ⟨h3, h4⟩ | ⟨h3, h4, h5, h6⟩ | h3 | h3
        · left; rw [next]; exact h3
        · right; left; rw [next]; exact h3
        · right; right; left
          refine ⟨by rw [next]; exact h3, by omega, ?_⟩
          rw [e2]; exact h4
        · -- round 44: after a chain's second frame that ends with the control at 6
          right; right; right; left
          have e3 : b + k + 1 - 2 = b + k - 1 := by omega
          refine ⟨by rw [next]; exact h3, by omega, ?_, ?_⟩
          · rw [e2]; exact h4
          · rw [e3]; exact h6
        · right; right; right; right; exact h3
        · -- round 42: a frame that ends with another routine is the room's last frame
          exfalso
          apply h3
          rw [← next]
          exact stay (b + k + 1) (by omega) (by omega)
  intro n h1 h2
  exact (key (n + 1 - b) (by omega)).1 n h1 (by omega)

end

end Smbrta.LoopTime
