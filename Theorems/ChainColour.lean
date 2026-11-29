import Theorems.ChainTimer
import Theorems.SoundLoops

/-!
# The frame counter's low bits across a chain (round 44)

A colour record of the background is written only on a frame where the frame counter's low three bits are 0 at the colour rotation (`ColorRotation`), and
the handler adds one to the frame counter once a frame. So two colour records are at least 8 frames apart. The abstract machine's increment forgets a byte
that it does not know whole (`TaintRun.aincV`), so the walks lose the counter's low bits at the handler's increment.

Here: the increment's place on the ROM (`incAt`: the first `INC zp` of the frame counter from the handler's entry), a split of the frame counter there into
its values when its low three bits are known (`fcSplit`), so that the increment keeps them, only the low three bits at the next instruction (`fcLow`), so
that the pieces are one state again, and the patterns' entries for the low three bits of a byte
(`lowE`: index `2048 + i` for byte `i`; `BufferRecords.Pat` reads such an entry as the byte's low three bits).

The handler tests bit 0 of the pause byte twice (before the timers and the increment, and before the mode's routine). The walks split that bit at the pause
byte's loads (`pzSplit`) and keep the pause byte apart (`zOFP`, `zOTF`), so that no path of a walk skips the increment and still runs the game core. The split
of the room's walks is `splitC`. With these, the walk (viii) (`LoopTime.walk8C`, aids `zOTF`) proves `Off` on a chain's third frame at every instruction
where the state does not know the control of the screen's buffers at 6 (`offOK6`). Where the control is 6, a coin was taken earlier in that frame (the screen
update sets the control to 0, a coin's erase sets it to 6), and the route still asks `Off` there (the field `roomOff₆`).

There is no game data in this file. Page: `1-1/d-2-4-2-16-ChainColour.md`.
-/

namespace Smbrta.ChainColour

open PipeTransitionAll (Names)
open TaintRun

/-- the frame counter, as a RAM index (from the disassembly's names) -/
def fcIdx (nm : Names) : Nat := ((nm.ad "FrameCounter") &&& 0x7FF).toNat

/-- the first `INC zp` of the zero-page byte `z` from `a` on, within `n` bytes (0 if there is none) -/
def findInc (m : Machine) (a : UInt16) (z : UInt8) : Nat → UInt16
  | 0 => 0
  | n + 1 => if romByte m a == 0xE6 && romByte m (a + 1) == z then a else findInc m (a + 1) z n

/-- **The handler's increment of the frame counter**: the first `INC zp` of it from the handler's entry, within 256 bytes -/
def incAt (sy : Syms) (nm : Names) (m0 : Machine) : UInt16 := findInc m0 sy.NonMaskableInterrupt (fcIdx nm).toUInt8 256

/-- **The split at the increment**: at `q`, a state that knows the low three bits of byte `i` but not all its bits is split into the byte's values (so that
the increment gives each a known byte, and the join of the pieces knows the low three bits again) -/
def fcSplit (q : UInt16) (i : Nat) (A : AS) : List AS :=
  if A.pc == q && (A.getK i).k &&& 7 == 7 && (A.getK i).k != 0xFF then PipeEntryRule.splitAll i A else [A]

/-- **The low bits after the increment**: at `q` (the instruction after the handler's increment), a state that knows byte `i` whole keeps only its low three
bits. After `fcSplit` and the increment each piece knows the frame counter whole; the walk (viii) keeps the frame counter apart (`zOTF`), so without this the
32 pieces would never be joined again. With only the low three bits known they are one state again (the walks (ii), (iii) and (vi) join them anyway) -/
def fcLow (q : UInt16) (i : Nat) (A : AS) : List AS :=
  if A.pc == q && (A.getK i).k == 0xFF then [A.setK i ⟨(A.getK i).v &&& 7, 7⟩] else [A]

/-- a byte known whole is known in its low three bits -/
theorem mem_low7 {b : AB} {x : UInt8} (h : b.mem x) (hk : b.k = 0xFF) : (⟨b.v &&& 7, 7⟩ : AB).mem x := by
  have h2 : x &&& b.k = b.v &&& b.k := h
  rw [hk] at h2
  show x &&& 7 = (b.v &&& 7) &&& 7
  have e1 : ((0xFF : UInt8) &&& 7) = 7 := by decide
  have e2 : ((7 : UInt8) &&& 7) = 7 := by decide
  calc x &&& 7 = x &&& ((0xFF : UInt8) &&& 7) := by rw [e1]
    _ = (x &&& 0xFF) &&& 7 := by rw [UInt8.and_assoc]
    _ = (b.v &&& 0xFF) &&& 7 := by rw [h2]
    _ = b.v &&& ((0xFF : UInt8) &&& 7) := by rw [UInt8.and_assoc]
    _ = b.v &&& ((7 : UInt8) &&& 7) := by rw [e1, e2]
    _ = (b.v &&& 7) &&& 7 := by rw [UInt8.and_assoc]

/-- the pause byte, as a RAM index (from the disassembly's names) -/
def pzIdx (nm : Names) : Nat := ((nm.ad "GamePauseStatus") &&& 0x7FF).toNat

/-- the operand of an absolute instruction at `pc` -/
def absAt (m0 : Machine) (pc : UInt16) : UInt16 := (romByte m0 (pc + 1)).toUInt16 ||| ((romByte m0 (pc + 2)).toUInt16 <<< 8)

/-- **The split at a load of the pause byte**: at an `LDA abs` of byte `g`, bit 0 of it. The handler tests bit 0 of the pause byte twice, before the timers and
the increment of the frame counter and before the mode's routine; with the bit known in each piece the two tests agree (as the environment's split of the
frame counter at a load, `ScreenPage.envR`) -/
def pzSplit (m0 : Machine) (g : Nat) (A : AS) : List AS :=
  if romByte m0 A.pc == 0xAD && decide (absAt m0 A.pc < 0x2000) && (absAt m0 A.pc &&& 0x7FF).toNat == g then splitBit g 1 A else [A]

/-- the pattern's entry for the low three bits of byte `i` (index `2048 + i`), when the state knows them -/
def lowE (i : Nat) (B : AS) : List (Nat × UInt8) := if (B.getK i).k &&& 7 == 7 then [(2048 + i, (B.getK i).v &&& 7)] else []

section
variable {E : Env} {F : Nat × UInt8}

theorem cov_fcSplit {q : UInt16} {i : Nat} (hi : i < 2048) : Cov E F (fcSplit q i) := by
  intro A m hA
  unfold fcSplit
  split
  · exact PipeEntryRule.cov_all hi A m hA
  · exact ⟨A, List.mem_singleton.2 rfl, hA, rfl⟩

theorem spent_fcSplit (q : UInt16) (i : Nat) : EraseSplit.SpentKeep (fcSplit q i) := by
  intro A B hB
  unfold fcSplit at hB
  split at hB
  · exact SoundLoops.spent_splitAll i A B hB
  · rw [List.mem_singleton.1 hB]

theorem cov_fcLow {q : UInt16} {i : Nat} (hi : i < 2048) : Cov E F (fcLow q i) := by
  intro A m hA
  unfold fcLow
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨_, List.mem_singleton.2 rfl, PipeEntryRule.sim_setK' hA (mem_low7 (hA.ram i hi) h.2), rfl⟩
  · exact ⟨A, List.mem_singleton.2 rfl, hA, rfl⟩

theorem spent_fcLow (q : UInt16) (i : Nat) : EraseSplit.SpentKeep (fcLow q i) := by
  intro A B hB
  unfold fcLow at hB
  split at hB
  · rw [List.mem_singleton.1 hB]
    rfl
  · rw [List.mem_singleton.1 hB]

theorem cov_pzSplit {m0 : Machine} {g : Nat} (hg : g < 2048) : Cov E F (pzSplit m0 g) := by
  intro A m hA
  unfold pzSplit
  split
  · exact cov_bit hg (by decide) A m hA
  · exact ⟨A, List.mem_singleton.2 rfl, hA, rfl⟩

theorem spent_pzSplit (m0 : Machine) (g : Nat) : EraseSplit.SpentKeep (pzSplit m0 g) := by
  intro A B hB
  unfold pzSplit at hB
  split at hB
  · exact EraseRow.spent_splitBit g 1 A B hB
  · rw [List.mem_singleton.1 hB]

/-- the aids of the walks (iii) and (vi): `ChainTimer.zOFT` and the pause byte kept apart (so that the pieces of `pzSplit` stay apart up to the second test) -/
def zOFP (sy : Syms) (nm : Names) (m0 : Machine) (L6 : List (List (Nat × UInt8))) : ScreenPage.Aids :=
  let Z := ChainTimer.zOFT sy nm m0 L6; { Z with keep := Z.keep ++ [pzIdx nm] }

/-- the aids of a chain's third frame: the offset, the control and the game timer's counter (`ChainTimer.zOT`), the frame counter and the pause byte kept
apart (nothing is asked at the frame's end, so the first free bytes are not kept) -/
def zOTF (sy : Syms) (nm : Names) (m0 : Machine) : ScreenPage.Aids :=
  let Z := ChainTimer.zOT sy nm m0; { Z with keep := Z.keep ++ [fcIdx nm, pzIdx nm] }

/-- **The offset's check of a chain's third frame**: `SiteParts.offOK`, or the state knows the control of the screen's buffers at `c` to be 6 (the screen
update sets it to 0, a coin's erase sets it to 6: a coin was taken earlier in the frame) -/
def offOK6 (c : Nat) (P : ScreenPage.Places) (A : AS) : Bool := SiteParts.offOK P A || ((A.getK c).isK && (A.getK c).v == 6)

/-- **The split of the room's walks** (`LoopTime.walkChkS`): `SoundLoops.splitR`, then the pause byte's bit 0 at its loads (`pzSplit`), then the frame
counter at the handler's increment (`fcSplit`), then its low bits only at the next instruction (`fcLow`; the increment `INC zp` has two bytes) -/
def splitC (sy : Syms) (nm : Names) (m0 : Machine) (A : AS) : List AS :=
  (((SoundLoops.splitR sy nm m0 A).flatMap (pzSplit m0 (pzIdx nm))).flatMap (fcSplit (incAt sy nm m0) (fcIdx nm))).flatMap
    (fcLow (incAt sy nm m0 + 2) (fcIdx nm))

theorem off_of_ok6 {c : Nat} {P : ScreenPage.Places} (hc : c < 2048) (hI : P.offI < 2048) {A : AS} {m : Machine} (hs : Sim E F A m)
    (h : offOK6 c P A = true) (h6 : m.ram.get! c = 6 → SiteParts.Off P m) : SiteParts.Off P m := by
  simp only [offOK6, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨h1, h2⟩
  · exact SiteParts.off_of_ok hI hs h
  · apply h6
    rw [PipeEntryRule.known_eq h1 (hs.ram c hc), h2]

theorem covF_splitC (sy : Syms) (nm : Names) (m0 : Machine) (E : Env) (F : Nat × UInt8) : EraseRange.CovF E F (splitC sy nm m0) :=
  SoundLoops.covF_then (SoundLoops.covF_then (SoundLoops.covF_then (SoundLoops.covF_splitR sy nm m0 E F) (cov_pzSplit (PipeTransitionAll.mask_lt _)))
    (cov_fcSplit (PipeTransitionAll.mask_lt _))) (cov_fcLow (PipeTransitionAll.mask_lt _))

theorem spent_splitC (sy : Syms) (nm : Names) (m0 : Machine) : EraseSplit.SpentKeep (splitC sy nm m0) :=
  SoundLoops.spent_then (SoundLoops.spent_then (SoundLoops.spent_then (SoundLoops.spent_splitR sy nm m0) (spent_pzSplit _ _)) (spent_fcSplit _ _))
    (spent_fcLow _ _)

end

end Smbrta.ChainColour
