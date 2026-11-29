import Theorems.ChainRecords

/-!
# The game timer's counter across a chain (round 44)

A **chain** is a run of consecutive frames of the room that start with the control of the screen's buffers at 6 (`ChainRecords`). The first screen buffer is
not cleared on such a frame, so its offset grows over a chain. A frame may write, in this order: a coin's two records, the player's colour record, the game
timer's record and a background colour record (only while the offset is small).

Round 42's walks did not know **the game timer's counter**, so on every frame of a chain they let the game timer's routine write its record. But the routine
writes the record only when the counter is 0, and then it sets the counter to its full value; the handler's timers count the counter down by at most one a
frame. So the frames of a chain after a frame that wrote the timer's record do not write it again.

Here the patterns of the walks keep the counter (`gtI`) when the end of the frame knows it: the patterns of `L6` (a chain's first frame) and `M6` (a chain's
second frame), and the searches of the walks keep it apart (`zOFT`). Then:

* no pattern of `M6` has the first buffer's offset above 48 (round 42: 54), and the walk (vi) proves `Off` from every pattern of `M6`;
* the walk (vi) ends in a class too (`LoopTime.walk6H`: the control at 0 in a pattern of `L`, at 6 in a pattern of `N6`, or another routine), and the walk
  (viii) (`LoopTime.walk8B`) takes a chain's third frame from `N6`, with every read through every pointer and the time checked (`Off` from the field
  `roomOff₆`). With `ChainColour` (the frame counter's low bits) the walk (viii) is `LoopTime.walk8C`, which proves `Off` there too, except where the
  control is 6.

So the route asks `roomOff₆` only from a chain's third frame on (with `ChainColour`: on a chain's third frame only where the control is 6), and `roomReads`
and `roomLateU` only on the frames `U3`: the room's first frame and the frames after three frames that start with the control at 6.

Which byte the counter is does not matter for the proofs: the walks check the patterns on the ROM. `gtI` finds it in the game timer's routine. `zOT` (the
walk (vi) without the classes at its end) is measured only.

There is no game data in this file. Page: `1-1/d-2-4-2-15-ChainTimer.md`.
-/

namespace Smbrta.ChainTimer

open PipeTransitionAll (Names)
open ScreenPage (Aids placesR)

/-- the operand of the first `LDA abs` followed by `BNE` from `a` on, within `n` bytes (0 if there is none) -/
def findLdaBne (m : Machine) (a : UInt16) : Nat → UInt16
  | 0 => 0
  | n + 1 => if romByte m a == 0xAD && romByte m (a + 3) == 0xD0 then (romByte m (a + 1)).toUInt16 ||| ((romByte m (a + 2)).toUInt16 <<< 8)
    else findLdaBne m (a + 1) n

/-- **The game timer's counter**, as a RAM index: the byte that the game timer's routine tests before it counts the timer down (the first `LDA abs` followed by
`BNE` in `RunGameTimer`) -/
def gtI (sy : Syms) (m0 : Machine) : Nat := (findLdaBne m0 sy.RunGameTimer 32 &&& 0x7FF).toNat

/-- the search's aids of the walks (iii) and (vi): `ChainRecords.zOF` (the offset, the control and the first free bytes of the patterns of `L6` apart) and the
game timer's counter apart, so that the ends with the timer's record of an earlier frame and of this frame are not joined -/
def zOFT (sy : Syms) (nm : Names) (m0 : Machine) (L6 : List (List (Nat × UInt8))) : Aids :=
  let Z := ChainRecords.zOF sy nm m0 L6; { Z with keep := Z.keep ++ [gtI sy m0] }

/-- measured only: the aids of the walk (vi) without the classes at its end (`LoopTime.walk6B`): `BufferRecords.zOC` and the counter apart -/
def zOT (sy : Syms) (nm : Names) (m0 : Machine) : Aids := let Z := BufferRecords.zOC sy nm m0; { Z with keep := Z.keep ++ [gtI sy m0] }

/-- **The frames whose start may be in no class**: the room's first frame `b`, and a frame after three frames that start with the control of the screen's
buffers at 6 (from a chain's fourth frame on, and the frame after a chain of three or more) -/
def U3 (c : Nat) (seq : Nat → Machine) (b n : Nat) : Prop :=
  n = b ∨ (b + 2 < n ∧ (seq (n - 1)).ram.get! c = 6 ∧ (seq (n - 2)).ram.get! c = 6 ∧ (seq (n - 3)).ram.get! c = 6)

/-- `U3` asks less than `ChainRecords.U2` -/
theorem u2_of_u3 {c : Nat} {seq : Nat → Machine} {b n : Nat} (h : U3 c seq b n) : ChainRecords.U2 c seq b n := by
  rcases h with e | ⟨e1, e2, e3, _⟩
  · exact Or.inl e
  · exact Or.inr ⟨by omega, e2, e3⟩

/-- the frame after a frame from 6 that came after two frames from 6 is in `U3` -/
theorem u3_next {c : Nat} {seq : Nat → Machine} {b n : Nat} (hb : b + 1 < n) (h1 : (seq n).ram.get! c = 6) (h2 : (seq (n - 1)).ram.get! c = 6)
    (h3 : (seq (n - 2)).ram.get! c = 6) : U3 c seq b (n + 1) := by
  refine Or.inr ⟨by omega, ?_, ?_, ?_⟩
  · have e : n + 1 - 1 = n := by omega
    rw [e]; exact h1
  · have e : n + 1 - 2 = n - 1 := by omega
    rw [e]; exact h2
  · have e : n + 1 - 3 = n - 2 := by omega
    rw [e]; exact h3

end Smbrta.ChainTimer
