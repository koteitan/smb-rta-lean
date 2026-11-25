import Theorems.SoundLoops

/-!
# The sound routine's time in the room's walks from buffers that they do not know (round 39)

Until round 38 the walks (i) and (iv) of `LoopTime` (from the control of the screen's buffers at 0 or 6, nothing known of the buffers) clamped the abstract
state's last dot to 9,000 at the back jumps of the screen update's loop and of the sound routine (`LoopTime.scrQ`), and the route asked that each such back jump
runs at dot 9,000 or earlier on the frames `BufferRecords.U` (the field `roomLateU`).

Round 38's split of the music handler (`SoundLoops`) lets the walks run the sound routine with no clamp. But then the walk's last dot after the sound routine,
the joypads, the top score and the timers passes the dot where the sprite-0 flag is set (`dotSpr0`), and at the wait for the flag to clear the walk waits into
the next frame. With the clamp at 9,000 at the screen update's loop only, walk (iv) bounds the last dot (measured with the search, `buffer-ctl-check FM2 1
d21snd:iv:scr:9000`) at the sound routine's entry by 9,186, after the three sound effects' handlers by 10,734, after the music handler by 13,386, at the end of
the music table's region by 15,426, and after the timers by 18,804: 2 states pass the dot of the sprite-0 flag at the wait.

The walk's bound of the music handler is tight: an event song's start, which the music table allows on the room's frames, takes up to 2,643 dots on real frames
(the hurry-up song), and the walk's bound is 2,652. From the sound routine's entry to the wait, the largest real times of the pieces add up to 8,475 dots, while
with the screen update's loop at 9,000 the wait asks less than 17,732 - 9,186 = 8,546. So the walks would need more knowledge of the sound effects, the timers and
the scores to keep 9,000.

So the walks (i) and (iv) clamp the last dot only at the back jumps of the screen update's loop (`LoopTime.scrL`), at `scrDot` = 7,500, and walk the sound
routine with round 38's split and no clamp (`walkChkU`). Then the last dot at the wait for the sprite-0 flag is at most 17,697 (walk (iv)) and 17,694 (walk (i)),
and no state is capped. The field `roomLateU` asks only the screen update's loop, at dot 7,500 or earlier: it asks nothing of the sound routine, but at the
screen update's loop it asks more than before (7,500 in place of 9,000). On real frames the screen update's loop runs its back jumps at dot 6,539 or earlier
(`buffer-ctl-check FM2 1100 loopreal`, round 38).

`splitU` (measured only, not used by the walks): the sound effects' queues and buffers split by their lowest set bit. It lowers the walk's bound of the
sound effects by 156 dots only, and the walk takes 14% more states and twice the time.

There is no game data in this file. Page: `1-1/d-2-4-2-13-SoundTime.md`.
-/

namespace Smbrta.SoundTime

open TaintRun
open PipeTransitionAll (Names)
open ScreenPage (Aids)
open RoomPause (Reg)
open EraseSplit (SpentKeep)

/-! ## The walks (i) and (iv) -/

/-- **The dot of the screen update's loop** on the frames `U`: each back jump of the screen update's loop over the buffer's records runs at this dot or earlier
(the field `roomLateU`) -/
def scrDot : Nat := 7500

theorem scrDot_lt : scrDot < dotsPerFrame := by decide

/-- **The walk's check of the walks (i) and (iv)**: `LoopTime.walkChk` with the sound's pieces of `SoundLoops` (`SoundLoops.splitS`, `SoundLoops.aidsS`,
`SoundLoops.forgetS`, `SoundLoops.advS`) as `LoopTime.walkChkS`, and the clamp at the program counters of `sq` to `scrDot` -/
def walkChkU (sy : Syms) (nm : Names) (m0 : Machine) (Z : Aids) (G : Reg) (pre : Option UInt16) (fz : List Nat) (RK : List (Machine × List (Nat × UInt8)))
    (fin chk : AS → Bool) (sq : UInt16 → Bool) : Bool :=
  -- the split's data are computed once: the split is `SoundLoops.splitR` (`splitS` of them)
  let d := EraseRange.splitData sy m0 (ScreenPage.placesR sy nm m0)
  let D := SoundLoops.sndData sy nm m0
  EraseRange.walkCheckV (SoundLoops.splitS d D)
    (EraseRange.rulesOf sy m0 (ScreenPage.placesR sy nm m0) (SoundLoops.aidsS sy nm m0 (EraseRange.aidsV sy m0 (ScreenPage.placesR sy nm m0) Z)))
    (ScreenPage.placesR sy nm m0) (SoundLoops.aidsS sy nm m0 (EraseRange.aidsV sy m0 (ScreenPage.placesR sy nm m0) Z))
    (SoundLoops.forgetS sy nm m0 Z) (SoundLoops.advS sy nm m0)
    (ScreenPage.envR sy nm m0) (EraseRange.keyL (EraseRange.keyData sy m0 (ScreenPage.placesR sy nm m0))) G pre fz RK fin chk sq scrDot

/-! ## The sound effects' split (measured only, not used by the walks) -/

/-- **The pieces by a byte's lowest set bit** at the places of the list: at the place `p` of a pair `(p, i)` the byte `i` -/
def zsplitAt (L : List (UInt16 × Nat)) (A : AS) : List AS :=
  match L.find? (fun q => q.1 == A.pc) with
  | some q => EraseRow.zsplitL q.2 bitList A
  | none => [A]

section
variable {E : Env} {F : Nat × UInt8}

theorem cov_zsplitAt {L : List (UInt16 × Nat)} (hL : ∀ q ∈ L, q.2 < 2048) : Cov E F (zsplitAt L) := by
  intro A m hA
  unfold zsplitAt
  split
  · rename_i q e
    exact EraseRow.cov_zsplitL (hL q (List.mem_of_find?_eq_some e)) bitList (fun _ h => h) A m hA
  · exact ⟨A, List.mem_singleton.2 rfl, hA, rfl⟩

theorem spent_zsplitAt (L : List (UInt16 × Nat)) : SpentKeep (zsplitAt L) := by
  intro A B hB
  unfold zsplitAt at hB
  split at hB
  · exact EraseRow.spent_zsplitL _ bitList A B hB
  · rw [List.mem_singleton.1 hB]

end

/-- the first place from `a` on, within `n` bytes, with the bytes `op`, `z` -/
def findZ (m0 : Machine) (a : UInt16) (op z : UInt8) : Nat → Option UInt16
  | 0 => none
  | n + 1 => if romByte m0 a == op && romByte m0 (a + 1) == z then some a else findZ m0 (a + 1) op z n

/-- **The sound effects' places**: from `a` on, within `n` bytes, each `LDY zp q; BEQ; STY zp b` gives the place of the queue's load and the queue, and the first
`LDA zp b` within 64 bytes after it and the buffer -/
def sfxScan (m0 : Machine) : UInt16 → Nat → List (UInt16 × Nat)
  | _, 0 => []
  | a, n + 1 =>
    if romByte m0 a == 0xA4 && romByte m0 (a + 2) == 0xF0 && romByte m0 (a + 4) == 0x84 then
      let q := romByte m0 (a + 1)
      let b := romByte m0 (a + 5)
      (a, q.toNat) :: ((findZ m0 (a + 6) 0xA5 b 64).map (fun c => [(c, b.toNat)])).getD [] ++ sfxScan m0 (a + 1) n
    else sfxScan m0 (a + 1) n

/-- the places on the ROM: between `SoundEngine` and `MusicHandler` -/
def sfxData (sy : Syms) (m0 : Machine) : List (UInt16 × Nat) := sfxScan m0 sy.SoundEngine (sy.MusicHandler - sy.SoundEngine).toNat

theorem sfxScan_lt (m0 : Machine) : ∀ (a : UInt16) (n : Nat), ∀ q ∈ sfxScan m0 a n, q.2 < 2048
  | _, 0 => fun q h => absurd h List.not_mem_nil
  | a, n + 1 => by
    intro q hq
    unfold sfxScan at hq
    split at hq
    · rcases List.mem_cons.1 hq with e | e
      · rw [e]
        have := UInt8.toNat_lt (romByte m0 (a + 1))
        simp only
        omega
      · rcases List.mem_append.1 e with e | e
        · cases h : findZ m0 (a + 6) 0xA5 (romByte m0 (a + 5)) 64 with
          | none => rw [h] at e; exact absurd e List.not_mem_nil
          | some c =>
            rw [h] at e
            simp only [Option.map_some, Option.getD_some, List.mem_singleton] at e
            rw [e]
            have := UInt8.toNat_lt (romByte m0 (a + 5))
            simp only
            omega
        · exact sfxScan_lt m0 (a + 1) n q e
    · exact sfxScan_lt m0 (a + 1) n q hq

theorem sfxData_lt (sy : Syms) (m0 : Machine) : ∀ q ∈ sfxData sy m0, q.2 < 2048 := sfxScan_lt m0 _ _

/-- `SoundLoops.splitS`, then the sound effects' pieces (measured only) -/
def splitU (d : EraseRange.SplitD) (D : SoundLoops.SndD) (L : List (UInt16 × Nat)) (A : AS) : List AS :=
  (SoundLoops.splitS d D A).flatMap (zsplitAt L)

theorem covF_splitU (sy : Syms) (nm : Names) (m0 : Machine) (E : Env) (F : Nat × UInt8) :
    EraseRange.CovF E F (splitU (EraseRange.splitData sy m0 (ScreenPage.placesR sy nm m0)) (SoundLoops.sndData sy nm m0) (sfxData sy m0)) :=
  SoundLoops.covF_then (SoundLoops.covF_splitR sy nm m0 E F) (cov_zsplitAt (sfxData_lt sy m0))

theorem spent_splitU (sy : Syms) (nm : Names) (m0 : Machine) :
    SpentKeep (splitU (EraseRange.splitData sy m0 (ScreenPage.placesR sy nm m0)) (SoundLoops.sndData sy nm m0) (sfxData sy m0)) :=
  SoundLoops.spent_then (SoundLoops.spent_splitR sy nm m0) (spent_zsplitAt _)

end Smbrta.SoundTime
