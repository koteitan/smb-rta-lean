import Theorems.ChainColour

/-!
# The end of a chain's third frame (round 46)

A **chain** is a run of consecutive frames of the room that start with the control of the screen's buffers at 6 (`ChainRecords`). Only a coin's erase sets
the control to 6, and the player's collision routine takes at most one coin a frame: a coin ends the routine. So a chain of `k` frames comes after `k`
frames that each took a coin.

Round 44 (`ChainTimer`, `ChainColour`) walked a chain's first, second and third frames from classes of the first buffer's records (`L6`, `M6`, `N6`), but the
walk (viii) of a chain's third frame asked nothing at its end. So the frame after a chain's third frame had no class: the route asked the time of the screen
update's loop (`roomLateU`) and the reads through its pointer (`roomReads`) there (the frames `ChainTimer.U3`).

Here the walk (viii) ends in a class too (`LoopTime.walk8E`): with the control at 0 in a pattern of `L` (the patterns of its ends join `L`, and the walk (ii)
takes the next frame), with the control at 6 (a chain's fourth frame: no class), or with another routine. Its search keeps the first free bytes of the patterns
of `L6`, `M6` and `N6` apart too (`zOTE`), so that it does not join two ends with records in another order. So the frames whose start may be in no class
are the room's first frame, a chain's fourth frame and later frames of a chain, and the frame after a chain of four or more frames (`U4`).

There is no game data in this file. Page: `1-1/d-2-4-2-17-ChainEnd.md`.
-/

namespace Smbrta.ChainEnd

open PipeTransitionAll (Names)
open ScreenPage (Aids placesR)

/-- **The frames whose start may be in no class** (round 46): the room's first frame `b`; a frame after three frames that start with the control of the
screen's buffers at 6 that starts with it at 6 too (a chain's fourth frame or later); and a frame after four such frames (the frame after a chain of four or
more) -/
def U4 (c : Nat) (seq : Nat → Machine) (b n : Nat) : Prop :=
  n = b ∨ (b + 2 < n ∧ (seq (n - 1)).ram.get! c = 6 ∧ (seq (n - 2)).ram.get! c = 6 ∧ (seq (n - 3)).ram.get! c = 6 ∧
    ((seq n).ram.get! c = 6 ∨ (b + 3 < n ∧ (seq (n - 4)).ram.get! c = 6)))

/-- `U4` asks less than `ChainTimer.U3` -/
theorem u3_of_u4 {c : Nat} {seq : Nat → Machine} {b n : Nat} (h : U4 c seq b n) : ChainTimer.U3 c seq b n := by
  rcases h with e | ⟨e1, e2, e3, e4, _⟩
  · exact Or.inl e
  · exact Or.inr ⟨e1, e2, e3, e4⟩

/-- the frame after a chain's third frame (or a later one) that starts with the control at 6 is in `U4` (a chain's fourth frame or later) -/
theorem u4_six {c : Nat} {seq : Nat → Machine} {b n : Nat} (hb : b + 1 < n) (h1 : (seq n).ram.get! c = 6) (h2 : (seq (n - 1)).ram.get! c = 6)
    (h3 : (seq (n - 2)).ram.get! c = 6) (h0 : (seq (n + 1)).ram.get! c = 6) : U4 c seq b (n + 1) := by
  have e1 : n + 1 - 1 = n := by omega
  have e2 : n + 1 - 2 = n - 1 := by omega
  have e3 : n + 1 - 3 = n - 2 := by omega
  refine Or.inr ⟨by omega, ?_, ?_, ?_, Or.inl h0⟩
  · rw [e1]; exact h1
  · rw [e2]; exact h2
  · rw [e3]; exact h3

/-- the frame after a chain's fourth frame (or a later one) is in `U4` -/
theorem u4_four {c : Nat} {seq : Nat → Machine} {b n : Nat} (hb : b + 2 < n) (h1 : (seq n).ram.get! c = 6) (h2 : (seq (n - 1)).ram.get! c = 6)
    (h3 : (seq (n - 2)).ram.get! c = 6) (h4 : (seq (n - 3)).ram.get! c = 6) : U4 c seq b (n + 1) := by
  have e1 : n + 1 - 1 = n := by omega
  have e2 : n + 1 - 2 = n - 1 := by omega
  have e3 : n + 1 - 3 = n - 2 := by omega
  have e4 : n + 1 - 4 = n - 3 := by omega
  refine Or.inr ⟨by omega, ?_, ?_, ?_, Or.inr ⟨by omega, ?_⟩⟩
  · rw [e1]; exact h1
  · rw [e2]; exact h2
  · rw [e3]; exact h3
  · rw [e4]; exact h4

/-- the search's aids of the walk (viii) with classes at its end (`LoopTime.walk8E`): those of `ChainColour.zOTF` (the offset, the control, the game timer's
counter, the frame counter and the pause byte apart) and the first free bytes of the patterns of `Lk` apart (`ChainRecords.firstFree`), so that the ends with
the control at 0 know the first buffer's record headers -/
def zOTE (sy : Syms) (nm : Names) (m0 : Machine) (Lk : List (List (Nat × UInt8))) : Aids :=
  let Z := ChainColour.zOTF sy nm m0; { Z with keep := Z.keep ++ ChainRecords.firstFree (placesR sy nm m0) Lk }

/-- the pattern list of the walk (viii)'s ends at the control 6: one empty pattern, which every machine meets (no class is asked there) -/
def anyEnd : List (List (Nat × UInt8)) := [[]]

theorem anyEnd_idx : ∀ s ∈ anyEnd, ∀ p ∈ s, p.1 < 4096 := by
  intro s hs p hp
  rw [List.mem_singleton.1 hs] at hp
  cases hp

end Smbrta.ChainEnd
