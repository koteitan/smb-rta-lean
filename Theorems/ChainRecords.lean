import Theorems.BufferRecords

/-!
# The records after a chain's first frame (round 42)

A **chain** is a run of consecutive frames of the room that start with the control of the screen's buffers at 6. On such a frame the screen update writes the
second buffer (a coin's block records) and clears it; the first buffer is not cleared, so its records and its offset carry over to the next frame.

Until round 41 the walks of `LoopTime.recCheckB` knew the records at a frame's start only after a frame that starts with the control at 0
(`BufferRecords.U`): on every frame after a frame from 6 the route asked the time of the screen update's loop (`roomLateU`) and the reads through its pointer
(`roomReads`). Here walk (iii), the walk of a chain's first frame from the patterns `L6`, ends in a class too:

* with the control at 0, in a pattern of the first buffer's records (`M0`; they join the list `L`, so the walk (ii) takes the next frame);
* with the control at 6, in a pattern of the first buffer's offset and the second buffer's records (`M6`); the walks (vi) (`LoopTime.walk6B`, from the
  patterns with the offset below `offTop`, `Off` proved) and (vii) (`LoopTime.walk7B`, from the others, `Off` from the field `roomOff₆`) take a chain's second
  frame from there, with every read and the time checked;
* or with another routine than the player's (`rtOut`, `fin0R`): every frame of the room starts in the player's routine, so such a frame is the room's last one.

So the frames whose start may be in no class are the room's first frame and the frames after two frames from 6 (`U2`).

The search of walk (iii) keeps apart the first buffer's byte after the records of each pattern of `L6` (`firstFree`, `zOF`): else it joins two ends with the
same offset but records in another order, and from the joined end the record headers are not known, so the next frame's screen update has no known count.
`bufOne` and `zOB` (all of the first buffer's bytes apart) are measured only.

Round 44 (`ChainTimer`, page `1-1/d-2-4-2-15-ChainTimer.md`): the patterns also hold the game timer's counter, the walk (vi) takes every pattern of `M6` and
ends in a class too, and a walk (viii) takes a chain's third frame; `offTop`, `lowOf`, `highOf` and the walk (vii) are measured only since then.

There is no game data in this file. Page: `1-1/d-2-4-2-14-ChainRecords.md`.
-/

namespace Smbrta.ChainRecords

open PipeTransitionAll (Names)
open ScreenPage (Places Aids placesR)

/-- **The frames whose start may be in no class** (round 42): the room's first frame `b`, and a frame after two frames that start with the control of the
screen's buffers at 6 (from a chain's third frame on, and the frame after a chain of two or more) -/
def U2 (c : Nat) (seq : Nat → Machine) (b n : Nat) : Prop := n = b ∨ (b + 1 < n ∧ (seq (n - 1)).ram.get! c = 6 ∧ (seq (n - 2)).ram.get! c = 6)

/-- `U2` asks less than `BufferRecords.U` -/
theorem u_of_u2 {c : Nat} {seq : Nat → Machine} {b n : Nat} (h : U2 c seq b n) : BufferRecords.U c seq b n := by
  rcases h with e | ⟨e1, e2, _⟩
  · exact Or.inl e
  · exact Or.inr ⟨by omega, e2⟩

/-- the frame after a frame from 6 that came after a frame from 6 is in `U2` -/
theorem u2_next {c : Nat} {seq : Nat → Machine} {b n : Nat} (hb : b < n) (h1 : (seq n).ram.get! c = 6) (h2 : (seq (n - 1)).ram.get! c = 6) :
    U2 c seq b (n + 1) := by
  refine Or.inr ⟨by omega, ?_, ?_⟩
  · have e : n + 1 - 1 = n := by omega
    rw [e]; exact h1
  · have e : n + 1 - 2 = n - 1 := by omega
    rw [e]; exact h2

/-- the first screen buffer's bytes after its offset: the 63 bytes below the 64 that `SiteParts.Off` bounds the offset by -/
def bufOne (P : Places) : List Nat := (List.range 63).map (P.offI + 1 + ·)

/-- the search's aids of walk (iii): `BufferRecords.zOC` (the offset and the control apart) and the first buffer's bytes apart -/
def zOB (sy : Syms) (nm : Names) (m0 : Machine) : Aids := let Z := BufferRecords.zOC sy nm m0; { Z with keep := Z.keep ++ bufOne (placesR sy nm m0) }

/-- the first free byte of the first buffer after the records of each pattern of `L6` (the byte after the offset that the pattern gives): there a chain's first
frame writes the header of its first record -/
def firstFree (P : Places) (L6 : List (List (Nat × UInt8))) : List Nat :=
  (L6.filterMap fun s => (s.find? (·.1 == P.offI)).map fun p => P.offI + 1 + p.2.toNat).eraseDups

/-- the search's aids of walk (iii): `BufferRecords.zOC` and the first free bytes of the patterns of `L6` apart -/
def zOF (sy : Syms) (nm : Names) (m0 : Machine) (L6 : List (List (Nat × UInt8))) : Aids :=
  let Z := BufferRecords.zOC sy nm m0; { Z with keep := Z.keep ++ firstFree (placesR sy nm m0) L6 }

/-! ## A chain's second frame: the first buffer's offset (round 42) -/

/-- the first buffer's offset that the pattern `s` gives (64 if it gives none) -/
def offOf (P : Places) (s : List (Nat × UInt8)) : Nat := ((s.find? (·.1 == P.offI)).map fun p => p.2.toNat).getD 64

/-- the bound on the first buffer's offset at a chain's second frame's start below which the walk (vi) proves `Off`. From 43 on, the walk's records of one frame
(a coin's two records, the timer's record and a colour record) may start past the buffer's 64 bytes (round 44: measured only; with the game timer's counter
in the patterns the walk (vi) proves `Off` from every pattern, `ChainTimer`) -/
def offTop : Nat := 43

/-- the patterns of `M6` whose offset is below `offTop` (the walk (vi)), and the others (the walk (vii)); round 44: measured only -/
def lowOf (P : Places) (M6 : List (List (Nat × UInt8))) : List (List (Nat × UInt8)) := M6.filter fun s => decide (offOf P s < offTop)
def highOf (P : Places) (M6 : List (List (Nat × UInt8))) : List (List (Nat × UInt8)) := M6.filter fun s => !decide (offOf P s < offTop)

/-- every pattern of `M6` gives the first buffer's offset -/
def hasOff (P : Places) (M6 : List (List (Nat × UInt8))) : Bool := M6.all fun s => s.any (·.1 == P.offI)

theorem low_or_high {P : Places} {M6 : List (List (Nat × UInt8))} {s : List (Nat × UInt8)} (hs : s ∈ M6) :
    s ∈ lowOf P M6 ∨ (s ∈ highOf P M6 ∧ offTop ≤ offOf P s) := by
  by_cases h : offOf P s < offTop
  · exact Or.inl (List.mem_filter.2 ⟨hs, by simp [h]⟩)
  · exact Or.inr ⟨List.mem_filter.2 ⟨hs, by simp [h]⟩, by omega⟩

/-- the offset of a machine in a pattern that gives the offset -/
theorem off_of_pat {P : Places} {s : List (Nat × UInt8)} {m : Machine} (hO : P.offI < 2048) (h : s.any (·.1 == P.offI) = true) (hp : BufferRecords.Pat s m) :
    (m.ram.get! P.offI).toNat = offOf P s := by
  unfold offOf
  obtain ⟨q, hq, hq1⟩ := List.any_eq_true.1 h
  cases hf : s.find? (·.1 == P.offI) with
  | none =>
    exfalso
    have := List.find?_eq_none.1 hf q hq
    exact this hq1
  | some p =>
    have hpm := List.mem_of_find?_eq_some hf
    have hpe := List.find?_some (p := fun x : Nat × UInt8 => x.fst == P.offI) hf
    have e : p.1 = P.offI := beq_iff_eq.1 hpe
    simp only [Option.map_some, Option.getD_some]
    have h2 := hp p hpm
    unfold BufferRecords.PV at h2
    rw [if_pos (by rw [e]; exact hO)] at h2
    rw [← e, h2]

/-! ## The room's last frame needs no class -/

section
open TaintRun
variable {E : Env} {F : Nat × UInt8} {B : AS} {m : Machine}

/-- the state knows the routine byte, and it is not `v` (the reference's: the player's routine) -/
def rtOut (P : Places) (v : UInt8) (B : AS) : Bool := (B.getK P.rtI).isK && (B.getK P.rtI).v != v

/-- **The class at a frame's end** (round 42): `BufferRecords.fin0`, or the routine byte known and not `v`. A frame of the room that ends with another
routine is the room's last frame: every frame of the room starts in the player's routine (`Route.ChangesBase.roomStay`) -/
def fin0R (c : Nat) (L L6 : List (List (Nat × UInt8))) (P : Places) (v : UInt8) (B : AS) : Bool :=
  BufferRecords.fin0 c L L6 B || rtOut P v B

theorem end0R {c : Nat} {L L6 : List (List (Nat × UInt8))} {P : Places} {v : UInt8} (hc : c < 2048) (hr : P.rtI < 2048)
    (hI : ∀ s ∈ L, ∀ p ∈ s, p.1 < 4096) (hI6 : ∀ s ∈ L6, ∀ p ∈ s, p.1 < 4096) (h : fin0R c L L6 P v B = true) (hs : Sim E F B m) :
    BufferRecords.InPat c 0 L m ∨ BufferRecords.InPat c 6 L6 m ∨ m.ram.get! P.rtI ≠ v := by
  simp only [fin0R, Bool.or_eq_true] at h
  rcases h with h | h
  · rcases BufferRecords.end0 hc hI hI6 h hs with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · simp only [rtOut, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    refine Or.inr (Or.inr ?_)
    rw [PipeEntryRule.known_eq h.1 (hs.ram P.rtI hr)]
    exact h.2

end

end Smbrta.ChainRecords
