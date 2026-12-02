[← Back](README.md) | [English](d-2-4-2-16-ChainColour.md) | [Japanese](d-2-4-2-16-ChainColour-ja.md)

# The frame counter's low bits across a chain

A **chain** is a run of consecutive frames of the room that start with the control of the screen's buffers at 6 ([The records after a chain's first frame](d-2-4-2-14-ChainRecords.md)). The first buffer's records and its offset carry over from frame to frame of a chain. A frame may write, in this order: a coin's two records (5 and 9 bytes), the player's colour record (7), the game timer's record (6), and a colour record of the background (7, only while the offset is below 49).

[The game timer's counter across a chain](d-2-4-2-15-ChainTimer.md) proved `Off` on a chain's second frame with the game timer's counter. On a chain's third frame two more things were not known to the walks:

* **the frame counter's low three bits.** The colour rotation writes its record only on a frame whose frame counter's low three bits are 0, and the handler adds one to the frame counter once a frame, so two colour records are at least 8 frames apart. The abstract machine's increment forgets a byte that it does not know whole, so the walks lost the low bits at the handler's increment.
* **the pause.** The handler tests bit 0 of the pause byte twice: before the timers and the increment of the frame counter, and before the mode's routine. The walks forked at each test on its own, so a path skipped the increment and still ran the mode's routine.

**Claim.** With the frame counter's low bits and the pause bit followed, on a chain's third frame the first buffer's offset is below 64 wherever the code uses it, except on the instructions where the control is 6. After the screen update the control is 6 only after a coin taken in that frame: the screen update sets it to 0, and a coin's erase sets it to 6. Before the screen update it may still be 6 from the frame's start; `Off` holds there at once, since the code uses the offset only after the screen update. So `roomOff₆` is asked on a chain's third frame only on those instructions, and on a chain's fourth frame and later on every instruction.

This is proved, with the checks on the ROM. The field `roomOff₆` is narrowed; the new field is implied by the old one. No field is removed. No field is added. What is not proved: `Off` on the instructions above, and on a chain's fourth frame and later.

`tr_n(j)` is the machine after `j` instructions of frame `n`. `c(m)` is the control of the screen's buffers, `off(m)` the first buffer's offset, `fc(m)` the frame counter. `InPat`, `U3`, `walk3B`, `walk6H` are as in [The game timer's counter across a chain](d-2-4-2-15-ChainTimer.md).

## The statement

```
entry 2048 + i of a pattern  :  the low three bits of byte i:   PV(m, (2048 + i, v))  :=  (m.ram[i] AND 7) = v
L₆, M₆, N₆      :  the patterns at the control 6 hold fc's low three bits where the frame's end knows them
fcSplit(q)      :  at the handler's increment q of fc: a state that knows fc's low three bits, not all its bits, is split into fc's values
fcLow(q + 2)    :  at the next instruction: a state that knows fc whole keeps only its low three bits
pzSplit         :  at a load (LDA abs) of the pause byte: its bit 0
walkChkS        :  the walks' split is then  splitR, then pzSplit, then fcSplit, then fcLow          (ChainColour.splitC)
walk3B          :  its search keeps the pause byte apart too                              (ChainColour.zOFP)

offOK6(A)       :=  offOK(A)  ∨  the state knows c = 6
walk8C(S)       :  the walk from the patterns S at the control 6, the search keeping off, c, the game timer's counter, fc and the pause byte apart
                   (ChainColour.zOTF); every read through every pointer and the time checked, with no clamp, and offOK6
walk8H          :=  walk8E(L, L₆ ++ M₆ ++ N₆) on each part of N₆ (partsOf 1 27: one pattern a part; round 44: walk8C on partsOf 2 7)
recCheckB(T, L, (L₆, M₆, N₆))  :=  recSmall ∧ walk1B ∧ walk2B ∧ walk3H ∧ walk4B ∧ walk6H ∧ walk8H

rec_frame8E :  recCheckB,  RoomCond,  InCls(T, m),  InPat(6, N₆, m),  ∀ j, RestB(tr(j)) ∧ (c(tr(j)) = 6 → Off(tr(j)))   →   FrameOut ∧ the end's class (round 46, ChainEnd; round 44: rec_frame8C, FrameOut only)

loop_sites_of_rows :  as before, with the hypothesis
      ∀ n ∈ (b, a),  c(seq n) = 6  ∧  c(seq(n − 1)) = 6  ∧  b + 1 < n  ∧  c(seq(n − 2)) = 6  →
        ∀ j,  ((b + 2 < n  ∧  c(seq(n − 3)) = 6)  ∨  c(tr_n(j)) = 6)  →  Off(tr_n(j))
```

The field of `chg` (for every `j`):

```
roomOff₆  :  b₁ < n < a₂  ∧  c(seq n) = 6  ∧  c(seq(n − 1)) = 6  ∧  b₁ + 1 < n  ∧  c(seq(n − 2)) = 6  ∧
             ((b₁ + 2 < n  ∧  c(seq(n − 3)) = 6)  ∨  c(tr_n(j)) = 6)   →   Off(tr_n(j))
      was    b₁ < n < a₂  ∧  c(seq n) = 6  ∧  c(seq(n − 1)) = 6  ∧  b₁ + 1 < n  ∧  c(seq(n − 2)) = 6   →   Off(tr_n(j))
```

The new premise is a condition on frame `n − 3`'s start and on the one state `tr_n(j)`; it is not the negation of `Off`. The new field asks less than the old one.

Lean: `Theorems/ChainColour.lean` (new: `fcIdx`, `findInc`, `incAt`, `fcSplit`, `fcLow`, `pzIdx`, `absAt`, `pzSplit`, `lowE`, `zOFP`, `zOTF`, `offOK6`, `splitC`; theorems `mem_low7`, `cov_fcSplit`, `spent_fcSplit`, `cov_fcLow`, `spent_fcLow`, `cov_pzSplit`, `spent_pzSplit`, `off_of_ok6`, `covF_splitC`, `spent_splitC`); `Theorems/BufferRecords.lean` (the entries `2048 + i`: `PV`, `Pat`, `knowsPat`, `refPat`, `knownPat`, `patOK`, `idx_of_patOK` (bound 4096), new `cond_setL`, `and7_of`, `mem_low`; `cond_pat`, `pat_of_knows`, `inPat_of`, `end0`, `idx_of_all` for them); `Theorems/ChainRecords.lean` (`off_of_pat` with `offI < 2048`, `end0R` with the bound 4096); `Theorems/LoopTime.lean` (new: `chk8X`, `walk8C`, `partsOf`, `mem_partsOf`, `walk8H`, `part8`, `parts8`, `walk8H_zero`, `walk8H_succ`, `walk8H_mem`, `rec_frame8C` (round 46: replaced by `rec_frame8E`), and `walk6H` in parts the same way: `parts6`, `walk6H_zero`, `walk6H_succ`; changed: `walkChkS`, `walk3B`, `recCheckB`, `recCheckB_of`, `recB_parts`, `rec_frame2B`, `rec_frame3B`, `rec_frame6B`, `loop_sites_of_rows`; `walk8B` measured only); `Theorems/Route.lean` (`roomOff₆`). Private: `Proof/SiteMusicW0.lean` to `SiteMusicW7.lean` (walk (viii) in eight parts) and `SiteMusicV0.lean` to `SiteMusicV5.lean` (walk (vi) in six parts), joined in `Proof/SiteMusic.lean`; the patterns `recL6`, `recM6`, `recN6` with the entries of the frame counter in `Proof/RoomPause.lean`. The theorems without the ROM use only the axioms `propext`, `Classical.choice`, `Quot.sound`.

## How it works

**The frame counter.** `ChainColour.incAt` finds the handler's increment of the frame counter on the ROM: the first `INC zp` of it from the handler's entry. There `fcSplit` splits a state that knows the low three bits into the byte's values; each piece is incremented exactly, and at the next instruction `fcLow` keeps only the low three bits of each, so the pieces are one state again. The walk (viii) keeps the frame counter apart (so that states with other low bits are not joined); without `fcLow` its 32 pieces, each known whole, were never joined, and its parts in the private build needed more than 9 GB each (one was stopped for memory at 746 s). The environment of the room's walks already splits the frame counter by its low three bits where the code loads it, so a frame that writes a colour record ends knowing them (0). A pattern holds them as the entry `2048 + i` (`ChainColour.lowE`), and `BufferRecords.Pat` reads such an entry as the low three bits of byte `i`.

**The pause.** `pzSplit` splits bit 0 of the pause byte at each `LDA abs` of it, and the walks (iii) and (vi) keep the pause byte apart, so the handler's two tests agree in each piece. Without this the patterns of a chain's second frame had a colour record on two frames in a row (measured: 15 patterns, among them two with two colour records).

**The patterns** (`gen-proofs`, measured with `buffer-ctl-check FM2 0 d23w:Fpql`): `L₆` 4 patterns (offsets 14, 21, 20, 27; the frame counter's bits known on 21 and 27), `M₆` 12 (offsets 28 to 41), `N₆` 28 (offsets 42, 48, 49, 55; every pattern with a colour record knows the frame counter's bits: 0, 1 or 2), `N₀` 10. The walk (viii) keeps apart only the offset, the control, the game timer's counter, the frame counter and the pause byte, so starts that agree there are joined; `gen-proofs` puts the patterns of `N₆` that agree in the offset, the counter and the frame counter's bits into one (the entries they share): 16 patterns, sorted, two to a part. A pattern with fewer entries covers every machine that the patterns it replaces cover, so the proof does not change.

**A chain's third frame.** From `N₆` the uses of the offset stay below 64 but in one case: a coin (to 63) and then the game timer's record (to 69); then the game timer's routine enters `OutputNumbers` a second time, for a number it does not print, with the offset at 69. A coin was taken earlier in that frame, so the control is 6 there. The search from `N₆` (`d23w:Fpql`, with the keep of `walk8C`): by the offset at the start, 42 (1 pattern, 197,365 states, 15 s), 49 (3, 435,079, 38 s; 6 states with the offset at 69, all with the control known at 6), 48 (6, 653,643, 58 s), 55 (18, 1,365,480, 137 s); no state with the offset 64 or more at a place that uses it and the control not known at 6.

**The player's colour record.** The search reaches `GetPlayerColors` only through the game timer's time-up: the routine stores to the player's status the value of its test of the timer's digits (0 on that branch), but the walk does not learn that value from the branch, so it lets the injury routine call `GetPlayerColors`. This needs the counter at 0, so only the patterns without the counter reach it, and there the offset at its entry is 42, 49, 56 or 63.

**On real frames** (`buffer-ctl-check FM2 100 recreal`, with the final patterns `L` 19, `L₆` 4, `M₆` 12, `N₆` 16; the movie's 111 room frames and 100 small and 100 big own runs, 51,791 and 55,755 frames): every frame after a chain's second frame starts in `L` or `N₆` (movie 2, small 64, big 75 frames), and no frame is in no class. No chain has a fourth frame, and no chain's third frame ends with the control at 6: the new `roomOff₆` is asked on none of these frames (the form of [The game timer's counter across a chain](d-2-4-2-15-ChainTimer.md) on 6 small and 18 big frames). With `buffer-ctl-check FM2 300 d23real` (300 small and 300 big runs) a colour record is written only where the frame counter's low three bits are 0 at the colour rotation, and never within 7 frames of another.

**Size** (natively, `buffer-ctl-check FM2 0 d23v8:K`, two processes at once, load about 13): the eight parts of the walk (viii), two patterns each, are true in 243, 221, 123, 150, 219, 203, 186 and 187 s (1,532 s in all), with at most 1.4 GB together with the pattern search (196 s). Without `fcLow`, in four parts of seven patterns, two parts took 743 s and 844 s natively, and in the private build one part was stopped for memory at 9.5 GB after 746 s.

## Private build times

The full `prove.py` with two files at a time, beside another build (load 12 to 15):

| file | walk | time |
|---|---|---|
| `SiteMusicW0` to `SiteMusicW7` | (viii), two patterns each | 242, 221, 150, 190, 217, 220, 209, 242 s |

The longest file takes 242 s. Together the walk (viii) adds about 1,700 s of building.

## What is not proved

* `roomOff₆` on a chain's third frame on the instructions after a coin taken in that frame, and on a chain's fourth frame and later. On the measured runs a chain has at most three frames and its third frame takes no coin.
* `roomReads`, `roomLateU` on the frames `U3`, and `roomRead`. Round 46: `roomReads` and `roomLateU` only on the frames `U4` ([The end of a chain's third frame](d-2-4-2-17-ChainEnd.md)).
