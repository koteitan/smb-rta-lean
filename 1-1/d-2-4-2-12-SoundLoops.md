[← Back](README.md) | [English](d-2-4-2-12-SoundLoops.md) | [Japanese](d-2-4-2-12-SoundLoops-ja.md)

# The sound routine's loops in the room's walks

**Claim.** On every frame of the room that starts in a class of the screen buffers' records ([The screen buffers' records](d-2-4-2-2-BufferRecords.md)), every instruction away from the idle loop runs 6000 dots or more before the frame's end. Nothing is asked of the sound routine on these frames.

This is proved, with the checks on the ROM of [The time from the loops' back jumps](d-2-4-2-4-LoopTime.md), whose walks (ii) and (iii) now split the music handler's state at three places and clamp the time nowhere. The field `roomLateS` is removed. No field is added. The field `roomLateU` is unchanged.

`tr_n(j)` is the machine after `j` instructions of frame `n`. `pc`, `dot` are its program counter and its dot in the frame. `U(n)`, `InPat`, `RestB` are as in [The screen buffers' records](d-2-4-2-2-BufferRecords.md) and [The time from the loops' back jumps](d-2-4-2-4-LoopTime.md). `q`, `e`, `o` are the event music's queue, the event music's buffer and square 1's offset into its song. `Cov(f)` says that the pieces `f(A)` cover every machine that `A` covers.

## The statement

```
sndSplit(A)  :=  the pieces of A by the lowest set bit of q        if pc(A) = mq   (the music handler's load of q)
                 the two pieces of A by e's victory bit           if pc(A) = eb   (the load of e where an ended song is tested)
                 the 256 pieces of A by the values of o           if pc(A) = fs   (square 1's fetch)
                 [A]                                              otherwise
cov_sndSplit :  Cov(sndSplit)
splitR       :=  the split of EraseRange, then sndSplit           (covF_splitR, spent_splitR)

noQ(pc)      :=  false                     LateS(noQ, D, m)  holds for every m    (lateS_noQ)
walk2B, walk3B : the walks (ii), (iii) with splitR and the clamp at noQ, that is, nowhere   (walkChkS)
walk3H       :=  walk3B(first three patterns of L₆) ∧ walk3B(the other patterns)

rec_frame2B  :  recCheckB(T, L, L₆),  RoomCond(r, K_M, m),  InCls(T, m),  InPat(0, L, m),   ∀ j, HeadFree(tr(j))
                →  (∀ j, SiteX(tr(j)))  ∧  (InPat(0, L, frame(m, i)) ∨ InPat(6, L₆, frame(m, i)))
rec_frame3B  :  the same with InPat(6, L₆, m), and no class at the frame's end

loop_sites_of_rows :  as in round 37, without the hypothesis  ∀ n ∈ [b, a),  ¬U(n)  →  ∀ j, LateS(sndQ, tr_n(j))
```

`SiteX` is `SiteOK` without its part `Xbit`, as before. `rec_frame2B` and `rec_frame3B` used to take `RestB(sndQ)`, which is `LateS(sndQ) ∧ HeadFree`; now `RestB(noQ)`, and its time part holds by `lateS_noQ`.

The fields of `chg` (for every `n ∈ [b₁, a₂)` and every `j`):

```
roomLateS  :  ¬U(n)  →  LateS(sndQ, tr_n(j))          removed
roomLateU  :  U(n)   →  LateS(scrQ, tr_n(j))          unchanged
```

Lean: `Theorems/SoundLoops.lean` (`SndD`, `sndSplit`, `cov_sndSplit`, `spent_splitAll`, `spent_sndSplit`, `covF_then`, `spent_then`, `findAbs`, `findPair`, `brTarget`, `sndData`, `sndData_idx`, `splitS`, `splitR`, `covF_splitR`, `spent_splitR`, `forgetS`, `advS`, `aidsS`); `Theorems/LoopTime.lean` (`noQ`, `lateS_noQ`, `walkChkS`, `walk3H`, `walk3H_of`, `walk3H_mem`; changed: `walk2B`, `walk3B`, `recCheckB`, `recCheckB_of`, `recB_parts`, `xJ_of`, `rec_frame2B`, `rec_frame3B`, `loop_sites_of_rows`); `Theorems/Route.lean` (the field `roomLateS` removed, `ChangesK.roomSites`). Private: `Proof/SiteMusic2.lean`, `Proof/SiteMusic3.lean` and the new `Proof/SiteMusic5.lean` (the two halves of walk (iii)), `Proof/SiteMusic.lean`. The theorems without the ROM use only the axioms `propext`, `Classical.choice`, `Quot.sound`.

## How it works

**Why the walks needed the clamp.** The walk adds each instruction's cycles to the last dot `hi`. Without any clamp, walk (ii) has 155,430 states in its search, and 19,148 of them, in the sound routine's code, have `hi` at the cap (`L` = 83,342). Every one of them comes from three loops of the music handler, where the walk does not know the count:

1. **The search for the song's header** shifts the music queue right until a set bit comes out. It is reached only after a branch "the queue is not 0". The walk does not know the queue (the code for a fall into a hole may store into it, [RoomMusic](d-2-5-1-RoomMusic.md)); it takes the branch and keeps a piece where the shifted byte is known to be 0. That piece shifts for ever.
2. **The loop back of an ended song** tests the victory music's bit of the event music's buffer with `AND #`, and a set bit loads the song again, through the same search. With the bit not known, the walk keeps a piece with the byte 0 there too.
3. **Square 1's fetch** reads the song's data at square 1's offset and goes on while the byte read is 0. The walk knows the song's pointer (from the music table of [RoomMusic](d-2-5-1-RoomMusic.md)) but, in the states of the event songs, not the offset. So the byte read is not known, and the loop goes on for ever.

On a real run the song's data end these loops. A fourth loop, the noise's fetch, runs only for songs that the room's area music's buffer never holds, and the walk knows that bit.

**The three splits** (`sndSplit`, before the step at each place):

* at the load of the queue: the queue by its lowest set bit (`EraseRow.zsplitL`). Each piece knows whether the queue is 0, and if not, its lowest set bit and the bits below it. The search for the header then ends at that bit;
* at the load of the event music's buffer where an ended song is tested: its victory bit (`splitBit`). Then the `AND #` is known, and the song loaded again is known;
* at square 1's fetch: the offset into its 256 values (`PipeEntryRule.splitAll`). Each piece reads a known byte, so the loop ends where the song's data has a byte that is not 0.

Each split is a cover: every machine that the state covers is covered by one of its pieces (`cov_sndSplit`), and the pieces keep the state's other parts (`spent_sndSplit`). The places are found from the ROM's code: the music handler's first instruction (the symbol `MusicHandler`); the `LDA abs` of the event music's buffer followed by a `CMP #`; the operand of the `AND #` after it; in square 1's code (from `HandleSquare1Music` to `HandleTriangleMusic`) the `LDY zp` of the offset followed by the `INC zp` of it; and the target of the `BNE` after it, where the loop ends.

**The search.** After the fetch's loop the search forgets the offset and the registers (`forgetS`, `aidsS`), so that the 256 pieces meet again, and it runs the pieces through the loop before it stores them (`advS`). This is no part of the proof: the walk checks the table that the search finds.

**The walks (i) and (iv) keep the clamp.** They start from buffers that the walk does not know, and clamp the time at the screen update's loop too. With the clamp only at the screen update's loop and the music splits, walk (iv)'s search has 419,560 states and 2 of them at the cap, at the wait for the sprite-0 flag: from the screen update's clamp at dot 9,000, the walk's bound after the sound routine and the timers passes the dot where the flag is set, and the walk waits into the next frame. With the screen update's clamp at dot 8,000 the same 2 states of walk (iv), and 2 states of walk (i), still wait into the next frame (the bound at the end of the sound, the pads and the pause is then 14,426 and 14,423). So walks (i) and (iv) keep `scrQ`, and the field `roomLateU` stays as it was. Round 39: walks (i) and (iv) take this split too and clamp only at the screen update's loop, at dot 7,500; `roomLateU` asks only that loop ([The sound routine's time on the frames U](d-2-4-2-13-SoundTime.md)).

**Size** (searches as programs; `d20snd`; times with other jobs running):

| walk | clamp | splits | search: states | largest `hi` away from the idle loop | largest `hi` at the end of the sound, pads and pause | time |
|---|---|---|---|---|---|---|
| (ii) | none | none | 155,430 | 83,342 (the cap) | 83,342 | 86 s |
| (ii) | none | the three (search without `advS`) | 212,424 | 53,679 | 9,510 | 48 s |
| (iii) | at the sound's back jumps (round 37) | none | 815,558 | 56,823 | 12,654 | 279 s |
| (iii) | none | the three | 732,253 | 53,466 | 9,297 | 288 s |
| (iv) | at the screen update's loop, dot 9,000 | the three (search without `advS`) | 419,560 | 83,342 (2 states) | 15,426 | 161 s |
| (iv) | at the screen update's loop, dot 8,000 | the three | 261,068 | 83,342 (2 states) | 14,426 | 96 s |
| (i) | at the screen update's loop, dot 8,000 | the three | 240,804 | 83,342 (2 states) | 14,423 | 93 s |

The walks' checks natively (`d20walks`, as the private proof runs them; with other jobs running, load about 12): walk (ii) 106 s (round 37's walk (ii) in the last full build: 49 s); walk (iii) 416 s in one piece, against 248 s for round 37's walk (iii) in the same run. So walk (iii) is checked in two halves of the patterns, in two private files that lake builds at the same time: 156 s and 236 s.

## Measured on real frames

`buffer-ctl-check FM2 100 d20real`: the movie's frames of the room and own runs from them (random inputs, 100 runs small and 100 big, up to 600 frames each).

| run | frames | frames `U` | frames not `U` (`roomLateS` was asked) | the sound routine's back jumps on them: per frame, largest dot |
|---|---|---|---|---|
| the movie | 111 | 14 | 97 | up to 4, 3,946 |
| own runs, small | 55,153 | 486 | 54,667 | up to 5, 4,460 |
| own runs, big | 52,883 | 567 | 52,316 | up to 6, 4,544 |

At every measured frame's start (all 108,147) the event music's buffer and both music queues are 0, and the song is the room's song. The walks also follow the states that the walk does not rule out: the hurry-up music, and the songs that the unknown queue would load.

## Uses from other parts

* Part d: `RoomMusic` (the music table `T`, `regM`, `ix`, `emq`), `EraseRange` (`walkCheckV`, `CovF`, `splitD`, `splitData`, `covF_splitRom`, `spent_splitRom`, `forgetV`, `aidsV`, `advAt`), `EraseRow` (`zsplitL`, `cov_zsplitL`, `spent_zsplitL`, `spent_splitBit`), the rest of `LoopTime` and `BufferRecords` as before.
* `PipeEntryRule` (`splitAll`, `cov_all`, `findOp`), `TaintRun` (`splitBit`, `cov_bit`), `EraseSplit.SpentKeep`.
* No cycle: none of these uses `roomSites`, `Run.roomSites` or a field of `chg`.

## What changed in the route

* Field removed: `roomLateS`.
* `LoopTime.loop_sites_of_rows` takes no hypothesis on the frames that are not `U`; `ChangesK.roomSites` passes one field less. `route_1_1` still concludes `1748 + j ≤ L`.
* `LoopTime.recCheckB` (asked by `RoomChecks.buffer`) asks walk (iii) in two halves (`walk3H`).

## Assumptions (not proved in Lean)

* `roomLateU` (unchanged in round 38): on the room's first frame and on the frames after a frame that starts with the control of the screen's buffers at 6, the back jumps of the screen update's loop over the records and of the sound routine run at dot 9,000 or earlier. Round 39: only the screen update's loop's, at dot 7,500 or earlier ([The sound routine's time on the frames U](d-2-4-2-13-SoundTime.md)).
* `roomReads`, `roomRead`, `roomOff₆`, as before.

## Reproduce

```
.lake/build/bin/smbrta buffer-ctl-check FM2 1 d20snd:ii:none            # walk (ii)'s search with no clamp and no split (measured only)
.lake/build/bin/smbrta buffer-ctl-check FM2 1 d20snd:iii:none:split:9000000   # walk (iii)'s search with the splits, no clamp
.lake/build/bin/smbrta buffer-ctl-check FM2 1 d20snd:iv:scr:split:9000000     # walk (iv) with the clamp only at the screen update's loop
.lake/build/bin/smbrta buffer-ctl-check FM2 1 d20walks:23                 # the checks of walks (ii) and (iii), natively; x, y: the halves of (iii)
.lake/build/bin/smbrta buffer-ctl-check FM2 100 d20real                  # the four fields on real frames
```
