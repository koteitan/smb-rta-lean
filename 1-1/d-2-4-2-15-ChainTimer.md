[← Back](README.md) | [English](d-2-4-2-15-ChainTimer.md) | [Japanese](d-2-4-2-15-ChainTimer-ja.md)

# The game timer's counter across a chain

A **chain** is a run of consecutive frames of the room that start with the control of the screen's buffers at 6 ([The records after a chain's first frame](d-2-4-2-14-ChainRecords.md)). On such a frame the screen update draws and clears the second buffer only, so the first buffer's records and its offset carry over to the next frame. A frame may write, in this order: a coin's two records (14 bytes), the player's colour record (7), the game timer's record (6), and a colour record of the background (7, only while the offset is below 49).

The game timer's routine writes its record only on a frame where its counter is 0, and then it sets the counter to its full value. The handler's timers count the counter down by at most one a frame. So after a frame that writes the timer's record, the next frames of the chain do not write it. Round 42's walks did not know the counter: in the walk, every frame of a chain could write the timer's record.

**Claim.** The walks' patterns now hold the game timer's counter where the frame's end knows it, and the patterns of a chain's second frame (`M₆`) hold the first buffer's records too. Then:

* on a chain's second frame, the first buffer's offset is below 64 wherever the code uses it, from every pattern of `M₆` (round 42: only if it starts below 43);
* a chain's second frame ends in a class of the records: with the control at 0 in a pattern of `L` (its patterns `N₀` join `L`), with the control at 6 in a pattern of `N₆` (a chain's third frame), or with another routine;
* on a chain's third frame from `N₆`, the screen update's reads through its pointer read RAM and every instruction away from the idle loop runs 6000 dots or more before the frame's end, if the first buffer's offset is below 64 where the code uses it (`roomOff₆`).

So `roomOff₆` is asked only from a chain's third frame on, and `roomReads` and `roomLateU` only on the room's first frame and on the frames after three frames from the control at 6.

This is proved, with the checks on the ROM of [The time from the loops' back jumps](d-2-4-2-4-LoopTime.md). The three fields are narrowed; each new field is implied by the old one. No field is removed. No field is added. What is not proved here: `Off` from a chain's third frame on. [The frame counter's low bits across a chain](d-2-4-2-16-ChainColour.md) proves it on a chain's third frame but where the control is 6, with the walk (viii) of the check (`walk8C`); this page gives the step before it, and the statement below is the code's, with that walk.

`tr_n(j)` is the machine after `j` instructions of frame `n`. `c(m)` is the control of the screen's buffers, `off(m)` the first buffer's offset, `rt(m)` the routine byte, `r` the reference machine. `InPat`, `fin0` are as in [The screen buffers' records](d-2-4-2-2-BufferRecords.md); `U2`, `fin0R`, `firstFree` as in [The records after a chain's first frame](d-2-4-2-14-ChainRecords.md); `FrameOut`, `RestU`, `RestB` as in [The time from the loops' back jumps](d-2-4-2-4-LoopTime.md).

## The statement

```
gt             :=  the game timer's counter: the byte that the game timer's routine tests before it counts the timer down
U3(n)          :=  n = b  ∨  (b + 2 < n  ∧  c(seq(n − 1)) = 6  ∧  c(seq(n − 2)) = 6  ∧  c(seq(n − 3)) = 6)
L₆, M₆, N₆     :  the patterns at the control 6 hold gt where the frame's end knows it; M₆ and N₆ hold the first buffer's 63 bytes too
N₀             :  the first buffer's bytes at the ends with the control at 0 of walk (vi); they join L

walk3B(L, Lk, S, M)  :  the walk from the patterns S at the control 6, the search keeping firstFree(Lk) and gt apart; every read, the time and Off
                        checked; the end in fin0R(L, M)
walk3H         :=  walk3B(L, L₆, S, M₆) for the two halves S of L₆                                  (walk (iii), a chain's first frame)
walk6H         :=  walk3B(L, L₆ ++ M₆, S, N₆) for each part S of M₆ (partsOf 2 5: five parts of 2 and the rest)    (walk (vi), a chain's second frame)
walk8H         :  walk (viii) from N₆ (ChainEnd: walk8E in 27 parts of one pattern; round 44: walk8C in eight parts of two patterns): every read through every pointer and the time checked, with no clamp
recCheckB(T, L, (L₆, M₆, N₆))  :=  recSmall ∧ walk1B ∧ walk2B ∧ walk3H ∧ walk4B ∧ walk6H ∧ walk8H
      (recSmall: also the bytes of the patterns of N₆ are RAM bytes not otherwise known)

rec_frame6B :  recCheckB,  RoomCond,  InCls(T, m),  InPat(6, M₆, m),  ∀ j, RestB(tr(j))
               →  FrameOut  ∧  (InPat(0, L, frame(m, i)) ∨ InPat(6, N₆, frame(m, i)) ∨ rt(frame(m, i)) ≠ rt(r))
rec_frame8E :  a chain's third frame from N₆ (ChainColour, ChainEnd; round 44: rec_frame8C)

loop_sites_of_rows :  as in round 42, with the hypotheses
      ∀ n ∈ [b, a),  U3(n)  →  ∀ j, LateS(scrL, 7,500, tr_n(j))                                          (was U2(n))
      ∀ n ∈ [b, a),  U3(n)  →  ∀ j, ReadsAt(Z₁, tr_n(j))                                                   (was U2(n))
      ∀ n ∈ (b, a),  c(seq n) = 6  ∧  c(seq(n − 1)) = 6  ∧  b + 1 < n  ∧  c(seq(n − 2)) = 6  →  ∀ j, Off(tr_n(j))
                                                                         (was: the last two premises, or 43 ≤ off(seq n))
      (ChainColour adds a premise on j to the last one)
```

`FrameOut` gives `SiteOK` but `Xbit` on each instruction, as before; `RestB` asks only that the head's reads are in free cells of the map.

The fields of `chg` (for every `j`):

```
roomLateU  :  b₁ ≤ n < a₂  ∧  U3(n)  →  LateS(scrL, 7,500, tr_n(j))                was   U2(n)  →  …
roomReads  :  b₁ ≤ n < a₂  ∧  U3(n)  →  ReadsAt(Z₁, tr_n(j))                        was   U2(n)  →  …
roomOff₆   :  b₁ < n < a₂  ∧  c(seq n) = 6  ∧  c(seq(n − 1)) = 6  ∧  b₁ + 1 < n  ∧  c(seq(n − 2)) = 6  →  Off(tr_n(j))
                                                     was   … ∧ ((b₁ + 1 < n ∧ c(seq(n − 2)) = 6)  ∨  43 ≤ off(seq n))  →  …
U2(n)  =  n = b₁  ∨  (b₁ + 1 < n  ∧  c(seq(n − 1)) = 6  ∧  c(seq(n − 2)) = 6)
```

`U3(n) → U2(n)` (`ChainTimer.u2_of_u3`), and the new `roomOff₆` has one disjunct less in a premise, so each new field is implied by the old one. The form of `roomOff₆` in the route is the narrower one of [The frame counter's low bits across a chain](d-2-4-2-16-ChainColour.md).

Lean: `Theorems/ChainTimer.lean` (new: `findLdaBne`, `gtI`, `zOFT`, `zOT`, `U3`, `u2_of_u3`, `u3_next`); `Theorems/LoopTime.lean` (new: `walk8B` (measured only since ChainColour), `part6`, `mem_take_or_drop`; changed: `walk3B` (its search keeps `gt` apart), `walk6B` (measured only), `walk6H` (in parts, `partsOf`: `parts6`, `walk6H_zero`, `walk6H_succ`, `walk6H_mem`), `recSmall`, `recCheckB`, `recCheckB_of`, `recB_parts`, `rec_frame1B` to `rec_frame4B`, `rec_frame6B`, `loop_sites_of_rows`; removed: `rec_frame7B`; `walk7B` measured only); `Theorems/ChainRecords.lean` (comments only: `offTop`, `lowOf`, `highOf` measured only); `Theorems/Route.lean` (the three fields, `ChangesK.roomSites`). `BufferEnd.FactsE.music` is unchanged in its text: its list `L₆` is now the triple `(L₆, M₆, N₆)`. Private: `Proof/SiteMusicW0.lean` to `SiteMusicW7.lean` (walk (viii), ChainColour), `SiteMusicV0.lean` to `SiteMusicV5.lean` (walk (vi) in six parts of 2); the patterns `recL0`, `recL6`, `recM6` and the new `recN6` in `Proof/RoomPause.lean`. The theorems without the ROM use only the axioms `propext`, `Classical.choice`, `Quot.sound`.

## How it works

**The classes of a frame's start.**

| class | which frames | walk | asked | the class of the next frame |
|---|---|---|---|---|
| `InPat(0, L)` | after a frame from 0; after a chain's first or second frame, at 0 | (ii) | the head's reads | `L`, `L₆`, or another routine |
| `InPat(6, L₆)` | a chain's first frame | (iii) | the head's reads | `L` (at 0), `M₆` (at 6), or another routine |
| `InPat(6, M₆)` | a chain's second frame | (vi) | the head's reads | `L` (at 0), `N₆` (at 6), or another routine |
| `InPat(6, N₆)` | a chain's third frame | (viii) | the head's reads, `roomOff₆` | `U3` |
| `U3`, at 0 | the room's first frame; after a chain of three or more | (i) | `roomReads`, `roomLateU`, the head's reads | `L`, `L₆`, or another routine |
| `U3`, at 6 | a chain's fourth frame and later | (iv) | `roomReads`, `roomLateU`, `roomOff₆`, the head's reads | `U3` |

"Another routine": the frame ends with the routine byte not the player's; such a frame is the room's last frame (`roomStay`).

**The counter.** `ChainTimer.gtI` finds the counter in the ROM: the operand of the first `LDA abs` followed by `BNE` in the game timer's routine. The searches of the walks (iii) and (vi) keep it apart (`zOFT`), so an end whose frame wrote the timer's record (the counter at its full value) and one whose earlier frame wrote it (one less) are not joined. The patterns of `L₆` (4) and `M₆` keep the counter when the end knows it: `L₆` has the offsets 14 and 21 without the counter, and 20 and 27 with it. Without the frame counter and the pause split of ChainColour, the patterns of `M₆` without the first buffer's bytes had the offsets 28, 34, 35, 41, 42 and 48 (9 patterns; round 42 had 47, 49, 54 and 55 too); from each, walk (vi) proved `Off` (measured natively in three parts of three: 327 s, 347 s, 326 s, all true).

**A chain's second frame ends in a class.** For the walk (ii) to take the frame after a chain's second frame at the control 0, the ends must know the first buffer's records, which the frames before wrote. So the patterns of `M₆` hold the first buffer's 63 bytes too: with the pause split and the frame counter of ChainColour, 12 patterns (offsets 28 to 41). Walk (vi)'s search keeps apart the first free bytes of `L₆ ++ M₆`: two patterns of `M₆` with the same offset and counter differ at the first free byte of the pattern of `L₆` that they came from. Its ends:

* with the control at 0: 10 patterns of the first buffer (`N₀`), all with known headers; they join `L` (19 patterns in all). The walk (ii) takes the next frame from them;
* with the control at 6: 28 patterns (`N₆`) with the offsets 42, 48, 49 and 55 (`gen-proofs` puts those that agree in the bytes that the walk (viii) keeps apart into one: 16, see [The frame counter's low bits across a chain](d-2-4-2-16-ChainColour.md)).

(Without the frame counter and the pause split: `M₆` 16 patterns with the offsets 28 to 48, all with every record's header and length known, `N₀` 22, `N₆` 45 with the offsets 42 to 62.) `gen-proofs` finds `N₀` and `N₆` with one search per pattern of `M₆` (`recChain`'s `apart`): the kept bytes keep the starts apart, so the ends are those of one search from all, but one search from all needed 5.9 GB.

**`Off` on a chain's third frame.** With the game timer's counter alone the walks still do not know the frame counter or the objects. A colour record is written only on a frame whose frame counter is a multiple of 8, so on real runs at most once in 8 frames; without the frame counter the walk lets every frame write one while the offset is below 49. The player's colour record is written only where he is hurt or takes a power-up. So without the frame counter the offset could start at 62 on a chain's third frame, and a coin's second record then starts at 67. [The frame counter's low bits across a chain](d-2-4-2-16-ChainColour.md) carries the frame counter's low three bits and the pause bit across frames, and proves `Off` there but where the control is 6.

**On real frames** (`buffer-ctl-check FM2 100 recreal`, the movie's 111 room frames and 100 small and 100 big own runs, 51,791 and 55,755 frames): every frame after a chain's first frame starts in `L` or `M₆` (movie 10, small 430, big 435 frames), every frame after a chain's second frame in `L` or `N₆` (movie 2, small 64, big 75), every frame after a frame from 0 in `L` or `L₆`. No frame is in no class. On the own runs, but the room's first frame, `roomReads` and `roomLateU` are now asked on 7 small and 19 big frames (round 42: 71 and 94), and `roomOff₆` on 6 and 18 (round 42 too: on these runs no chain's second frame started at 43 or more).

These numbers are from the final patterns (`L` 19, `L₆` 4, `M₆` 12, `N₆` 16).

What the frames write (`buffer-ctl-check FM2 300 d23real`, measured only; the movie's 111 room frames and 300 small and 300 big own runs, 151,948 and 154,043 frames): the timer's record is written only on frames where the game timer's counter is 0 at the routine's entry (4, 3,127 and 3,174 frames) and never within 23 frames of another; the timer control is 0 at every frame's start; a colour record of the background is written only where the frame counter's low three bits are 0 at the colour rotation (14, 9,441 and 9,553 frames) and never within 7 frames of another; no frame enters `GetPlayerColors`.

## Private build times

The full `prove.py` with two files at a time, beside another build (load 12 to 15):

| file | walk | time |
|---|---|---|
| `SiteMusic1` | (i) | 235 s |
| `SiteMusic2` | (ii), from 19 patterns | 81 s |
| `SiteMusic3`, `SiteMusic5` | (iii), two halves | 145 s, 217 s |
| `SiteMusic4` | (iv) | 159 s |
| `SiteMusicV0` to `SiteMusicV5` | (vi), two patterns each | 150, 217, 185, 199, 188, 181 s |
| `SiteMusicW0` to `SiteMusicW7` | (viii), see [The frame counter's low bits across a chain](d-2-4-2-16-ChainColour.md) | 150 to 242 s |

Every file takes 242 s or less.

## What is not proved

* `roomOff₆` from a chain's third frame on (see above).
* `roomReads`, `roomLateU` on the frames `U3`, and `roomRead`.
