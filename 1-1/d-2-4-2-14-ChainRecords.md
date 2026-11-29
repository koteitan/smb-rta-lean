[← Back](README.md) | [English](d-2-4-2-14-ChainRecords.md) | [Japanese](d-2-4-2-14-ChainRecords-ja.md)

# The records after a chain's first frame

A **chain** is a run of consecutive frames of the room that start with the control of the screen's buffers at 6. On such a frame the screen update draws the second buffer (the records of a coin's block) and clears it. It does not clear the first buffer: the first buffer's records and its offset carry over to the next frame. A chain's first frame is a frame from the control at 6 after a frame from 0; its second frame is the frame after it, if that frame starts with the control at 6 too.

**Claim.** On a frame of the room after a chain's first frame, the walks know the screen buffers' records that the frame starts with: if it starts with the control at 0, the first buffer's records; if it starts with the control at 6 (a chain's second frame), the second buffer's records and the first buffer's offset. So on such a frame:

* the screen update's reads through its pointer read RAM, and every instruction away from the idle loop runs 6000 dots or more before the frame's end, with no bound asked on the screen update's loop; on a chain's second frame whose first buffer's offset at the start is 43 or more, this needs that the offset is below 64 where the code uses it (`roomOff₆`);
* on a chain's second frame whose first buffer's offset at the start is below 43, the offset is below 64 wherever the code uses it.

So `roomReads` and `roomLateU` are asked only on the room's first frame and on the frames after two frames from the control at 6, and `roomOff₆` only from a chain's third frame on and on a chain's second frame whose offset at the start is 43 or more. Round 44 ([The game timer's counter across a chain](d-2-4-2-15-ChainTimer.md)): with the game timer's counter in the patterns, walk (vi) proves `Off` from every pattern of `M₆` (walk (vii) is gone) and ends in a class too; `roomReads` and `roomLateU` are asked only after three frames from 6, and `roomOff₆` only from a chain's third frame on.

This is proved, with the checks on the ROM of [The time from the loops' back jumps](d-2-4-2-4-LoopTime.md). Walk (iii), the walk of a chain's first frame, now ends in a class of the records; the new walks (vi) and (vii) walk a chain's second frame from that class. The three fields are narrowed; each new field is implied by the old one. No field is removed. No field is added. What is not proved: `Off` from a chain's third frame on, and on a chain's second frame whose offset at the start is 43 or more (numbers below).

`tr_n(j)` is the machine after `j` instructions of frame `n`. `c(m)` is the control of the screen's buffers, `off(m)` the first buffer's offset, `rt(m)` the routine byte, `r` the reference machine. `InPat`, `fin0`, `U` are as in [The screen buffers' records](d-2-4-2-2-BufferRecords.md); `FrameOut`, `RestU`, `RestB` as in [The time from the loops' back jumps](d-2-4-2-4-LoopTime.md).

## The statement

```
U2(n)          :=  n = b  ∨  (b + 1 < n  ∧  c(seq(n − 1)) = 6  ∧  c(seq(n − 2)) = 6)
rtOut(B)       :=  the state B knows the routine byte, and it is not rt(r)
fin0R(L, L₆)   :=  fin0(L, L₆)  ∨  rtOut
firstFree(L₆)  :=  { the first buffer's byte after the records of s : s ∈ L₆ }       (the byte after the offset that s gives)
offOf(s)       :=  the first buffer's offset that the pattern s gives
offTop         :=  43
low(M₆)        :=  { s ∈ M₆ : offOf(s) < offTop }        high(M₆)  :=  { s ∈ M₆ : offTop ≤ offOf(s) }

walk1B, walk2B :  as before, with the end in fin0R(L, L₆)
walk3B(L₆')    :  walk (iii) from L₆' ⊆ L₆, the search keeping the bytes firstFree(L₆) apart, with the end in fin0R(L, M₆)
walk6B(M')     :  walk (vi) from M' ⊆ low(M₆): the offset kept apart; every read, the time and Off checked
walk7B         :  walk (vii) from high(M₆): every read through every pointer and the time checked, with no clamp; Off not checked
recCheckB(T, L, (L₆, M₆))  :=  recSmall ∧ walk1B ∧ walk2B ∧ walk3H ∧ walk4B ∧ walk7B ∧ walk6H
      (recSmall: also every pattern of M₆ gives the offset; walk3H: walk3B from L₆ in two parts; walk6H: walk6B from low(M₆) in three parts)

rec_frame1B, rec_frame2B :  … →  FrameOut ∧ (InPat(0, L, frame(m, i)) ∨ InPat(6, L₆, frame(m, i)) ∨ rt(frame(m, i)) ≠ rt(r))
rec_frame3B :  recCheckB,  RoomCond,  InCls(T, m),  InPat(6, L₆, m),  ∀ j, RestB(tr(j))
               →  FrameOut  ∧  (InPat(0, L, frame(m, i)) ∨ InPat(6, M₆, frame(m, i)) ∨ rt(frame(m, i)) ≠ rt(r))
rec_frame6B :  recCheckB,  RoomCond,  InCls(T, m),  InPat(6, low(M₆), m),  ∀ j, RestB(tr(j))                 →   FrameOut
rec_frame7B :  recCheckB,  RoomCond,  InCls(T, m),  InPat(6, high(M₆), m),  ∀ j, RestB(tr(j)) ∧ Off(tr(j))   →   FrameOut

loop_sites_of_rows :  as in round 39, with the hypotheses
      ∀ n ∈ [b, a),  U2(n)  →  ∀ j, LateS(scrL, 7,500, tr_n(j))                                                  (was U(n))
      ∀ n ∈ [b, a),  U2(n)  →  ∀ j, ReadsAt(Z₁, tr_n(j))                                                           (was U(n))
      ∀ n ∈ (b, a),  c(seq n) = 6  ∧  c(seq(n − 1)) = 6  ∧
                     ((b + 1 < n ∧ c(seq(n − 2)) = 6)  ∨  offTop ≤ off(seq n))  →  ∀ j, Off(tr_n(j))              (was without the last premise)
```

`FrameOut` gives `SiteOK` but `Xbit` on each instruction, as before; `RestB` asks only that the head's reads are in free cells of the map.

The fields of `chg` (for every `j`):

```
roomLateU  :  b₁ ≤ n < a₂  ∧  U2(n)  →  LateS(scrL, 7,500, tr_n(j))                was   U(n)  →  …
roomReads  :  b₁ ≤ n < a₂  ∧  U2(n)  →  ReadsAt(Z₁, tr_n(j))                        was   U(n)  →  …
roomOff₆   :  b₁ < n < a₂  ∧  c(seq n) = 6  ∧  c(seq(n − 1)) = 6  ∧
              ((b₁ + 1 < n  ∧  c(seq(n − 2)) = 6)  ∨  43 ≤ off(seq n))  →  Off(tr_n(j))
                                                                                      was   without the last premise
U(n)  =  n = b₁  ∨  (b₁ < n  ∧  c(seq(n − 1)) = 6)
```

`U2(n) → U(n)` (`ChainRecords.u_of_u2`), and the new `roomOff₆` has one premise more than the old, so each new field is implied by the old one.

Lean: `Theorems/ChainRecords.lean` (`U2`, `u_of_u2`, `u2_next`, `bufOne`, `zOB`, `firstFree`, `zOF`, `offOf`, `offTop`, `lowOf`, `highOf`, `hasOff`, `low_or_high`, `off_of_pat`, `rtOut`, `fin0R`, `end0R`); `Theorems/LoopTime.lean` (new: `walk6B`, `walk6H`, `walk6H_of`, `walk6H_mem`, `walk7B`, `walkChkT`, `rtI_lt`, `rec_frame6B`, `rec_frame7B`; changed: `walk1B`, `walk2B`, `walk3B`, `walk3H`, `walk3H_of`, `walk3H_mem`, `recSmall`, `recCheckB`, `recCheckB_of`, `recB_parts`, `walk1B_parts`, `rec_frame1B`, `rec_frame2B`, `rec_frame3B`, `rec_frame4B`, `loop_sites_of_rows`); `Theorems/EraseRange.lean` (measured only: `cfgBVt`, `walkCheckVt`, `vok_of_checkt`); `Theorems/Route.lean` (the three fields, `ChangesK.roomSites`). `BufferEnd.FactsE.music` is unchanged in its text: its list `L₆` is now the pair `(L₆, M₆)`. Private: `Proof/SiteMusic3.lean`, `SiteMusic5.lean` (walk (iii) in two parts), the new `Proof/SiteMusic6.lean` (walk (vii)) and `SiteMusic7.lean` to `SiteMusic9.lean` (walk (vi) in three parts); the patterns `recL0`, `recL6` and the new `recM6` in `Proof/RoomPause.lean`. The theorems without the ROM use only the axioms `propext`, `Classical.choice`, `Quot.sound`.

## How it works

**The classes of a frame's start.** Each frame of the room starts in one of these classes; the frames before it give the class.

| class | which frames | walk | asked | the class of the next frame |
|---|---|---|---|---|
| `InPat(0, L)` | after a frame from 0; after a chain's first frame, at 0 | (ii) | the head's reads | `L`, `L₆`, or another routine |
| `InPat(6, L₆)` | a chain's first frame | (iii) | the head's reads | `L` (at 0), `M₆` (at 6), or another routine |
| `InPat(6, M₆)`, offset below 43 | a chain's second frame | (vi) | the head's reads | `U2` |
| `InPat(6, M₆)`, offset 43 or more | a chain's second frame | (vii) | the head's reads, `Off` | `U2` |
| `U2`, at 0 | the room's first frame; after a chain of two or more | (i) | `roomReads`, `roomLateU`, the head's reads | `L`, `L₆`, or another routine |
| `U2`, at 6 | a chain's third frame and later | (iv) | `roomReads`, `roomLateU`, `roomOff₆`, the head's reads | `U2` |

"Another routine": the frame ends with the routine byte not the player's. Every frame of the room before the side pipe's entry starts in the player's routine (`roomStay`), so such a frame is the room's last frame, and its end needs no class.

**The end of a chain's first frame.** Walk (iii) starts from the 4 patterns of `L₆` (the coin's two records, with the timer's record, a colour record, both, or neither, and the second buffer's two records of the blank block). Its ends:

* with the control at 0: 12 patterns of the first buffer (`M0`): the records of the chain's first frame and of the frame before it. They join `L`, which now has 4 + 12 = 16 patterns, so the walk (ii) takes this frame.
* with the control at 6: 9 patterns (`M6`): the first buffer's offset (28, 34, 35, 40, 41, 42, 47, 48, 54) and the second buffer's two records.

**Ends with another routine need no pattern.** Before, the patterns `L` and `L₆` (6 each) also held the colour record of the player's palette. The code writes it only where the player is hurt or takes a power-up, and there it also sets the routine byte to another routine. With `fin0R` those ends need no pattern: `L` and `L₆` have 4 patterns each.

**Records in another order.** Two ends of walk (iii) can have the same offset and their records in another order: for example the coin and a colour record on the frame before and the timer's record on the chain's first frame, against the coin and the timer's record before and a colour record after. The walk's search keeps states with different offsets apart, but not these: it joined them, and the joined end does not know the record headers. From such a start the next frame's screen update has no known count. Without the routine test and without keeping more bytes apart, 5 of the 29 patterns of `M0` were of this kind; with the routine test alone, 3 of 14. The search now also keeps apart the first buffer's byte after the records of each pattern of `L₆` (`firstFree`, 4 bytes), where a chain's first frame writes its first header. Then all 12 patterns of `M0` know every header and length, and the search grows by 403 states (586,242 in place of 585,839).

**A chain's second frame.** In a frame the code writes up to five records into the first buffer, in this order: the coin's two records (14 bytes), the player's colour record (7, where he is hurt or takes a power-up), the timer's record (6), a colour record of the background (7, only below the offset 49). `Off` asks the offset below 64 where each writer starts. The walks do not know the frame counter, the timer's counter or the objects, so in the walk any frame may write any of them. From the offset 43 on, a frame of the walk with a coin and the player's colour record starts the timer's writer at 43 + 14 + 7 = 64 or more:

| walk (vi) from the offset | 28 | 34 | 35 | 40 | 41 | 42 | 47 | 48 | 54 |
|---|---|---|---|---|---|---|---|---|---|
| `Off` on every instruction | yes | yes | yes | yes | yes | yes | no | no | no |

(measured with walk (vi) from each pattern alone, `buffer-ctl-check FM2 0 d22:p`, with the patterns before the routine test; there 49 and 55 failed too). So walk (vi) starts from the 6 patterns below 43, and walk (vii), which does not keep the offset apart and checks no `Off`, from the other 3. On the real runs that round 39 measured (`d21chain`, the movie and 300 small and 300 big own runs), a chain's second frame starts with the offset 42 or less.

**On real frames** (`buffer-ctl-check FM2 100 recreal`, the movie's 111 room frames and 100 small and 100 big own runs, 51,791 and 55,755 frames): every frame after a chain's first frame starts in `L` or `M6` (movie 10, small 430, big 435 frames), and every frame after a frame from 0 in `L` or `L₆`. No frame is in no class. On the own runs, but the room's first frame, `roomReads` and `roomLateU` are now asked on 71 small and 94 big frames (until round 41 on 501 and 529), and `roomOff₆` on 6 and 18 (until round 41 on 69 and 92). A chain's second frame started with the offset 41 or less (small) and 35 or less (big). The back jumps of the screen update's loop ran at dot 6,539 or earlier (`loopreal`, the movie and 1,100 small and 1,100 big own runs), so `roomLateU` holds on these frames with 961 dots to spare.

**Tried, not used.**

* All 63 bytes of the first buffer kept apart in walk (iii)'s search: all patterns of `M0` know their headers (67 patterns), but the native check of walk (iii)'s first part took 917 s.
* The table of every state of the search (`EraseRange.walkCheckVt 1`; the walks take the states that the search reached twice): walk (iii)'s first part took 777 s.
* These times were measured through the measuring mode `d22`, which runs about 3.5 times slower than the checks' own definitions (walk (iii)'s first part: 861 s there, 250 s through `d20walks`); the 917 s and 777 s should be read against 861 s.

**Size** (native checks through `buffer-ctl-check FM2 1 d20walks:K`, several at once, load about 11 to 13):

| walk | starts | native check |
|---|---|---|
| (iii), first part | 2 patterns of `L₆` | 165 s |
| (iii), second part | 2 patterns of `L₆` | 183 s |
| (vi), three parts | 2, 2, 2 patterns of `M₆` | 177 s, 175 s, 175 s |
| (vii) | 3 patterns of `M₆` | 95 s |
| (ii) | 16 patterns of `L` | 113 s |
| (i) | control 0 | 283 s |

Private build times are in the next section.

## Private build times

In a full `prove.py` (all private files built at once, load about 7 to 12; round 39's first full build in parentheses):

| file | walk | time |
|---|---|---|
| `SiteMusic1` | (i) | 345 s (371 s) |
| `SiteMusic2` | (ii), now from 16 patterns | 143 s (131 s) |
| `SiteMusic3` | (iii), first part (2 patterns; was 3) | 260 s (242 s) |
| `SiteMusic5` | (iii), second part (2 patterns; was 3) | 259 s (335 s) |
| `SiteMusic4` | (iv) | 249 s (251 s) |
| `SiteMusic6` | (vii), new | 140 s |
| `SiteMusic7`, `8`, `9` | (vi) in three parts, new | 244 s, 250 s, 243 s |

So the four new files add about 880 s of building; at that load every file but SiteMusic1 stays under 300 s. `gen-proofs` finds the patterns `M0`, `M6` with the search of round 28's walk (iii) and the same kept bytes (about 40 s).

## What is not proved

* `roomOff₆` from a chain's third frame on, and on a chain's second frame whose offset at the start is 43 or more. A proof would need, carried from frame to frame, that the timer's record and a colour record are not written on two consecutive frames (the timer's counter and the frame counter), and the objects that can hurt the player.
* `roomReads`, `roomLateU` on the frames `U2`, and `roomRead`.
