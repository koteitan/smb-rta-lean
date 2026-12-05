[← Back](README.md) | [English](d-2-4-2-17-ChainEnd.md) | [Japanese](d-2-4-2-17-ChainEnd-ja.md)

# The end of a chain's third frame

A **chain** is a run of consecutive frames of the room that start with the control of the screen's buffers at 6 ([The records after a chain's first frame](d-2-4-2-14-ChainRecords.md)). In the room only a coin's erase sets the control to 6, and the screen update sets it to 0 at every frame's start. The player's collision routine takes at most one coin a frame: a coin ends the routine. So a chain of `k` frames comes after `k` frames in a row that each took a coin.

Round 44 walked a chain's first, second and third frames from classes of the first buffer's records (`L₆`, `M₆`, `N₆`; [The game timer's counter across a chain](d-2-4-2-15-ChainTimer.md), [The frame counter's low bits across a chain](d-2-4-2-16-ChainColour.md)). But the walk (viii) of a chain's third frame asked nothing at its end. So the frame after a chain's third frame had no class, and the route asked the time of the screen update's loop (`roomLateU`) and the reads through its pointer (`roomReads`) there.

**Claim.** The walk (viii) ends in a class too: with the control at 0 in a pattern of `L` (the patterns `P₀` of its ends join `L`, and the walk (ii) takes the next frame), or with the control at 6, or with another routine. So `roomLateU` and `roomReads` are asked only on the frames `U₄`: the room's first frame, a chain's fourth frame and later frames of a chain, and the frame after a chain of four or more frames. No measured chain has four frames.

This is proved, with the checks on the ROM. The fields `roomLateU` and `roomReads` are narrowed; each new field is implied by the old one. No field is removed. No field is added. `roomOff₆` is not changed: a bound on a chain's length is not proved (see below).

`tr_n(j)` is the machine after `j` instructions of frame `n`. `c(m)` is the control of the screen's buffers. `InPat`, `U₃`, `walk8C`, `walk8H` are as in [The frame counter's low bits across a chain](d-2-4-2-16-ChainColour.md).

## The statement

```
U₄(n)  :=  n = b  ∨  (b + 2 < n  ∧  c(seq(n − 1)) = 6  ∧  c(seq(n − 2)) = 6  ∧  c(seq(n − 3)) = 6  ∧
                      (c(seq n) = 6  ∨  (b + 3 < n  ∧  c(seq(n − 4)) = 6)))
U₄(n)  →  U₃(n)                                                                    (ChainEnd.u3_of_u4)

zOTE(Lk)   :=  zOTF, and the first free bytes of the patterns of Lk kept apart
walk8E(L, Lk, S)  :=  walk8C from S with the search zOTE(Lk), and at the frame's end:
                      c = 0 and a pattern of L,  or  c = 6,  or  the routine known and not the player's
walk8H     :=  walk8E(L, L₆ ++ M₆ ++ N₆) on each part of N₆
recCheckB(T, L, (L₆, M₆, N₆))  :=  recSmall ∧ walk1B ∧ walk2B ∧ walk3H ∧ walk4B ∧ walk6H ∧ walk8H

rec_frame8E :  recCheckB,  RoomCond,  InCls(T, m),  InPat(6, N₆, m),  ∀ j, RestB(tr(j)) ∧ (c(tr(j)) = 6 → Off(tr(j)))
               →   FrameOut  ∧  (InPat(0, L, frame m i)  ∨  c(frame m i) = 6  ∨  rt(frame m i) ≠ rt(r))

loop_sites_of_rows :  as before, with lateU and reads asked on U₄ in place of U₃
```

The fields of `chg` (for every `j`):

```
roomLateU  :  b₁ ≤ n < a₂  ∧  U₄(n)  →  LateS(scrL, 7,500, tr_n(j))          was  … ∧ U₃(n) → …
roomReads  :  b₁ ≤ n < a₂  ∧  U₄(n)  →  ReadsAt(ptrS, tr_n(j))               was  … ∧ U₃(n) → …
```

`U₄(n)` is a condition on the starts of the frames `n − 4` to `n`. It is not the negation of what the fields conclude. Each new field asks less than the old one.

Lean: `Theorems/ChainEnd.lean` (new: `U4`, `u3_of_u4`, `u4_six`, `u4_four`, `zOTE`, `anyEnd`, `anyEnd_idx`); `Theorems/LoopTime.lean` (new: `walk8E`, `rec_frame8E`; changed: `walk8H` and its three lemmas, `part8` (1), `parts8` (27), `recCheckB`, `recCheckB_of`, `recB_parts`, `loop_sites_of_rows`; `rec_frame8C` is gone, `walk8C` is measured only); `Theorems/Route.lean` (`roomLateU`, `roomReads`). Private: `Proof/SiteMusicW0.lean` to `SiteMusicW27.lean` (the walk (viii), one pattern a part), `recL0` with the patterns `P₀` and `recN6` merged in a new way in `Proof/RoomPause.lean`. The theorems without the ROM use only the axioms `propext`, `Classical.choice`, `Quot.sound`.

## How it works

**The class at the end.** The walk (viii) is `walk8C` with the class check of the other walks at its end (`ChainRecords.fin0R`): with the control at 0 the end must know a pattern of `L`; with the control at 6 any end is accepted (`ChainEnd.anyEnd`, one empty pattern); a known routine other than the player's is the room's last frame.

**Whole records at the end.** At a frame from the control at 0 the screen update reads the first buffer's records one after another, so the next walk must know every record's header. The search keeps apart the first free bytes of the patterns of `L₆`, `M₆` and `N₆` (`ChainEnd.zOTE`): these bytes are where a frame of a chain wrote its first record, so two ends with records in another order are not joined. Round 44 merged the patterns of `N₆` that agree on the offset, the game timer's counter and the frame counter's low bits; such a merged pattern does not know all the record headers (measured: 7 of the 16 merged patterns miss some). Now `gen-proofs` merges only patterns that agree on these first free bytes too, which the walk joins anyway.

**The patterns** (`gen-proofs`, `buffer-ctl-check FM2 0 d24p:28`): `L₆` 4, `M₆` 12, `N₆` 28 (offsets 42 once, 48 six times, 49 three times, 55 eighteen times). The merge by every byte that the walk keeps apart merges none of them, and every pattern of `N₆` knows every record header below its offset (18, 21, 24 or 27 bytes). The ends of the walk (viii) with the control at 0 give `P₀`, 17 patterns; with them `L` has 36 (19 before). The walk (ii) from `P₀` (with the classes `L` and `L₆` at its end) is true, 70 s natively.

**Size** (natively, `d24p:28`, one process, parts of two patterns): the 14 parts are true in 143 to 395 s, 3,166 s in all (round 44's `walk8C` from 16 merged patterns: 1,532 s), with at most 1.5 GB. A start at offset 48 costs about 180 to 260 s, one at 55 about 70 to 100 s. In the private build two patterns in a part took up to 493 s (a 48 and a 55, load about 11), so the private build has one pattern a part (`part8` = 1). The full `prove.py` (two files at a time, beside other builds): `SiteMusicW0` to `SiteMusicW27` take 99 to 328 s (the six starts at 48: 271 to 328 s; at 55: 116 to 148 s), 4,660 s in all (round 44: eight files, about 1,690 s). `gen-proofs` takes the search of `P₀` too (about 700 s natively).

## A chain's length (measured, not proved)

The brief of this round asked first for a bound on a chain's length, or for `Off` on a chain's fourth frame and later from the facts across frames of rounds 42 to 44 (the game timer's counter, the frame counter's low bits, the pause bit). Neither is proved. The facts across frames cannot give it:

* The uses of the first buffer's offset on a chain's third frame fail `Off` in one case only: from `N₆` at offset 49 (three coins and a colour record on the three frames before), a coin (to 63) and then the game timer's record (to 69, the second entry of `OutputNumbers` for a digit it does not print). A chain's fourth frame starts at offset 56, 62, 63 or 69; it fails `Off` after a coin, or at 63 with the game timer's record.
* Both cases need four frames in a row that each take a coin.
* The game timer's counter and the frame counter's low bits move together in the room (both by one a frame), so `S = (counter + fc) mod 8` is the same on every frame of the room. The area change clears the frame counter and the counter is 0 then, so `S` is the same on every run: measured `S = 1` on the movie's room frames, and with 0 to 5 idle frames inserted before the vertical pipe's entry. With `S = 1` the timer's record comes on the frame right after a colour record: exactly the failing case (a colour record on a chain's second frame, the timer's record on its third). So the timing never excludes it; only the room's geometry does.

On real frames no run has four coin frames in a row:

| search (own inputs, measured only) | frames | longest run of coin frames |
|---|---|---|
| 20,000 random runs from the movie's room frames, half big | 5,420,830 | 3 (2,959 runs of 3) |
| one jump from each of 8,775 ground states, A held 1 to 40 frames, 5 horizontal inputs | 81,298,391 | 3 |
| every input (10 choices) on the 2 frames before each of 68 runs of 3, and every input on frames that take a coin | 44,085,770 | 3 |

A proof would need where the player's seven collision points are on four frames in a row, and which coins are left; part c's room theorems are proved through `SiteOK`, so part d cannot use them (a cycle).

## The room's first frame (measured, not used)

The rows of the time of the first change know the first buffer at the room's first control: all 14,224 states with control know the control at 0 and a pattern of `L` (the game timer's record, offset 6). So the room's first frame is in the class of `L` too. The check needs the rows of the first change, which `recCheckB` does not see; it would go into a check of `BufferControl` or a new field of `Route.RoomChecks`. Not done in this round.

Round 47: the check is `FirstClass.firstCheck`, and the route asks `roomLateU`, `roomReads` only on `U₅` (`U₄` without the room's first frame; `FirstClass.loop_sites_first`; [The room's first frame in a class of the records](d-2-4-2-18-FirstClass.md)).

## What is not proved

* `roomOff₆` (unchanged): `Off` on a chain's third frame after a coin taken in that frame, and on a chain's fourth frame and later.
* `roomLateU`, `roomReads` on the frames `U₄`: the room's first frame, a chain's fourth frame and later, the frame after a chain of four or more.
* `roomRead` (unchanged).
