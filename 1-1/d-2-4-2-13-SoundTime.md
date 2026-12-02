[← Back](README.md) | [English](d-2-4-2-13-SoundTime.md) | [Japanese](d-2-4-2-13-SoundTime-ja.md)

# The sound routine's time on the frames U

**Claim.** On the room's first frame and on every frame of the room after a frame that starts with the control of the screen's buffers at 6 (the frames `U`), if each back jump of the screen update's loop over the buffer's records runs at dot 7,500 or earlier, every instruction away from the idle loop runs 6000 dots or more before the frame's end. Nothing is asked of the sound routine on these frames.

This is proved, with the checks on the ROM of [The time from the loops' back jumps](d-2-4-2-4-LoopTime.md), whose walks (i) and (iv) now walk the sound routine with the music handler's split of [The sound routine's loops in the room's walks](d-2-4-2-12-SoundLoops.md) and clamp the time only at the screen update's loop. The field `roomLateU` is narrowed: it asks only the screen update's loop. It is not weaker than before at that loop: it asks dot 7,500 or earlier there, where it asked 9,000. No field is removed. No field is added.

`tr_n(j)` is the machine after `j` instructions of frame `n`. `pc`, `dot` are its program counter and its dot in the frame. `U(n)`, `InPat`, `RestU` are as in [The screen buffers' records](d-2-4-2-2-BufferRecords.md) and [The time from the loops' back jumps](d-2-4-2-4-LoopTime.md). `back(p)` says that the instruction at `p` is a branch with a negative offset or a `JMP` to an address at or before `p`. `LateS(q, D, m)` is `q(pc(m)) → dot(m) ≤ D`.

## The statement

```
scrL(p)      :=  RepeatByte ≤ p < UpdateScreen + 16  ∧  back(p)          (the screen update's loop's back jumps)
scrQ(p)      =   sndQ(p) ∨ scrL(p)                                       (until round 38: and the sound routine's)
scrDot       :=  7,500
walk1B, walk4B : the walks (i), (iv) with splitR (round 38's split of the music handler) and the clamp at scrL to scrDot   (walkChkU)

rec_frame1B  :  recCheckB(T, L, L₆),  RoomCond(r, K_M, m),  InCls(T, m),  c(m) = 0,
                ∀ j, ReadsAt(Z₁, tr(j)) ∧ HeadFree(tr(j)) ∧ LateS(scrL, scrDot, tr(j))
                →  (∀ j, SiteX(tr(j)))  ∧  (InPat(0, L, frame(m, i)) ∨ InPat(6, L₆, frame(m, i)))
rec_frame4B  :  the same with c(m) = 6 and ∀ j, Off(tr(j)), and no class at the frame's end

loop_sites_of_rows :  as in round 38, with the hypothesis on the frames U
                      ∀ n ∈ [b, a),  U(n)  →  ∀ j, LateS(scrL, scrDot, tr_n(j))      in place of   LateS(scrQ, 9,000, tr_n(j))
```

`SiteX` is `SiteOK` without its part `Xbit`, as before; its time part says that away from the idle loop the dot is at most 6000 dots before the frame's end.

The field of `chg` (for every `n ∈ [b₁, a₂)` and every `j`):

```
roomLateU  :  U(n)  →  LateS(scrL, 7,500, tr_n(j))          was   U(n)  →  LateS(scrQ, 9,000, tr_n(j))
```

So it asks nothing at the back jumps of the sound routine's code, and more at the back jumps of the screen update's loop (dot 7,500 in place of 9,000).

Lean: `Theorems/SoundTime.lean` (`scrDot`, `scrDot_lt`, `walkChkU`; measured only: `zsplitAt`, `cov_zsplitAt`, `spent_zsplitAt`, `findZ`, `sfxScan`, `sfxData`, `sfxScan_lt`, `sfxData_lt`, `splitU`, `covF_splitU`, `spent_splitU`); `Theorems/LoopTime.lean` (`scrL`; changed: `walk1B`, `walk4B`, `walk1B_parts`, `rec_frame1B`, `rec_frame4B`, `loop_sites_of_rows`); `Theorems/Route.lean` (the field `roomLateU`). Private: `Proof/SiteMusic1.lean`, `Proof/SiteMusic4.lean` (the same generated files; they check the new `walk1B`, `walk4B`). The theorems without the ROM use only the axioms `propext`, `Classical.choice`, `Quot.sound`.

## How it works

**The sprite-0 wait.** After the sound routine the handler reads the joypads, runs the pause routine, the top score, the timers and the random number, and then waits for the sprite-0 flag to clear, and after it for the flag to be set. In the emulator's model the flag is cleared at dot 6,821 and set at dot 17,732 (`dotSpr0`). The walk splits its time at those dots where it reads the PPU's status. If the walk's last dot at the wait for the clear reaches 17,732, the walk keeps a piece where this frame's flag is already set, and that piece waits into the next frame: the walk's check fails there (its states reach the cap). So the walk needs a last dot below 17,732 at that wait.

**Where the walk's bound grows.** Walk (iv) with the music handler's split and the clamp only at the screen update's loop, at dot 9,000 (`buffer-ctl-check FM2 1 d21snd:iv:scr:9000`, the search as a program): its largest last dot at each place, the growth of each piece, and the largest time of the piece on real frames (`d21real`, the movie and 100 small and 100 big own runs, all room frames):

| place | walk's last dot | walk's growth | real largest time of the piece |
|---|---|---|---|
| the sound routine's entry | 9,186 | | |
| after square 1's sound effects | 9,909 | 723 | 495 (with the routine's head) |
| after square 2's sound effects | 10,662 | 753 | 402 |
| after the noise's sound effects | 10,734 | 72 | 72 |
| after the music handler | 13,386 | 2,652 | 1,365 |
| after the joypads | 15,177 | 1,629 (with the routine's tail) | 1,626 + 162 |
| after the pause routine (the music table's region's end) | 15,426 | 249 | 174 |
| after the top score | 16,746 | 1,320 | 990 |
| after the timers | 18,804 | 2,058 | 1,518 |
| at the random number's loop | 19,140 | 336 | 375 |

The wait is passed by 2 states. The real frames of these runs come to the wait at dot 11,804 or earlier.

**The music handler's bound is tight.** The music table allows states where an event song starts on a frame `U` (the queue is set). On real frames with the event music's queue set at the frame's start (`d21real ... :EventMusicQueue=XX`, 20 small and 20 big runs for each of the 7 songs), the music handler takes up to 2,199 to 2,643 dots (2,643: the hurry-up song). The walk's bound is 2,652. So the music handler leaves no room. From the sound routine's entry to the wait, the largest real times of the pieces add up to 969 + 2,643 + 1,962 + 2,901 = 8,475 dots; with the screen update's loop at 9,000 the wait leaves 17,732 − 9,186 = 8,546. The walk's bound is about 10,000: the sound effects, the top score and the timers are walked with all their bytes unknown. A proof at 9,000 would need those bytes known at each frame's start.

**The dot of the screen update's loop.** The walk's last dot at the wait grows with the clamp's dot `D` as about `D + 10,197`. At `D = 7,500` no state is capped: the last dot at the wait is 17,697 in walk (iv) and 17,694 in walk (i). So `scrDot` = 7,500.

**Tried, not used.**

* The sound effects' queues and buffers split by their lowest set bit (`SoundTime.splitU`, at the `LDY zp` of each queue and the first `LDA zp` of its buffer, found from the code between `SoundEngine` and `MusicHandler`): the bound of square 1's effects falls from 723 to 657, of square 2's from 753 to 663 (156 dots), and walk (iv)'s search takes 297,863 states (261,068 without) and twice the time. At dots 8,000 and 8,500 the wait is still passed.
* States kept apart by their last dot in 64-dot steps in the sound routine's code (the search's key only): the search passed 5.8 GB and was stopped.

**Size** (searches as programs; native checks as the private proof runs them, `d20walks:c1d4`, all four in one process, load about 10):

| walk | clamp | search: states | native check |
|---|---|---|---|
| (i), round 38 | the sound's and the screen update's loop's back jumps, 9,000 | 273,205 | 101 s |
| (i), round 39 | the screen update's loop's back jumps, 7,500 | 240,804 | 306 s |
| (iv), round 38 | the sound's and the screen update's loop's back jumps, 9,000 | 294,450 | 93 s |
| (iv), round 39 | the screen update's loop's back jumps, 7,500 | 261,068 | 151 s |

So the check of walk (i) takes about three times as long, and of walk (iv) about 1.6 times. In the full build (load about 18) `Proof.SiteMusic1` took 371 s and `Proof.SiteMusic4` 251 s; in round 38's first full build (load about 10) they took 260 s and 149 s, while the files that did not change took about the same time in both (`SiteMusic2` 131 s and 138 s, `SiteMusic3` 242 s and 236 s, `SiteMusic5` 335 s and 317 s). On a quiet machine round 36 measured 147 s and 78 s for the old walks, so the new ones should take about 230 s and 130 s.

## Measured on real frames

`buffer-ctl-check FM2 1100 loopreal` (round 39 checks the screen update's loop against 7,500, on every frame of the room, not only on the frames `U`): the movie's room frames and own runs from them (random inputs, 1,100 runs small and 1,100 big, up to 600 frames each).

| run | frames | the screen update's loop's back jumps: largest dot (how many ran) | the sound routine's back jumps: largest dot (no longer asked) |
|---|---|---|---|
| the movie in the room | 111 | 5,420 (404) | 6,200 |
| own runs, small | 578,997 | 6,008 (884,680) | 6,784 |
| own runs, big | 577,374 | 6,539 (895,399) | 7,463 |

So the field holds on every measured frame, with a margin of 961 dots (it was 1,537 dots for the sound routine's back jumps against 9,000). On the frames `U` alone (`d20real`, 100 small and 100 big runs) the screen update's loop's largest dot is 6,008.

## The chains of coin frames (measured; for `roomReads` and `roomOff₆`)

`roomReads` and `roomOff₆` are asked on the frames after a frame from the control at 6. The control at 6 comes from a coin: the coin's erase writes the new picture into the second screen buffer and sets the control to 6. On a frame that starts with the control at 6 the screen update draws the second buffer and clears it, but not the first, so the first buffer keeps the records of every frame of a chain of such frames. `buffer-ctl-check FM2 300 d21chain`: the movie's room and 300 small and 300 big own runs (322,746 frames):

* A frame takes at most 1 coin (2,737 frames take one).
* A chain of frames that start with the control at 6 has 1, 2 or 3 frames (small runs: 1,070, 137, 11 chains; big: 964, 168, 40; the movie: 8, 1, 1). The longest run of consecutive frames that take a coin is 3.
* A frame of a chain that takes a coin adds 14 bytes to the first buffer (the coin count's record and the score's record), and 20 or 21 with the timer's record; a frame that takes none adds 0, 6 or 7 (the timer's record or a colour record).
* The first buffer's offset: at most 42 at the start of the first frame of a chain, 42 at the second, 55 at the third, and 55 during any frame. A fourth coin frame from 55 would write up to 69 bytes, past the first buffer's 63 bytes into the second buffer.
* The first buffer's shapes (the records' headers up to the end mark) at the start of the frames of chains and of the frame after a chain: 5 to 7 kinds at each place, made of three kinds of record (the coin count with the score, the colour record, the timer's record).

So on real runs `roomOff₆` rests on one fact: **a frame that starts with the control at 6 after two frames that started with it at 6 takes no coin** (the chains have at most 3 frames). Part d's walks do not know the player's position, so they cannot prove it: it comes from the player's motion over three frames and the coins' places. An invariant that part d's walks can keep, given this one-frame fact: the first buffer's shape at the start of each frame of a chain and of the frame after it (the classes of `BufferRecords` carried through chains: place 1, 2, 3 and after), with the offset below 64. Then every frame starts in a class of the screen buffers' records, the screen update's loop has a count that the walk knows, and `roomReads`, `roomOff₆` and `roomLateU` would all follow. The cost: round 28 tried end classes for the frames from the control at 6, and walk (ii) with 35 patterns did not finish in 20 minutes; the walks are larger now. Not done in this round.

## Uses from other parts

* Part d: `SoundLoops` (`splitS`, `sndData`, `covF_splitR`, `spent_splitR`, `aidsS`, `forgetS`, `advS`, `covF_then`, `spent_then`), `EraseRange` (`walkCheckV`, `vok_of_check`, `splitData`, `rulesOf`, `aidsV`, `keyL`, `keyData`), `EraseRow` (`zsplitL`, `cov_zsplitL`, `spent_zsplitL`, for the measured split only), `ReadTiles.frameVI`, the rest of `LoopTime` and `BufferRecords` as before.
* `TaintRun` (`Cov`, `bitList`), `EraseSplit.SpentKeep`, `ScreenPage` (`placesR`, `envR`).
* No cycle: none of these uses `roomSites`, `Run.roomSites` or a field of `chg`.

## What changed in the route

* Field narrowed: `roomLateU` asks only the screen update's loop's back jumps, at dot 7,500 (it asked them and the sound routine's at 9,000). It asks more at the screen update's loop.
* `LoopTime.loop_sites_of_rows` takes `LateS(scrL, scrDot)` on the frames `U`. `route_1_1` still concludes `1748 + j ≤ L`.
* `LoopTime.recCheckB` (asked by `RoomChecks.buffer`) asks the new walks (i) and (iv).

## Assumptions (not proved in Lean)

* `roomLateU`: on the room's first frame and on the frames after a frame that starts with the control of the screen's buffers at 6, the back jumps of the screen update's loop over the records run at dot 7,500 or earlier.
* `roomReads`, `roomRead`, `roomOff₆`, as before.

Round 42 ([The records after a chain's first frame](d-2-4-2-14-ChainRecords.md)): walk (iii) ends in a class of the records, and the walks (vi) and (vii) take a chain's second frame from it. `roomLateU` and `roomReads` are asked only on the room's first frame and on the frames after two frames that start with the control at 6 (`U2`); `roomOff₆` only from a chain's third frame on, and on a chain's second frame whose first buffer's offset at its start is 43 or more.

Round 44 ([The game timer's counter across a chain](d-2-4-2-15-ChainTimer.md)): the patterns hold the game timer's counter, so walk (vi) proves `Off` from every pattern of a chain's second frame, ends in a class of the records, and the new walk (viii) takes a chain's third frame from it; walk (vii) is gone. `roomLateU` and `roomReads` are asked only on the room's first frame and on the frames after three frames that start with the control at 6 (`U3`); `roomOff₆` only from a chain's third frame on.

Round 44 ([The frame counter's low bits across a chain](d-2-4-2-16-ChainColour.md)): the walks split the frame counter at the handler's increment and the pause byte's bit 0 at its loads (`ChainColour.splitC`), and the patterns at the control 6 hold the frame counter's low three bits (the entries `2048 + i` of `BufferRecords.Pat`). Walk (viii) then proves `Off` on a chain's third frame except where the control is 6 (after a coin taken in that frame); `roomOff₆` is asked on a chain's third frame only there, and on a chain's fourth frame and later.

Round 46 ([The end of a chain's third frame](d-2-4-2-17-ChainEnd.md)): walk (viii) ends in a class too (`LoopTime.walk8E`): with the control at 0 in a pattern of `L` (its ends' patterns join `L`), or with the control at 6, or with another routine. `roomLateU` and `roomReads` are asked only on the frames `U4`: the room's first frame, a chain's fourth frame and later ones, and the frame after a chain of four or more.

## Reproduce

```
.lake/build/bin/smbrta buffer-ctl-check FM2 1 d21snd:iv:scr:9000          # walk (iv)'s search, clamp only at the screen update's loop at 9,000: the profile (lines P)
.lake/build/bin/smbrta buffer-ctl-check FM2 1 d21snd:iv:scr:7500          # the same at 7,500 (walk (i): d21snd:i:scr:7500)
.lake/build/bin/smbrta buffer-ctl-check FM2 1 d21snd:iv:scr:8000:0:sfx    # with the sound effects' split (measured only)
.lake/build/bin/smbrta buffer-ctl-check FM2 100 d21real:PCS              # the real dots at the places PCS (program counters in hex, comma-separated, given by the user)
.lake/build/bin/smbrta buffer-ctl-check FM2 20 d21real:PCS:EventMusicQueue=XX   # the same with the event music's queue set to XX at each frame's start
.lake/build/bin/smbrta buffer-ctl-check FM2 1 d20walks:14                 # the checks of walks (i) and (iv), natively
.lake/build/bin/smbrta buffer-ctl-check FM2 1100 loopreal                 # the screen update's loop's back jumps on real frames, against 7,500
```
