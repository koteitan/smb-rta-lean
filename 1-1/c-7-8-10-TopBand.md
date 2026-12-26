[← Back](README.md) | [English](c-7-8-10-TopBand.md) | [Japanese](c-7-8-10-TopBand-ja.md)

# Before `t0`: five facts of single frames in place of `topEnd`

From round 40 to round 41 the field `topEnd` of [Joining the bonus room](c-5-RoomJoin.md) said: at the end of frame `t0 − 1` he stands on the block's top, or his vertical bytes are a state of a jump from the block's top, above the top ([The state at `t0 − 1`](c-7-8-9-TopEnd.md)). `t0` is the first frame past the block's right end. Since round 42 `topEnd` is a theorem (`RoomRun.topEnd_of_steps`). In its place there are five fields, each about one frame or one state, and one new check of the ROM (`Checks.topRun`).

**Round 43** (item 1-1-c-7-8-11, [Before `t0`: the climb of the left wall, and six fields only on the room's first `goalF + aboveF` frames](c-7-8-11-WallClimb.md)): (d) `floorEnd` and (e) `standLow` are FALSE on real runs that climb the left wall (stands at 0 to 96 px on the wall, frames above the screen's top, in a run that then enters the side pipe). Since round 43 the five fields are asked only on the frames before `C + goalF + aboveF`; `offTop_of_steps`, `topEnd_of_steps` and `off_gap_of` take the premise `t0 < C + goalF + aboveF`, under which every frame that they ask is such a frame, and a later `t0` gives the entry's bound at once (`RoomRun.entry_ge`). (f) `slowJump` is a theorem (`RoomRun.slowJump_of`) from the one-frame field `fastTake`. The text below is that of round 42.

**Round 44** (item 1-1-c-7-8-12, [Before `t0`: a stand high on the left wall, and the floor's height from the check](c-7-8-12-HighStand.md)): (e) `standLow` is FALSE also on the frames before `C + goalF + aboveF` of real runs (a jump from the block's top at its left end comes down on the left wall's column and stands at 96 px on frame `C + 98`). Since round 44 (e) is asked only on the frames before `C + 67`, with the new one-state field `highLeft` (a higher stand is left of the block's left column), and the old form of (e) is the theorem `RoomRun.standLow_of` when `t0 < C + goalF + aboveF`. (d) `floorEnd` is the theorem `RoomRun.floorEnd_of`, from the weaker one-frame field `floorLand` (the floor stops a fall): the check `topRun` also asks `TopBand.floorOK` (no run in the air from the stands of (e) rises past the screen's top).

**Round 46** (item 1-1-c-7-8-13, [Before `t0`: the floor stops every fall, and the vertical page stays 1](c-7-8-13-FloorLand.md)): the field `floorLand` is gone. `TopBand.floor_of_runs` follows the vertical page in the induction, the closure of the check cuts the falls into the floor's row (they land), and the check asks `floorOKP` (the vertical page 1 after the routine, a fall at most into the floor's row) in place of `floorOK`, and `jumpPageOK`. `offTop_of_runs` asks that a frame that stays in the air does not fall into the floor's row. The check also asks that every landing of its runs is at 16 px or lower, and `floor_of_runs` gives that every stand up to its bound is so. The text below is that of round 42.

**Rounds 47 and 48** (item 1-1-c-7-8-14, [Before `t0`: the takeoff field only at the takeoffs from 112 and 144 px, the two step fields only on the vertical page 1](c-7-8-14-TakeRows.md)): (b) `sideStep` and (c) `topStep` are asked only on a frame that begins and ends with the vertical page 1 and at most at the floor's height (`offTop_of_steps` gives these premises from `floorHigh_of`). `inc` takes the set `So` of the jumps' origins that (f) bounds, and the check `topRun` takes `So` = {112, 144} px (`RoomJoin.slowOf`: one row above the top and one row below it). So the field `fastTake` behind (f) is asked only at the takeoffs from 112 px and 144 px. No field is removed.

**Round 49** (item 1-1-c-7-8-15, [Before `t0`: a takeoff from the speed 0 ends slow or with the speed 0, and the two step fields only near the block's left column](c-7-8-15-TakeZero.md)): (b) `sideStep` and (c) `topStep` are asked only on a frame that starts at most `16·top` (2.5 px) left of `PB` or right of it (`offTop_of_steps` gives the frames further left from `move_top_of`), and the field behind (f) asks `SlowZ` (`SlowAt`, or the speed 0) only when the stand before the takeoff ends with `|v| ≥ A`. The check `topRun` and `TopBand` are unchanged. No field is removed.

## Words

* `vE(n)`: the vertical state at the end of the room's frame `n`, read from the machine: the height `y`, the state `st` (0 standing, 1 in a jump, 2 falling), the jump's origin `origin` (the height of the stand it took off from) and the other vertical bytes. `P(n)`: the position at the end of frame `n`, in 1/256 px.
* `y_top`: the standing height on the block's top (128 px). `y_F`: the standing height on the floor (176 px). A smaller `y` is higher.
* *above*: `st ≠ 0 ∧ y < y_top` (in the air, higher than the block's top).
* *low*: neither above nor standing at the height `y_top` (`TopBand.Low`).
* `blockP`: the block's left column (64 px). `A`: the air threshold of the speed; `16·(A − 1)` is 1.5 px a frame, `16·top` 2.5 px a frame.

## The fields

Removed:

```
topEnd :  (st(vE(t0 − 1)) = 0  ∧  y(vE(t0 − 1)) = y_top)
        ∨  ∃ x ∈ arcStart(y_top),  ∃ j w,  x →ʲ w  ∧  vE(t0 − 1) = w.s  ∧  y(w.s) < y_top
```

Added (for every `n` with `C ≤ n`):

```
(b) sideStep  :  n + 1 < t0  ∧  low(vE n)  ∧  P(n) < blockP  ∧  low(vE(n + 1))  →  P(n + 1) < blockP
(c) topStep   :  n + 1 < t0  ∧  ¬low(vE n)  ∧  low(vE(n + 1))  →  P(n + 1) < blockP
(d) floorEnd  :  n < t0  →  y(vE n) ≤ y_F
(e) standLow  :  n < t0  ∧  st(vE n) = 0  →  y_top ≤ y(vE n) + 16
(f) slowJump  :  n + 1 < t0  ∧  st(vE n) = 1  ∧  origin(vE n) ≠ y_F  ∧  origin(vE n) ≠ y_top  →  P(n + 1) ≤ P(n) + 16·(A − 1)
```

In words:

* (b) the block's left side stops him below its top: a frame from a low state left of the block's left column to a low state ends left of it;
* (c) a frame that comes down to the top's height over the block lands on the top: a frame from a state above, or from a stand at `y_top`, to a low state ends left of the block's left column;
* (d) every frame before `t0` ends with the height's byte at most the floor's height: a fall at the floor's height lands, and he does not leave the screen's top (where the byte wraps);
* (e) every stand before `t0` is at most one row above the block's top's height (on the left wall he does not stand higher);
* (f) in a jump from a stand that is neither on the floor nor at the top's height (such a stand is on the left wall or at the block's left side, where a side stops him), each frame takes him at most 1.5 px to the right (below the air threshold).

These fields are not weaker than `topEnd`: they ask something of every frame before `t0`, and they do not follow from `topEnd`. Each of them is about one frame (b, c, f) or one state (d, e). `topEnd` was about one state, but its truth depended on every frame before it.

## What is proved

```
low_of_steps     :  (b)  ∧  (c)  ∧  P(C) ≤ P1 < blockP   →   ∀ n ∈ [C, t0),  low(vE n)  →  P(n) < blockP
offTop_of_steps  :  (b), (c), (d), (e), (f), the check topRun   →
                      ∃ T ∈ [C, t0),  st(vE T) = 0  ∧  y(vE T) = y_top  ∧  ∀ j ∈ (T, t0),  above(vE j)
topEnd_of_steps  :  the same  →  topEnd's statement                                    (with topEnd_of_offTop, round 40)
off_gap_of       :  t0 < E  ∧  t0 + aboveF ≤ E + 1                                      (now from topEnd_of_steps)
```

`P1` is the room's start position with its largest fraction (24 px and 255/256).

**The argument.** By (b) and (c), and by induction from the first frame, every low frame before `t0` is left of `blockP` (`TopBand.low_of_steps`). Look at frame `t0 − 1`. It is not low: low, it would be left of `blockP`, but it is less than one frame at the top speed left of the block's right end (`past`, `move_top`). If it stands at `y_top`, that stand is the stand `T`. Otherwise it is above. Go back to the last frame `T` before it that is not above. If `T` stands at `y_top`, it is the stand `T`. Otherwise `T` is low, so `P(T) < blockP`, and the frames from `T + 1` to `t0 − 1` are a run in the air above the top. Each of its frames takes him at most 1.5 px to the right in a jump from a stand away from the floor and the top (f), and at most 2.5 px otherwise (`move_top`). The check adds this up over every possible run and finds `blockP + D + 16·top ≤ goalP`, so `P(t0) < goalP`: against `past`. So `T` stands at `y_top` and every frame after it before `t0` is above: the condition of the old field `offTop`. `topEnd_of_offTop` (round 40) gives `topEnd` from it.

**The check** (`TopBand.airRunB`, in `Checks.topRun`). The runs in the air are followed on the vertical bytes alone. A run starts at one of these states (`TopBand.entries`):

* a state at first control (`N.vStart`);
* a takeoff from a stand on a whole row from one row above the top down to the floor (the rows of (e)), for every stored speed (`jumpOffR`);
* a fall off a stand on such a row: no vertical speed, a fall force of the room (`forcesR`), any fraction, A or not (`TopBand.walk`).

Then each frame is `vstepR` with A or not, kept while the height is at or above the floor's height (`TopBand.nextP`). Each state carries counters (`TopBand.Ctr`): `D`, how far right he can be from the last low frame (or from first control), adding `16·(A − 1)` for a frame that starts in a jump from a height other than the floor's and the top's and `16·top` for the others (`TopBand.inc`); and `f`, every frame above since a stand at `y_top`. The check builds a list of pairs (state, counters) that holds the entries and is closed under the next frame, and asks every pair above to have `f` or `blockP + D + 16·top ≤ goalP` (`TopBand.closeR`, `closeR_spec`: the steps that build the list are proved, so each pair is computed once). So the bound holds on every sequence, however long. The real frames follow such a sequence: a frame in the air is `vstepR` or lands (`InRoom.air`); a frame from a stand jumps (`InRoom.jump`) or keeps or falls off (`InRoom.stand`); a stand is on a whole row with no vertical speed and a fall force of the room (`stand_ok`, `vfd_ok`); two states of a fall that differ only in the jump force and the jump's origin go on in the same way (`fall_sim`); the field (d) keeps the heights at or above the floor's height; the field (e) keeps the stands at the rows of the entries.

The numbers fit (also in the check): `P1 < blockP` and `blockP + 16·top ≤ goalP`.

## Measured

`room-top-end FM2 300` (from `PLACE/git`): the movie's room and 3,600 own runs from the room's first control (the kinds of round 40), each up to the entry or 500 frames. `room-top-probe FM2 400` (new): 4,992 runs near the block's left column, small and big: the first fall with or without Right, a walk to the right for 0 to 36 frames, a jump with A held 1 to 24 frames, then Right or nothing, then a rhythm of jumps. `room-wall-climb FM2 3000` (new): 3,000 runs of jumps at the left wall (Left, or for half of the runs Right for up to 24 frames and then Left, after each takeoff), then a run to the right.

| | `room-top-end` | `room-top-probe` | `room-wall-climb` |
|---|---|---|---|
| runs | 3,601 | 4,992 | 3,000 |
| of them past the block's right end before the entry | 1,145 | 2,626 | 1,091 |
| `topEnd` false at `t0 − 1` | 0 | 0 | 0 |
| frames against (b), (c), (d), (e) or (f) | 0 | 0 | 0 |
| low frames before `t0` right of the block's left column | 0 | 0 | 0 |
| the largest x of a low frame before `t0` | 59 px | 57 px | |
| the stands on the left wall (x below 16 px, off the floor), by height (frames) | 144 px, 160 px (the first of each run: 8, 2) | | 112 px (69), 128 px (2), 144 px (8), 160 px (10); none higher |
| frames before `t0` off the vertical page 1 | | 0 | 0 |

The low frames over the block's columns (x from 52 px) in `room-top-probe`: 1,606 frames at 128 to 156 px, the apex of a jump just below the top (no side check meets the block between 128 and 136 px, and then the foot check pushes him back one pixel a frame). In the first form of (b) the bound of a stand away from the floor was the left wall (16 px): false on 43 frames of `room-top-end FM2 300`, which end standing at 144 or 160 px at the block's left side, x about 51 px (the foot check finds the block at the end of the move, and the side check pushes him back one pixel). Since then the bound of every low frame is the block's left column.

`room-top-band` (new): the check `topRunB` natively is true: 11,521 entries (10,256 different), a list of 178,126 pairs, 189 s on a loaded machine; the largest `blockP + D + 16·top` over the pairs above the top is 40,704 (`goalP` is 44,288). With the stands of every row (no field (e)) the check is false: 762,339 pairs, 1,536 of them against the bound (falls off a stand high on the wall), 862 s. In the private build `Proof/TopBand.lean` took 394 s on a loaded machine (it builds beside the other private files).

## What remains (not proved)

* The five fields. Each is about one frame or one state of the room. (b) and (c) need a walk of the room's frame that knows the block's cells; (d) the landing walk of `RoomLand` at the floor's height for any fall (not only at `landY`) and a bound on the height in the air; (f) the air speed of a jump from a stand stopped by a side (the caps of `X_Physics` below the threshold, as `slow_run` uses after `t0`).
* (e) is the weakest of the five. Round 43 found it false on runs that climb the left wall (item 1-1-c-7-8-11); since then it is asked only on the frames before `C + goalF + aboveF`. Round 42 said: it holds on every measured run, but the reason is the horizontal motion at the left wall (a stand on the wall needs him to come to it fast, and the side check stops him there), which no part of this proof follows. Without (e) the check fails: falls off a stand high on the left wall stay above the top too long at 2.5 px a frame (1,536 pairs against the bound, and 862 s natively, with every row).
* On real runs a frame can end standing at 144 or 160 px at the block's left side, x about 51 px (43 frames of `room-top-end FM2 300`). A jump from a stand at 144 px stays above the top for up to 49 frames; at 2.5 px a frame that would reach the block's right end from 51 px, so (f) is needed for it.

**Files.** `Theorems/TopBand.lean` (new: the check `airRunB` and its parts, `closeR_spec`, `airRun_spec`, `sem_run`, `offTop_of_runs`, `low_of_steps`; no game data). `Theorems/RoomJoin.lean` (the fields `sideStep`, `topStep`, `floorEnd`, `standLow`, `slowJump` in place of `topEnd`; `blockP`, `topRow`, `topRunB`, `topRunV`, `Checks.topRun`; `RoomRun.topRun_spec`, `walk_eq`, `offTop_of_steps`, `topEnd_of_steps`; `off_gap_of` from `topEnd_of_steps`). `Main.lean`: the generator of the private `Proof/TopBand.lean` (`genTopBand`, `room_top_band_check`), and the line `topRun` and its import in the generator of the private `Proof/RoomJoin.lean`; the commands `room-top-band`, `room-top-probe`, `room-wall-climb` (new, measured only); `room-top-end` counts the five fields.

**Reproduce.**
```
.lake/build/bin/smbrta room-top-band               # the check topRunB natively, the size of its list (about 3 min)
.lake/build/bin/smbrta room-top-end FM2 300        # topEnd and the five fields on real frames (about 15 min)
.lake/build/bin/smbrta room-top-probe FM2 400      # jumps near the block's left column (about 20 min)
.lake/build/bin/smbrta room-wall-climb FM2 3000    # jumps at the left wall (about 30 min)
```
