[← Back](README.md) | [English](c-7-8-14-TakeRows.md) | [Japanese](c-7-8-14-TakeRows-ja.md)

# Before `t0`: the takeoff field only at the takeoffs from 112 and 144 px, the two step fields only on the vertical page 1

Round 46 ([Before `t0`: the floor stops every fall, the vertical page stays 1, and the first high stand is a landing](c-7-8-13-FloorLand.md)) proved two facts of every frame before `t0`, when `t0 < W`: every stand is at most one row above the block's top (`RoomRun.standLow_of`), and every frame ends at most at the floor's height and starts with the vertical page 1 (`RoomRun.floorHigh_of`). `t0` is the first frame past the block's right end, `C` the first control in the room, `W = C + goalF + aboveF = C + 111`.

Three fields of [Joining the bonus room](c-5-RoomJoin.md) are used only in one proof, `RoomRun.offTop_of_steps`. Rounds 47 and 48 ask them less:

* `sideStep` and `topStep` only on a frame that begins and ends with the vertical page 1, at most at the floor's height (round 47). `floorHigh_of` gives these premises.
* `fastTake` only at a takeoff from 112 px or from 144 px (round 48). The check `topRun` needs the slow bound only for the jumps from these two heights, and it now takes only them as slow.

No field is removed. Each of the three is narrower than before.

## Words

* `vE(n)`: the vertical state at the end of the room's frame `n` (height `y`, state `st`: 0 standing, 1 in a jump, 2 falling). A smaller `y` is higher.
* `fm(n)`: the machine where frame `n + 1` begins (the end of frame `n`). `hi(n)`: the vertical page of `fm(n)` is 1.
* `y_F` = 176 px (standing on the floor). `y_top` = 128 px (standing on the block's top). One row is 16 px.
* `Low(s)`: neither in the air above `y_top` nor standing at `y_top`. `P(n)`: the position at the end of frame `n`. `blockP` = 64 px: the block's left column.
* `ab(n)`: the stored speed that frame `n + 1` reads at the player's routine. `A`: the air threshold (a stored speed from `A` on is a fast jump). `SlowAt(M)`: on the machine `M` the stored speed and `|v|` are below `A`.
* `jump(n + 1)`: frame `n + 1` reads a new press of A at the player's routine. `org(s)`: the jump's origin (the height of the takeoff).
* `slowOf = {y_top − 16, y_top + 16}` = {112 px, 144 px}: one row above the block's top and one row below it (`RoomJoin.slowOf`).

## The fields

Before (rounds 42 and 43):

```
(b) sideStep :  C ≤ n  ∧  n + 1 < t0  ∧  n < W  ∧  Low(vE n)  ∧  P(n) < blockP  ∧  Low(vE(n + 1))   →  P(n + 1) < blockP
(c) topStep  :  C ≤ n  ∧  n + 1 < t0  ∧  n < W  ∧  ¬Low(vE n)  ∧  Low(vE(n + 1))                     →  P(n + 1) < blockP
(f) fastTake :  C ≤ n  ∧  n + 1 < t0  ∧  n < W  ∧  st(vE n) = 0  ∧  jump(n + 1)  ∧  org(vE(n + 1)) ∉ {y_F, y_top}  ∧  A ≤ ab(n)
                  →  SlowAt(fm(n + 1))
```

Now: the same, with more premises (so each field asks less):

```
(b) sideStep :  … ∧  hi(n)  ∧  hi(n + 1)  ∧  y(vE n) ≤ y_F  ∧  y(vE(n + 1)) ≤ y_F  ∧  Low(vE n)  ∧  P(n) < blockP  ∧  Low(vE(n + 1))  →  P(n + 1) < blockP
(c) topStep  :  … ∧  hi(n)  ∧  hi(n + 1)  ∧  y(vE n) ≤ y_F  ∧  y(vE(n + 1)) ≤ y_F  ∧  ¬Low(vE n)  ∧  Low(vE(n + 1))                  →  P(n + 1) < blockP
(f) fastTake :  … ∧  org(vE(n + 1)) ∉ {y_F, y_top}  ∧  org(vE(n + 1)) ∈ slowOf  ∧  A ≤ ab(n)                                       →  SlowAt(fm(n + 1))
```

Why these premises:

* Above the screen's top (the vertical page 0) the collision routine does nothing, so no side stops him there. A proof of (b) or (c) by a walk of the collision routine needs the page 1. The new premises give it at both ends of the frame.
* The check `topRun` bounds a run in the air above the top by `16·(A − 1)` a frame in a slow jump and by `16·top` else. It holds when only the jumps from 112 px and 144 px are slow (measured below, then proved by the private check). So `fastTake`, which makes these jumps slow, is asked only at the takeoffs from these two heights. The takeoffs from 160 px are not asked any more.

In round 47 (not merged) `fastTake` had two other premises in place of `org(vE(n + 1)) ∈ slowOf`: the stand at most one row above the top and at most at the floor's height, `y_top ≤ y(vE n) + 16 ∧ y(vE n) ≤ y_F`. Round 48 drops them: the new premise asks less on real runs, where the origin of a takeoff is the stand's height.

## What is proved

* `TopBand.inc` takes the set `So` of the slow origins: `inc(s) = vS` when `st(s) = 1 ∧ org(s) ∉ {y_F, y_top} ∧ org(s) ∈ So`, and `vF` else. `TopBand.sem_run`, `offTop_of_runs` and `floor_of_runs` take `So`; in `sem_run` and `offTop_of_runs` the hypothesis (f) is now

```
hslow :  ∀ n,  C ≤ n  ∧  n + 1 < t0  ∧  st(vs n) = 1  ∧  org(vs n) ∉ {y_F, y_top}  ∧  org(vs n) ∈ So   →   P(n + 1) ≤ P(n) + vS
```

* `RoomJoin.topRunB` and `topRunV` (the check `topRun`) take `So = slowOf`. The private check `room_top_band_check` (`native_decide`) is true on the ROM: the private `Proof.TopBand` builds in 346 s (`leanman build -j 2`; with every origin slow, 572 s in the same round on a loaded machine).
* `RoomRun.slowJump_of` gives (f) only for the jumps from `slowOf`:

```
t0 < W  ∧  C ≤ n  ∧  n + 1 < t0  ∧  st(vE n) = 1  ∧  org(vE n) ∉ {y_F, y_top}  ∧  org(vE n) ∈ slowOf   →   P(n + 1) ≤ P(n) + 16·(A − 1)
```

  It goes back to the takeoff `T` (`jump_back`); the jump keeps its origin (`origin_keep`), so `org(vE(T + 1)) ∈ slowOf`, which `fastTake` asks. It takes no other hypothesis (round 47's `hrows` is gone).
* `RoomRun.offTop_of_steps` (unchanged statement) gives (b) and (c) the four new premises from `floorHigh_of` at `n` and `n + 1`, and passes `slowJump_of` to `offTop_of_runs`.
* No cycle: `floorHigh_of` and `standLow_of` use neither `slowJump_of`, nor `sideStep`, `topStep` or `fastTake`.

## Measured: the check `topRun` with other rows and fewer slow jumps

`room-top-rows R yC [rows]` builds the closure of the check `topRun` (`TopBand.airRunB` with `jumpPageOK`) with the stands' rows from `R` on (the check has 7, that is 112 px), the landing bound `yC` of `floorOKP` (the check has 16 px), and the slow jumps of (f) only from the origins on the given rows (round 48's check: rows 7 and 9, that is 112 and 144 px). It is a program, not a proof.

All runs natively, through `leanman exec`. "Largest bound" is the largest `blockP + D + 16·top` over the pairs above the top after a low frame (it must be at most `goalP` = 173 px). Row 6 is 96 px, row 7 is 112 px, row 9 is 144 px.

| `room-top-rows` | rows of the stands | `yC` | slow jumps (f) from | pairs of the closure | against `okC` | against `floorOKP` | largest bound | the variant |
|---|---|---|---|---|---|---|---|---|
| `7 16 none` | 7 to 11 | 16 | no origin | 171,400 | 1,256 | 0 | 219 px | false |
| `7 16 7` | 7 to 11 | 16 | 112 px | 171,400 | 158 | 0 | 189 px | false |
| `7 16 9,10` | 7 to 11 | 16 | 144, 160 px | 171,400 | 1,098 | 0 | 219 px | false |
| `7 16 7,9` | 7 to 11 | 16 | 112, 144 px | 171,400 | 0 | 0 | 169 px | true (373 s): the check of round 48 |
| `6 0` | 6 to 11 | 0 | every origin but 128 and 176 px | 235,061 | 0 | 0 | 165 px | true (516 s) |
| `6 0 7,9` | 6 to 11 | 0 | 112, 144 px | 235,061 | 1,584 | 0 | 229 px | false (507 s) |
| `6 0 6,7,9` | 6 to 11 | 0 | 96, 112, 144 px | 235,061 | 0 | 0 | 169 px | true (501 s) |
| `5 0` | 5 to 11 | 0 | every origin but 128 and 176 px | 306,358 | 0 | 1 (2 next frames off the vertical page 1, the least next height 0 px) | 171 px | false (628 s) |

In every run but the one from row 5, no next frame is off the vertical page 1; in every run no takeoff from the rows is off it. With the rows from 7 the least next height is 29 px; with the rows from 6 it is 13 px. A jump from row 5 (80 px) reaches the screen's top, so row 5 does not work.

**Not taken: `standLow` from 96 px.** With the stands from 96 px (rows from 6) the check holds only with `yC` = 0 and with the slow bound also for the jumps from 96 px (`6 0 6,7,9` true, `6 0 7,9` false). Then `standLow` (before `C + 67`) would ask only `96 ≤ y`, one row less. But `highLand` would have to ask the landings at 0 to 95 px in place of 16 to 111 px, and `fastTake` the takeoffs from 96 px too. Round 46 left the landings at 0 px out of `highLand` on purpose: the room's top row has stands at 0 px right of the block's left column, so such a landing is not excluded by the map ([FloorLand](c-7-8-13-FloorLand.md), "Why `highLand` is not proved"). This would replace a part of `highLand` by a bigger one, so `standLow`, `highLand` and the rows of the check stay as they were. (A Lean version of this step was written and `leanman check` of `RoomJoin.lean` passed with it; it is not kept.)

## Real runs

All on the binary of the last edit (md5 6833c479), natively, through `leanman exec`, four at a time; each exits 0. FM2 is the movie, used only to measure.

* `room-top-band`: `topRunB` true (the check of round 48, 402 s). The closure has 171,400 pairs; 0 above the top against the bounds; the largest bound is 169 px (159 px when every origin was slow); 0 next frames off the vertical page 1; the landing's checks of `RoomLand` true.
* `room-top-rows 7 16 7,9`: the same closure, 0 pairs against `okC` and `floorOKP` (387 s).
* `room-early FM2 3000`: 1235 runs with `t0 < W`; 0 frames against `sideStep`, `topStep`, `floorLand`, `standLow` (before `C + 67`), `highLeft`, `slowJump`, `fastTake` (no fast takeoff from a stand away from the floor and the top) and `farNear`.
* `room-wall-top FM2 3000 700`: 3000 runs; on the frames before `W`, 0 against `floorLand`, `standLow` (before `C + 67`), `highLeft`, `slowJump`, `fastTake` and `farNear`; 0 against `sideStep` and `topStep`.
* `room-high-search FM2 111 3 150`: 298 high stands, 260 before `W`, the first on `C + 98`, all at x below 16 px; 0 against `standLow` (before `C + 67`), `highLeft`, `floorLand` and `farNear`; 0 frames off the vertical page 1 before `W`.
* `room-off-stand`: `keepOK` true. `route-check FM2`: exit 0.

These programs count `fastTake` and `slowJump` in their old forms (every origin but the floor's and the top's), and `highLeft` in place of `highLand`. The old forms ask more, so 0 against them gives 0 against the new fields.

## What remains (not proved)

* `fastTake`: a takeoff from 112 px or 144 px that reads a stored speed from `A` on. No measured frame meets this premise. At the end of a stand the stored speed is `|v|`, or the speed is 0 (`absOr0`). In the first case he stands next to a side with `|v| ≥ A`; in the second the takeoff begins with the speed 0 and a stale stored speed. A proof needs a walk of the takeoff frame from the speed 0 with any stored speed. (By a reading of the code, not checked: the frame stores a new stored speed before a side stops him.) Round 49 ([c-7-8-15](c-7-8-15-TakeZero.md)) proves the second case by that walk and asks the first case only, with the conclusion `SlowZ`.
* `sideStep`, `topStep`: a walk of the collision routine on frames with the page 1 that knows the block's cells.
* `standLow` before `C + 67`, `highLand`, `farNear`: unchanged.
