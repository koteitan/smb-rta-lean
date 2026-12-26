[← Back](README.md) | [English](c-7-8-15-TakeZero.md) | [Japanese](c-7-8-15-TakeZero-ja.md)

# Before `t0`: a takeoff from the speed 0 ends slow or with the speed 0, and the two step fields only near the block's left column

Round 48 ([Before `t0`: the takeoff field only at the takeoffs from 112 and 144 px, the two step fields only on the vertical page 1](c-7-8-14-TakeRows.md)) left three fields of [Joining the bonus room](c-5-RoomJoin.md) that only `RoomRun.offTop_of_steps` uses: `fastTake`, `sideStep` and `topStep`. Round 49 asks each of them less:

* `fastTake` only when the stand before the takeoff ends with `|v| ≥ A`, and at the takeoff's end it asks only `SlowZ` (`SlowAt`, or the speed 0). The case of a stand that ends with the speed 0 is proved by a walk of the takeoff frame (`RoomRun.air_frameZ`).
* `sideStep` and `topStep` only on a frame that starts at most `16·top` (one frame at the top speed, 2.5 px) left of the block's left column, or right of it. A frame that starts further left ends left of the column by the bound on one frame's move (`RoomRun.move_top_of`).

No field is removed and none is added. Each of the three is narrower than before. One new ROM check, `Checks.fricZ` (`FrameModel.fricZeroCheck`), is added to the checks of the room.

## Words

* `vE(n)`: the vertical state at the end of the room's frame `n` (height `y`, state `st`: 0 standing, 1 in a jump, 2 falling). `fe(n)`: the machine at the end of frame `n`. `fm(n)`: the machine where frame `n + 1` begins.
* `v(M)`: the horizontal speed of the machine `M`, a signed byte. `s(M)`: the stored speed (`Player_XSpeedAbsolute`). `ab(n)`: the stored speed that frame `n + 1` reads at the player's routine.
* `A`: the air threshold. In the air `X_Physics` takes the caps of the speed from the stored speed: below `A` the caps are `±(A − 1)`, from `A` on they are larger. `top`: the top speed (`16·top` = 2.5 px a frame). `16·(A − 1)` = 1.5 px a frame.
* `SlowAt(M)`: `s(M) + 1 ≤ A ∧ |v(M)| + 1 ≤ A`.
* `SlowZ(M)`: `SlowAt(M) ∨ v(M) = 0` (new, `RoomJoin.SlowZ`).
* `jump(n + 1)`: frame `n + 1` reads a new press of A at the player's routine. `org(s)`: the jump's origin. `slowOf` = {112 px, 144 px}.
* `P(n)`: the position at the end of frame `n`. `blockP` = 64 px: the block's left column. `Low(s)`: neither in the air above the block's top nor standing at its height. `hi(n)`: the vertical page of `fm(n)` is 1. `y_F` = 176 px (the floor).
* `W = C + goalF + aboveF = C + 111`.

## The fields

Before (round 48):

```
(b) sideStep :  C ≤ n ∧ n + 1 < t0 ∧ n < W ∧ hi(n) ∧ hi(n + 1) ∧ y(vE n) ≤ y_F ∧ y(vE(n + 1)) ≤ y_F
                  ∧ Low(vE n) ∧ P(n) < blockP ∧ Low(vE(n + 1))                                        →  P(n + 1) < blockP
(c) topStep  :  C ≤ n ∧ n + 1 < t0 ∧ n < W ∧ hi(n) ∧ hi(n + 1) ∧ y(vE n) ≤ y_F ∧ y(vE(n + 1)) ≤ y_F
                  ∧ ¬Low(vE n) ∧ Low(vE(n + 1))                                                      →  P(n + 1) < blockP
(f) fastTake :  C ≤ n ∧ n + 1 < t0 ∧ n < W ∧ st(vE n) = 0 ∧ jump(n + 1) ∧ org(vE(n + 1)) ∉ {y_F, y_top}
                  ∧ org(vE(n + 1)) ∈ slowOf ∧ A ≤ ab(n)                                              →  SlowAt(fe(n + 1))
```

Now (round 49):

```
(b) sideStep :  … ∧ Low(vE n) ∧ P(n) < blockP ∧ blockP ≤ P(n) + 16·top ∧ Low(vE(n + 1))  →  P(n + 1) < blockP
(c) topStep  :  … ∧ ¬Low(vE n) ∧ blockP ≤ P(n) + 16·top ∧ Low(vE(n + 1))                  →  P(n + 1) < blockP
(f) fastTake :  … ∧ A ≤ ab(n) ∧ A ≤ |v(fe n)|                                              →  SlowZ(fe(n + 1))
```

Each field has one premise more, and `fastTake` has a weaker conclusion (`SlowAt` gives `SlowZ`). So each asks less than before.

## Why `SlowZ` and not `SlowAt`

At the end of a stand before `t0` the stored speed is `|v|`, or the speed is 0 (`RoomRun.absOr0`). A takeoff that reads `s ≥ A` comes from one of two stands:

* `s = |v| ≥ A`: the stand ends with `|v| ≥ A`. This is the case that `fastTake` still asks.
* `v = 0` with a stale `s ≥ A`: a side has stopped him (the collision routine sets `v` to 0 and leaves `s`). This case is now proved.

In the second case the takeoff frame goes as follows (the walks of `FrameModel.modelOK` and the new check):

* With Left or Right, `X_Physics` sets caps and an adder that are entries of the ROM's tables (the walk of `frameCaseOK`, with the stored speed free: `capsGood`), and `ImposeFriction` from `v = 0` with any such caps ends with `|v| ≤ A − 1` and stores `|v|` (the check `fricZeroCheck`). So the frame ends `SlowAt`.
* With neither Left nor Right, nothing up to the end of the move writes the speed or the stored speed (the walk of `caseOK`), and no step after it writes the stored speed (`InRoom.absAfter`). So the frame ends with `v = 0` and the stale `s ≥ A`: it does not end `SlowAt`.

So round 48's conclusion `SlowAt(fe(n + 1))` does not follow on such a takeoff with neither Left nor Right; by these walks it would be false there. No real run with such a takeoff is known: no measured takeoff from 112 px or 144 px reads `s ≥ A`. `SlowZ` is what the walks give, and it is enough: a frame in the air from `SlowZ` moves him at most `16·(A − 1)` to the right and ends `SlowZ` (`RoomRun.air_frameI`).

## What is proved

* `FrameModel.fricZeroCheck` (new ROM check, field `Checks.fricZ` of the room's checks): for every right cap and left cap of the ROM's tables, every fraction, adder, side and each value of the two low bits of the collision bits, `ImposeFriction` from `v = 0` ends with `|v| ≤ A − 1` and the stored speed `|v|`.
* `FrameModel.fric_zero`, `air_c4Z`, `air_pathAZ`, `air_pathBZ` (file `Theorems/TakeZero.lean`): from the player's routine in the air (or with a jump that starts) with `v = 0` and any stored speed, the frame comes to the end of its move with `|v| ≤ A − 1`, the move `16·v`, and the stored speed at most `A − 1` or `v = 0`.
* `RoomRun.air_frameZ`: a room frame before the entry in the air (or a takeoff) that starts with `v = 0` and is `CollideP` after its end of the move moves him at most `16·(A − 1)` right and at most `16·(A − 1) + 256` left, and ends `SlowZ`.
* `RoomRun.air_frameI` (from `SlowZ`: `air_frame` or `air_frameZ`), `slowZ_fm`, `slow_nextZ`, `slow_keepZ`: `SlowZ` stays through the jump.
* `RoomRun.slowJump_of` (statement unchanged):

```
t0 < W  ∧  C ≤ n  ∧  n + 1 < t0  ∧  st(vE n) = 1  ∧  org(vE n) ∉ {y_F, y_top}  ∧  org(vE n) ∈ slowOf   →   P(n + 1) ≤ P(n) + 16·(A − 1)
```

  Back to the takeoff `T` (`jump_back`). If `ab(T) < A`: `SlowAt` as before (`slow_take`, `slow_next`). If `ab(T) ≥ A`: by `absOr0` at `T`, either `v(fe T) = 0` (then `slow_nextZ`, the walk), or `s(fe T) = |v(fe T)|`, so `|v(fe T)| ≥ A` and the field `fastTake` gives `SlowZ`. Then `slow_keepZ` and `air_frameI`.
* `RoomRun.offTop_of_steps` (statement unchanged): (b) and (c) for a frame with `P(n) + 16·top < blockP` come from `move_top_of` (`P(n + 1) ≤ P(n) + 16·top`); for the others from the fields.
* No cycle: `move_top_of`, `absOr0`, `air_frame` and the walks use none of `sideStep`, `topStep`, `fastTake`, `slowJump_of`.

## Measured

`take-zero-check` (a native program, `Main.takeZeroCheck`): `fricZeroCheck` is true. The caps that `capsGood` allows are, to the right, 2.5, 1.5, 1 and 0.75 px a frame, and to the left 2.5, 1.5 and 1 px a frame; there are 6 adders. Over all cases `ImposeFriction` from the speed 0 ends with `|v|` at most 0.125 px a frame, below `A − 1` (1.5 px a frame).

`room-top-force R yC all rows` (measured only, `Main.roomTopForce`) builds the closure of the check `topRun` as `room-top-rows` does (page [c-7-8-14](c-7-8-14-TakeRows.md)), with one change: a jump from the heights of `all` is slow with any fall force, and a jump from the heights of `rows` is slow only when its fall force is one of `OffDrop.slowF` (the fall forces of the takeoffs below `A`). If such a variant held, the check `slowAbsR` (`slowAbsRow_spec`: a takeoff from a whole row with a fall force of `slowF` read a stored speed below `A`) would give the slow bound with no field. From each whole row from 112 px to 176 px the takeoffs below `A` have 2 fall forces and the takeoffs from `A` on have 1, which is not one of `slowF`.

| slow jumps | pairs | pairs against the bounds | largest bound | result |
|---|---|---|---|---|
| 112 px and 144 px with any fall force (`room-top-rows 7 16 7,9`) | 171,400 | 0 | 169 px | true |
| 112 px and 144 px only with a fall force of `slowF` | 171,400 | 446 | 216.5 px | false |
| 112 px with any fall force, 144 px only with a fall force of `slowF` | 171,400 | 68 | 189 px | false |
| 144 px with any fall force, 112 px only with a fall force of `slowF` | 171,400 | 378 | 216.5 px | false |

The bound must be at most `goalP` = 173 px. In the second row of the table the first pairs against the bounds are jumps from 112 px, in the third row jumps from 144 px; in both their fall force is not one of `slowF`. So at both heights the check needs the slow bound also for jumps whose fall force is not that of a takeoff below `A`, and the fall force cannot replace `fastTake` at either height.

## Real runs

All on the binary of the last Lean edit (md5 a82f7505), natively, through `leanman exec`, four at a time; each exits 0. FM2 is the movie, used only to measure.

* `take-zero-check`: as in "Measured" (`fricZeroCheck` true).
* `room-top-band`: `topRunB` true (447 s; the check is unchanged since round 48). The closure has 171,400 pairs; 0 above the top against the bounds; the largest bound is 169 px; 0 next frames off the vertical page 1; the landing's checks of `RoomLand` true.
* `room-top-rows 7 16 7,9`: the same closure, 0 pairs against `okC` and `floorOKP`.
* `room-early FM2 3000`: 1235 runs with `t0 < W`; 0 frames against `sideStep`, `topStep`, `floorLand`, `standLow` (before `C + 67`), `highLeft`, `slowJump` and `fastTake` (0 takeoffs from a stand away from the floor and the top that read `s ≥ A`).
* `room-wall-top FM2 3000 700`: 3000 runs; 127 stands before `t0` away from the floor and the top (at 0, 64, 80, 96, 112, 144 and 160 px), on all frames, not only before `W`. 99 takeoffs from them, 0 of them read `s ≥ A`; the largest signed speed `v` at the end of such a stand is 0.375 px a frame to the right (the program does not report `|v|` to the left). On the frames before `W`, 0 against `floorLand`, `standLow` (before `C + 67`), `highLeft`, `slowJump`, `fastTake` and `farNear`; 0 against `sideStep` and `topStep`.
* `room-high-search FM2 111 3 150`: 298 high stands, 260 before `W`, the first on `C + 98`, all at x below 16 px; 0 against `standLow` (before `C + 67`), `highLeft`, `floorLand` and `farNear`; 0 frames off the vertical page 1 before `W`.
* `room-off-stand`: `keepOK` true. `route-check FM2`: exit 0.

These programs count `sideStep`, `topStep` and `fastTake` in their round-48 or older forms, which ask more than the round-49 fields. So 0 against them gives 0 against the new fields. No measured takeoff meets the premise of the old `fastTake`, so none meets the premise of the new one.

## What remains (not proved)

* `fastTake`: a takeoff from 112 px or 144 px from a stand that ends with `|v| ≥ A`. No measured frame meets the premise. A proof needs the collision routine at such a stand (on the left wall or at the block's left side). The jump's fall force does not replace the field (see "Measured": the check `topRun` fails when the jumps from either height are slow only with a slow takeoff's fall force).
* `sideStep`, `topStep`: the frames that start at most 2.5 px left of the block's left column (and, for `topStep`, right of it). A walk of the collision routine that knows the block's cells is needed: the walks of `RoomCorner` cover only the frames on the floor and the rising frames of a jump from it.
* `standLow` before `C + 67`, `highLand`, `farNear`: unchanged.
