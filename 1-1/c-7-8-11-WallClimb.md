[← Back](README.md) | [English](c-7-8-11-WallClimb.md) | [Japanese](c-7-8-11-WallClimb-ja.md)

# Before `t0`: the climb of the left wall, and six fields only on the room's first `goalF + aboveF` frames

Since round 42 the field `topEnd` of [Joining the bonus room](c-5-RoomJoin.md) is a theorem (`RoomRun.topEnd_of_steps`, [Before `t0`: five facts of single frames in place of `topEnd`](c-7-8-10-TopBand.md)). It came from five fields: (b) `sideStep`, (c) `topStep`, (d) `floorEnd`, (e) `standLow` and (f) `slowJump`. `t0` is the first frame past the block's right end, `C` the first control in the room, `E` the entering frame.

**Three fields were false on real runs.** In round 43 a new measurement (`room-wall-top`) climbs the left wall: he stands on the side of the wall for one frame, jumps on the next frame, and stands higher on the wall after the jump. One of its runs stands at 64 px and at 0 px, goes above the screen's top, and then enters the side pipe:

* (e) `standLow` (every stand before `t0` is at most one row above the block's top's height, so at 112 px or lower on the screen) is false: stands at 0, 64, 80 and 96 px.
* (d) `floorEnd` (every frame before `t0` ends with the height's byte at most the floor's, 176) is false: above the screen's top the vertical page is not 1, and the height's byte is above 176.
* `farNear` ([The position stays at 8 px or more](c-7-1-3-RoomFar.md): a frame that starts between 8 px and 11.5 px ends at 8 px or more) is false: above the screen's top the collision routine does not push him out of the left wall. In run 2877 the frame `C + 159` starts at 8.2 px and ends at 7.4 px.

The other three of the five fields, and `topEnd` itself, held on every measured frame.

**The window.** Since round 43 the five fields and `farNear` are asked only on the frames `n < C + goalF + aboveF` (`goalF + aboveF` = 98 + 13 = 111 frames from first control). Write `W = C + goalF + aboveF`. The theorems that use the fields take `t0 < W`: then every frame before `t0` is before `W`, so every frame that they ask is in the window. `entry_ge` (the entry comes at least 111 frames after first control) splits on `t0`. If `t0 ≥ W`, the entry is not before `t0` (`t0_le_E`), and that is the bound. If `t0 < W`, the old proof runs with the fields.

The premise `n < W` is a condition on the frame `n` (its number from first control). It is not a condition on the run: each field still asks every run, on its first 111 frames. It is not the negation of the conclusion that the fields serve (`entry_ge`: `W ≤ E`; `off_gap_of`: `t0 + aboveF ≤ E + 1`). And (f) is now a theorem, from a field of one frame, `fastTake`.

## Words

* `vE(n)`: the vertical state at the end of the room's frame `n` (height `y`, state `st`: 0 standing, 1 in a jump, 2 falling; the jump's origin `origin`). `P(n)`: the position at the end of frame `n`, in 1/256 px.
* `y_top` = 128 px (standing on the block's top), `y_F` = 176 px (standing on the floor). `A`: the air threshold of the speed; `16·(A − 1)` is 1.5 px a frame.
* `low(s)` :⟺ `¬(st ≠ 0 ∧ y < y_top) ∧ ¬(st = 0 ∧ y = y_top)`. `blockP`: the block's left column.
* `SlowAt(M)`: on the machine `M` the stored speed and `|v|` are at most `A − 1`.
* `W` := `C + goalF + aboveF` = `C + 111`.
* `s(n)`: the stored speed that frame `n + 1` reads at its player's routine.

## The fields

Removed:

```
(f) slowJump  :  n + 1 < t0  ∧  st(vE n) = 1  ∧  origin(vE n) ∉ {y_F, y_top}  →  P(n + 1) ≤ P(n) + 16·(A − 1)
```

Added:

```
(f') fastTake :  n + 1 < t0  ∧  n < W  ∧  st(vE n) = 0  ∧  frame n + 1 takes off  ∧  origin(vE(n + 1)) ∉ {y_F, y_top}  ∧  A ≤ s(n)
                   →  SlowAt(the machine at the end of frame n + 1)
```

Narrowed (each asked only on the frames `n < W`; the rest unchanged):

```
(b) sideStep  :  n + 1 < t0  ∧  n < W  ∧  low(vE n)  ∧  P(n) < blockP  ∧  low(vE(n + 1))  →  P(n + 1) < blockP
(c) topStep   :  n + 1 < t0  ∧  n < W  ∧  ¬low(vE n)  ∧  low(vE(n + 1))  →  P(n + 1) < blockP
(d) floorEnd  :  n < t0  ∧  n < W  →  y(vE n) ≤ y_F
(e) standLow  :  n < t0  ∧  n < W  ∧  st(vE n) = 0  →  y_top ≤ y(vE n) + 16
    farNear   :  n + 1 < t0  ∧  n < W  ∧  2048 ≤ P_start(n) < 2048 + 16·top + 256  →  2048 ≤ P_end(n)
```

(`P_start(n)`, `P_end(n)`: the position at the start and at the end of frame `n`.)

`fastTake` is about one frame: a takeoff that reads a stored speed at or above the threshold, from a stand away from the floor and the top (on the left wall or at the block's left side, where a side has stopped him), ends below the threshold. `slowJump` was about every later frame of such a jump. `fastTake` is not weaker than `slowJump`: it asks that the takeoff frame ends below the threshold, which `slowJump` did not ask. It asks nothing of a takeoff below the threshold and nothing of the later frames of a jump, which `slowJump` asked; from the end of the takeoff frame on, the theorems give the rest.

The window asks more than a premise on the run would (for example `t0 < W`): a run with a late `t0` is still asked the fields on its first 111 frames.

## What is proved

```
slowJump_of  :  fastTake  ∧  t0 < W  →  (f) slowJump                                    (RoomRun.slowJump_of)
far_inD      :  farNear  ∧  t0 < W  ∧  C + d < t0  →  2048 ≤ P_start(C + d)  ∧  hs(C + d) ∈ D        (RoomRun.far_inD)
entry_ge     :  C + goalF + aboveF ≤ E                                                 (RoomRun.entry_ge, with no premise)
  if t0 ≥ W:  W ≤ t0 ≤ E                                                               (t0_le_E)
  if t0 < W:  toCore (off_gap_of, topEnd_of_steps, offTop_of_steps with the five fields)
```

**The argument of `slowJump_of`.** Take a frame `n + 1` that starts in a jump whose origin is neither `y_F` nor `y_top`. Back from `n` to the takeoff (`jump_back`): a stand at `T`, a jump in the input of frame `T + 1`, and the jump state from `T + 1` to `n`. The jump keeps its origin (`origin_keep`, with `OffStand.air_keep`), so the takeoff's origin is that of `vE n`. If the takeoff reads a stored speed below `A`, the stand's end is `SlowAt` (`slow_take`: the stored speed is that of the stand's end, and there it is `|v|` or the speed is 0, `absOr0`), and so is the takeoff's end (`slow_next`, from `air_frame` of round 37). Otherwise `fastTake` says so (`T < n + 1 < t0 < W`, so `T < W`). In the air `SlowAt` stays from frame to frame (`slow_keep`), and from `SlowAt` a frame in the air moves at most `16·(A − 1)` to the right (`air_frame`; the position is at least 8 px, `far_of`).

**`entry_ge` by cases.** Before round 43 `entry_ge` was `toCore`'s, and `toCore` needed `off_gap_of` for every run. Now `entry_ge` splits on `t0 < W`. If `t0 ≥ W`, the entry is not before `t0` (`t0_le_E`), and that is the bound. If `t0 < W`, `toCore` takes this as a premise and passes it to `off_gap_of`, `topEnd_of_steps`, `offTop_of_steps` and to `far_inD` and the theorems after it (`far_of`, `inD_of`, `move_top_of`, `t0_far`, `absOr0`, …: 62 theorems of `RoomRun` in all). Each of them asks a field only on a frame before `t0`, so before `W`. The signature of `entry_ge` is unchanged.

## The climb, measured

`room-wall-top FM2 n len [trace]` (new, measured only), from `PLACE/git`. Each run starts at the room's first control of the movie. Two runs in three: Right (with B or not) and jumps until he stands on the block's top; then Left for `w` frames (0 to 40), a jump with A held `hA` frames (1 to 32) and Left (with B or not), Left until the first stand. One run in three: Left from first control until the first stand. Then, from each stand away from the floor, up to `J` jumps (0 to 12): A on the frame after the stand, held while he rises for up to `hB` frames (4 to 33), Left, or Right for `kR` frames (0 to 19) and then Left. Then Right with B and a rhythm of jumps to the side pipe. A quarter of the runs are with a big player.

| `room-wall-top FM2 3000 700` (round 43) | count |
|---|---|
| runs | 3000 |
| runs that stand on the block's top | 2000 |
| runs past `t0` | 2574 |
| runs that enter the side pipe | 72 |
| runs with `t0 < W` | 0 |
| stands before `t0` off the floor and the top | 127 (by height: 0 px 69, 64 px 13, 80 px 7, 96 px 10, 112 px 11, 144 px 10, 160 px 7) |
| of them below 112 px (against (e) without the window) | 99, in 30 runs; 1 of these runs enters (run 2877) |
| frames before `t0` off the vertical page 1 (against (d) without the window) | 2329, in 5 runs |
| frames from near the left end to left of 8 px (against `farNear` without the window) | 5 |
| takeoffs from stands off the floor and the top | 99; reading a stored speed at or above `A`: 0; not ending `SlowAt`: 0 |
| later frames of these jumps | 5181; not starting `SlowAt`: 0; the largest move 1.5 px (= `16·(A − 1)`) |
| (b) `sideStep`, (c) `topStep`, `topEnd` against | 0, 0, 0 |
| against the six fields on the frames before `W` | 0 |

The run that enters with high stands is run 2877, with a small player. It stands on the left wall at 64 px (frame `C + 122`, x 13 px) and at 0 px (`C + 161`, x 5 px). From `C + 147` on it has 408 frames off the vertical page 1. Its frame `C + 159` starts at 8.2 px (P = 2096) and ends at 7.4 px (P = 1904), against the old `farNear`. It passes the block's right end at `C + 644` and enters at `C + 658`.

On runs near the movie's (`room-early FM2 3000`, new: the movie's inputs with 1 to 6 changes in the first 110 frames) and on the commands of earlier rounds, on the frames before `W` of every run:

| command | runs | past `t0` | with `t0 < W` | that enter | against the six fields before `W` | takeoffs before `W` from a stand off the floor and the top at or above `A` |
|---|---|---|---|---|---|---|
| `room-early FM2 3000` (new) | 3000 | 2548 | 1235 | 1701 | 0 | 0 |
| `room-top-end FM2 300` | 3601 | 1145 | 8 | 228 | 0 | 0 |
| `room-top-probe FM2 400` | 4992 | 2626 | 0 | not counted | 0 | 0 |
| `room-wall-climb FM2 3000 900` | 3000 | 1091 | 0 | 100 | 0 | 0 |

In `room-early` 1218 of the 1235 runs with `t0 < W` enter. Before `W` they have 5 stands off the floor and the top, none below 112 px.

The climb is slow. In `room-wall-top` the first frame against (d) or (e) without the window is `C + 120`, and the first against `farNear` without the window is `C + 157`; the window ends at `C + 111`. The earliest `t0` of a run with a frame against (d) or (e) without the window is `C + 257`. On the frames that the narrowed fields ask (before `W`) no measured frame is against them.

The required checks of part c (`room-top-end FM2 300`, `room-top-probe FM2 400`, `room-wall-climb FM2 3000 900`, and the others) count the fields and `farNear` on the frames before `W` of every run since round 43; each of them exits 0.

**Round 44** (item 1-1-c-7-8-12, [Before `t0`: a stand high on the left wall, and the floor's height from the check](c-7-8-12-HighStand.md)): the window is not enough for (e) `standLow`. A run that stands on the block's top at its left end (from `C + 54`) and jumps to the left comes down on the left wall's column above 112 px: the first such stand is at 96 px on frame `C + 98`, before `W`. The commands above did not try this way. Since round 44 (e) is asked only on the frames before `C + 67`, with the new one-state field `highLeft`, and (d) `floorEnd` is a theorem from the new one-frame field `floorLand`. The text below is that of round 43.

**Rounds 47 and 48** (item 1-1-c-7-8-14, [Before `t0`: the takeoff field only at the takeoffs from 112 and 144 px, the two step fields only on the vertical page 1](c-7-8-14-TakeRows.md)): `fastTake` is asked only at a takeoff whose origin is 112 px or 144 px (`org(vE(n + 1)) ∈ slowOf`): the check `topRun` takes only the jumps from these heights as slow, and `slowJump_of` is asked only for them. The text below is that of round 43.

**Round 49** (item 1-1-c-7-8-15, [Before `t0`: a takeoff from the speed 0 ends slow or with the speed 0, and the two step fields only near the block's left column](c-7-8-15-TakeZero.md)): `fastTake` is asked only when the stand before the takeoff ends with `|v| ≥ A`, and it asks `SlowZ(fe(n + 1))` (`SlowAt`, or the speed 0) in place of `SlowAt`. A stand that ends with the speed 0 and a stale `s ≥ A` is proved by a walk of the takeoff frame (`RoomRun.air_frameZ`, the new ROM check `fricZeroCheck`). By the same walks, with neither Left nor Right such a takeoff ends with `v = 0` and the stale `s ≥ A`, so the old conclusion `SlowAt` would be false there; no real run with such a takeoff is known. The text below is that of round 43.

## What remains (not proved)

* Six fields, each asked only on the frames before `W`: `sideStep`, `topStep`, `floorEnd`, `standLow`, `fastTake`, `farNear`.
* `floorEnd`, `standLow` and `farNear` hold on every measured frame before `W`. The reason is time: a stand higher on the wall needs a jump from an earlier stand on the wall, and he gets above the screen's top only from such a stand. No part of this proof follows that; it is measured only.
* `fastTake` has no measured frame in its premise: on every measured takeoff from a stand away from the floor and the top, the stored speed read was below the threshold (`room-wall-top`: 99 takeoffs from such stands, none at or above the threshold; `room-early`, `room-top-end`, `room-top-probe`, `room-wall-climb`: no takeoff from such a stand at or above the threshold before `W`). A proof would need the stored speed at such stands, which a side has stopped, and the caps of the movement routine at or above the threshold; neither is proved here.
* Without the premise `n < W`, (d), (e) and `farNear` are false. The route does not need them then.

**Files.** `Theorems/RoomJoin.lean`: the fields `sideStep`, `topStep`, `floorEnd`, `standLow`, `farNear` with the premise `n < C + goalF + aboveF`; `fastTake` in place of `slowJump`; new theorems `origin_keep`, `slow_take`, `slow_next`, `slow_keep`, `slowJump_of`; `far_inD`, the theorems after it, `offTop_of_steps`, `topEnd_of_steps`, `off_gap_of` and `toCore` take `t0 < C + goalF + aboveF`; `entry_ge` by cases. `Theorems/RoomWall.lean` (`not_follow_of`) and `Theorems/RoomLanding.lean` (`no_stand_before_land`, `before_land_mem`, `before_land_step`), which the route does not use, take the same premise. `Theorems/TopBand.lean`: its header only. `Main.lean`: the commands `room-wall-top` and `room-early` (new, measured only), `fastTakeCount` and `farNearCount`; `topBandCount` takes the window; `room-top-end`, `room-top-probe` and `room-wall-climb` count the fields and `farNear` on the frames before `W` of every run. No new ROM check; no game data.

**Reproduce.**
```
.lake/build/bin/smbrta room-wall-top FM2 3000 700        # the climb of the left wall (about 22 min)
.lake/build/bin/smbrta room-wall-top FM2 2878 700 2877   # the same up to run 2877, with every frame of run 2877 printed
.lake/build/bin/smbrta room-early FM2 3000               # runs near the movie's (about 18 min)
```
