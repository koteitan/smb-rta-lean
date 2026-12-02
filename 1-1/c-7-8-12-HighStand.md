[← Back](README.md) | [English](c-7-8-12-HighStand.md) | [Japanese](c-7-8-12-HighStand-ja.md)

# Before `t0`: a stand high on the left wall, and the floor's height from the check

**Round 46** (item 1-1-c-7-8-13, [Before `t0`: the floor stops every fall, and the vertical page stays 1](c-7-8-13-FloorLand.md)): the field `floorLand` of this page is gone, with no new field; `floorEnd_of` is proved from `floorHigh_of`. The field `highLeft` is replaced by the narrower one-frame field `highLand` (only a landing from the air at 16 px or lower). The text below is that of round 44.

Since round 43 ([Before `t0`: the climb of the left wall, and six fields only on the room's first `goalF + aboveF` frames](c-7-8-11-WallClimb.md)) the fields (d) `floorEnd` and (e) `standLow` of [Joining the bonus room](c-5-RoomJoin.md) were asked only on the frames before `W = C + goalF + aboveF = C + 111`. `t0` is the first frame past the block's right end, `C` the first control in the room.

**(e) `standLow` is FALSE on the frames before `W` of real runs.** A run can stand on the left wall's column higher than one row above the block's top before `C + 111`. The first one found stands at 96 px on frame `C + 98`. The way: stand on the block's top at its left end, jump to the left, and come down on the left wall's column while still above 112 px. No earlier measured command found it: `room-top-probe` never pressed Left after a stand on the block, and the first stand below 112 px of `room-wall-top` (round 43) is on frame `C + 120`.

So this round asks (e) only on the frames before `C + wallW` (`wallW` = 67), and adds a field of one state, `highLeft`: such a high stand is left of the block's left column. With the top speed, a run that stands there from `C + 67` on cannot pass the block's right end before `C + 111`. So when `t0 < W`, the old form of (e) holds on every frame before `t0`: it is now a theorem (`RoomRun.standLow_of`).

(d) `floorEnd` held on every measured frame before `W`: in this round's runs no frame up to `C + 121` is above the screen's top. It is a theorem now too (`RoomRun.floorEnd_of`). In its place there is a weaker field of one frame, `floorLand`: the floor stops a fall. The check `topRun` now also asks that no run in the air from the stands that (e) allows rises past the screen's top (`TopBand.floorOK`).

## Words

* `vE(n)`: the vertical state at the end of the room's frame `n` (height `y`, state `st`: 0 standing, 1 in a jump, 2 falling). `P(n)`: the position at the end of frame `n`, in 1/256 px.
* `y_top` = 128 px (standing on the block's top), `y_F` = 176 px (standing on the floor). A smaller `y` is higher. Above the screen's top the height's byte wraps and is more than `y_F`.
* `blockP`: the block's left column (64 px). `goalP`: the block's right end (173 px). `16·top` = 2.5 px, the top speed of one frame.
* `falling(s)`: the vertical speed of `s` is not negative.
* *a high stand*: `st = 0 ∧ y + 16 < y_top`, a stand more than one row above the block's top (on the screen: at 96 px or higher).
* `W` := `C + goalF + aboveF` = `C + 111`. `wallW` = 67.

## The fields

Removed:

```
(d)  floorEnd  :  C ≤ n < t0  ∧  n < W  →  y(vE n) ≤ y_F
```

Narrowed (the window `n < W` becomes `n < C + wallW`):

```
(e)  standLow  :  C ≤ n < t0  ∧  n < C + wallW  ∧  st(vE n) = 0  →  y_top ≤ y(vE n) + 16
```

Added (one state, one frame):

```
(e') highLeft  :  C ≤ n < t0  ∧  n < W  ∧  st(vE n) = 0  ∧  y(vE n) + 16 < y_top  →  P(n) < blockP
(d') floorLand :  C ≤ n  ∧  n + 1 < t0  ∧  n + 1 < W  ∧  st(vE n) ≠ 0  ∧  y(vE n) ≤ y_F  ∧  st(vE(n + 1)) ≠ 0  ∧  falling(vE(n + 1))
                    →  y(vE(n + 1)) ≤ y_F
```

`highLeft` and the narrowed `standLow` follow from the old `standLow` (with no high stand before `W` there is nothing for `highLeft` to ask). `floorLand` follows from `floorEnd` (its conclusion is `floorEnd` at `n + 1`). So the new fields are weaker than the old ones together. The old `standLow` is false; the new fields hold on every measured frame (below).

## What is proved

```
move_top_sum   :  C ≤ n  ∧  n + d ≤ t0  →  P(n + d) ≤ P(n) + 16·top·d                          (RoomRun.move_top_sum)
standLow_of    :  t0 < W  →  ∀ n ∈ [C, t0),  st(vE n) = 0  →  y_top ≤ y(vE n) + 16             (RoomRun.standLow_of)
floorEnd_of    :  t0 < W  →  ∀ n ∈ [C, t0),  y(vE n) ≤ y_F                                        (RoomRun.floorEnd_of)
floor_of_runs  :  the check with floorOK, floorLand, and the frames as in offTop_of_runs  →  every frame before t0 at most at y_F    (TopBand.floor_of_runs)
high_back      :  wallW < goalF + aboveF  ∧  blockP + 16·top·(goalF + aboveF − 1 − wallW) ≤ goalP       (NumFacts.high_back, a check)
```

`offTop_of_steps` (and so `topEnd_of_steps`, `off_gap_of`, `entry_ge`) now uses `standLow_of` and `floorEnd_of` in place of the two fields.

**The argument of `standLow_of`.** Take a stand on frame `n` before `t0 < W`. If `n < C + wallW`, the field `standLow` gives the bound. Otherwise, suppose it is a high stand. Then `highLeft` gives `P(n) < blockP`. Each frame moves him at most `16·top` to the right (`move_top_of`), so `P(t0) ≤ P(n) + 16·top·(t0 − n)`. Here `t0 − n ≤ goalF + aboveF − 1 − wallW` = 43 frames, and `high_back` gives `blockP + 16·top·43 ≤ goalP` (64 px + 43 · 2.5 px = 171.5 px ≤ 173 px). So `P(t0) < goalP`, against `past` (`goalP ≤ P(t0)`).

**The argument of `floorEnd_of`.** The check `topRun` follows the runs in the air from the stands on the rows that (e) allows (from 112 px to the floor), from the falls off them and from first control (`TopBand.airRunB`). Since this round it also asks `floorOK` of every pair of its closure: the pair is at most at `y_F`, and each next frame (A or not) ends at most at `y_F` or falls, and its landing's height (the height's low four bits cleared) is at most `y_F`. A frame that rises past the screen's top would end above `y_F` without falling, so `floorOK` says that no run of the check does it. By induction from first control (`TopBand.floor_of_runs`), as in `offTop_of_runs`: a frame in the air is a pair of the check up to `SimF`; the next frame in the air is at most at `y_F` by `floorOK`, or it falls, and then `floorLand` gives it; a landing ends at its landing's height (`InRoom.air`, `floorOK`); a stand stays or lands lower (`InRoom.stand`); a frame from a stand is a takeoff or a fall off it (`InRoom.jump`, `InRoom.stand`), an entry of the check, at most at `y_F`. With `t0 < W`, `standLow_of` gives the rows of the stands.

The check `topRun` is computed natively in the private `Proof/TopBand.lean` as before; `floorOK` adds one look at the two next frames of each pair. `room-top-band`: true, with no pair against `floorOK` (483 s natively on a loaded machine; round 42: about 190 s).

## Measured

The new command `room-high-search FM2 lim fam [maxL]` (measured only) takes *launches*: stands of a run from the room's first control up to `C + lim`, of a family `fam`, merged when the bytes that the movement reads are the same, in the order of their frames, the first `maxL`. The families: 1 the movie's stands; 2 the stands away from the floor of the families of `room-top-probe`; 3 the first fall (Right, with B or not, or nothing), a walk to the right on the floor, a jump (A held 1 to 32 frames, Right for 0 to 30 frames, then nothing or Right) up to the next stand away from the floor; 4 the first fall's stands on the left wall (nothing or Right for 0 to 20 frames, then Left). From each launch: Left with B for `w` frames on the ground (0 to 32), a new press of A held `hA` frames (1 to 32), in the air Left with B (from a stand on the left wall's column also Right for 0 to 20 frames first), up to the next stand; after a high stand one more jump (A held, Left with B) up to `C + lim + 10`.

The way that breaks the old (e), found first with the family 2 (after 50 of its 5,906 launches): a stand at the block's left side at 144 px on frame `C + 74` (x 51 px, speed 0), then a jump with Left: a stand on the left wall's column at 96 px and at 80 px on frame `C + 110`. With the family 3 the earliest is a stand on the block's top at its left end:

* the first fall with Right and B to the floor (frame `C + 34`), Right and B for 2 more frames, a jump with A held 10 frames, Right and B for 12 frames and then B alone, to a stand on the block's top at its left end on frame `C + 54` (x 52 px, speed 0.25 px a frame);
* then A held 30 frames with Left and B: a stand on the left wall's column at 96 px on frame `C + 98` (x 13 px).

| `room-high-search` (binary of the last edit) | launches | high stands | of them before `W` | the earliest (frame: heights) | against the new fields |
|---|---|---|---|---|---|
| `FM2 111 3 150` | 150 | 298 | 260 | `C + 98`: 96 px; `C + 102`: 64, 80, 96 px | 0 |
| `FM2 111 1` (the movie's stands) | 7 | 4 | 0 | `C + 119`: 80 px (from the movie's stand on the block's top at `C + 52`, moving right) | 0 |
| `FM2 111 4` (the first fall's stands on the left wall) | 1 | 0 | 0 | none | 0 |

In these runs every high stand is left of 16 px, on the left wall's column (the printed ones are all at x 13 px), no frame is off the vertical page 1 up to `C + 121` (one more jump after each high stand), and no frame from 8 px to 11.5 px ends left of 8 px. The high stands of `FM2 111 3 150` by frame: `C + 98` 1, `C + 99` 5, `C + 100` 3, `C + 101` 1, `C + 102` 3, `C + 103` 19. Against the old (e) on the frames before `W`: 260 frames.

On the commands of earlier rounds, which count the new fields on the frames that they ask since this round (`topBandCount` with `wallW`), every count against `standLow`, `highLeft` and `floorLand` is 0:

| command | runs | with `t0 < W` | against the new fields |
|---|---|---|---|
| `room-early FM2 3000` | 3000 | 1235 | 0 |
| `room-top-end FM2 300` | 3601 | 8 | 0 |
| `room-wall-top FM2 3000 700` | 3000 | 0 | 0 (against the old (e) without a window: 99 frames, all after `W`) |
| `room-top-probe FM2 400` | 4992 | 0 | 0 |
| `room-wall-climb FM2 3000 900` | 3000 | 0 | 0 |

The check `topRun` with `floorOK`, natively (`room-top-band`): true; 11,521 entries (10,256 different), a closure of 178,126 pairs, none against `floorOK`; the least height of a next frame of a pair is 29 px, so no run of the check rises past the screen's top.

## What remains (not proved)

* `standLow` on the frames before `C + 67` and `highLeft` on the frames before `C + 111`. Both are about one state and hold on every measured frame. `highLeft` is a fact of the room's map and the collision routine on the frames before `W`: on the room's map no block is higher than one row above the block's top left of the block's right end but the left wall's column and the top row over the block, and the top row can be stood on only from above the screen's top. `standLow` before `C + 67` holds by a margin of 31 frames on the measured runs (the first high stand is at `C + 98`). A proof would need the horizontal motion of the jumps to the left wall.
* `floorLand`: the floor stops a fall. It is a fact of the collision routine on the floor's row at every horizontal position before `t0`; `InRoom.land` has it only at the height `landY` of the first fall's landing.
* The other fields of 1-1-c-7-8 (`sideStep`, `topStep`, `fastTake` on the frames before `W`, and `farNear`) are unchanged.

**Files.** `Theorems/RoomJoin.lean` (the field `floorEnd` gone; `floorLand` and `highLeft` new; `standLow` asked before `C + wallW`; `Nums.wallW`, `NumFacts.high_back`; new theorems `move_top_sum`, `standLow_of`, `floorEnd_of`; `offTop_of_steps` uses them). `Theorems/TopBand.lean` (`floorOK`, asked by `airRunB`; `airRun_spec` gives it; new theorem `floor_of_runs`). `Main.lean`: in the generator of the private `Proof/RoomJoin.lean` the number `wallW := 67` and the check `high_back`; the command `room-high-search` (new, measured only); `topBandCount` counts the new fields when given `wallW` (the commands `room-top-end`, `room-top-probe`, `room-wall-climb`, `room-wall-top`, `room-early` pass it); `room-top-band` counts the pairs against `floorOK`. No game data.

**Reproduce.**
```
.lake/build/bin/smbrta room-high-search FM2 111 3 150     # stands on the block's top at its left end, then jumps to the left wall (about 8 min on a quieter machine, 65 min on a loaded one)
.lake/build/bin/smbrta room-high-search FM2 111 1         # the movie's stands (about 4 min)
.lake/build/bin/smbrta room-high-search FM2 111 4         # the first fall's stands on the left wall (about 1 min)
.lake/build/bin/smbrta room-top-band                      # the check topRun natively, with floorOK (8 to 15 min)
```
