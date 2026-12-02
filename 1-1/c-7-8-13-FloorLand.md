[← Back](README.md) | [English](c-7-8-13-FloorLand.md) | [Japanese](c-7-8-13-FloorLand-ja.md)

# Before `t0`: the floor stops every fall, the vertical page stays 1, and the first high stand is a landing

Since round 44 ([Before `t0`: a stand high on the left wall, and the floor's height from the check](c-7-8-12-HighStand.md)) the old field (d) `floorEnd` of [Joining the bonus room](c-5-RoomJoin.md) has been a theorem (`RoomRun.floorEnd_of`), from a field of one frame, `floorLand`: a frame from the air at most at the floor's height that ends in the air falling ends at most at the floor's height. `t0` is the first frame past the block's right end, `C` the first control in the room, `W = C + goalF + aboveF = C + 111`.

This round removes `floorLand`, with no new field. `floorEnd_of` is now proved from the room's walks and checks on the ROM alone.

It also replaces the one-state field `highLeft` (round 44: a stand before `W` more than one row above the block's top is left of the block's left column) by a narrower field of one frame, `highLand`: only a landing from the air, at 16 px or lower. `standLow_of` needs only the first such high stand, and up to it the runs follow the check `topRun`, which now also bounds every landing of its runs at 16 px or lower.

`floorLand` is not a fact of one frame by itself: it needs the vertical page 1 at the start of the frame. Above the screen's top (the vertical page 0) the collision routine does nothing, so a fall goes on past the floor's height byte. So the proof follows the vertical page in the same induction as the height: every frame before `t0` ends with the vertical page 1 (`RoomRun.floorHigh_of`). With the page 1, a fall into the floor's row lands; this is a walk of the collision routine from the end of the move on each height of the floor's row (`RoomLand`), now checked on every height from the floor's height to `landY`.

## Words

* `vE(n)`: the vertical state at the end of the room's frame `n` (height `y`, state `st`: 0 standing, 1 in a jump, 2 falling). `hi(n)`: the vertical page at the start of frame `n + 1` is 1.
* `y_F` = 176 px (standing on the floor). A smaller `y` is higher. `landY` = 180 px: the floor's height and one frame of the largest fall speed. *The floor's row* (*the landing window*): the heights from `y_F` to `landY`.
* `falling(s)`: the vertical speed of `s` is not negative. `inWin(s)` := `falling(s) ∧ y_F ≤ y(s) ≤ landY`.
* `vstepR(s, a)`: the movement routine on the machine of the player's routine from the vertical state `s` with A `a`; `vRunR(s, a)` its machine after the routine, `page(vRunR(s, a))` its vertical page. `flat(y)`: a stand at `y`.
* `Q`: the end of the move (the first `PlayerSubs`) of a frame.
* `y_top` = 128 px (standing on the block's top). `blockP`: the block's left column (64 px). `W` = `C + 111`, `wallW` = 67.

## The fields

Removed:

```
(d') floorLand :  C ≤ n  ∧  n + 1 < t0  ∧  n + 1 < W  ∧  st(vE n) ≠ 0  ∧  y(vE n) ≤ y_F  ∧  st(vE(n + 1)) ≠ 0  ∧  falling(vE(n + 1))
                    →  y(vE(n + 1)) ≤ y_F
```

```
(e') highLeft  :  C ≤ n < t0  ∧  n < W  ∧  st(vE n) = 0  ∧  y(vE n) + 16 < y_top  →  P(n) < blockP
```

Added (one frame):

```
(e'') highLand :  C ≤ n  ∧  n + 1 < t0  ∧  n + 1 < W  ∧  st(vE n) ≠ 0  ∧  st(vE(n + 1)) = 0  ∧  16 ≤ y(vE(n + 1))  ∧  y(vE(n + 1)) + 16 < y_top
                    →  P(n + 1) < blockP
```

`highLeft` at frame `n + 1` gives `highLand`, so the new field is weaker. The fields `sideStep`, `topStep`, `standLow` (before `C + wallW`), `fastTake` and `farNear` are unchanged.

## What is proved

New facts of the room's frames (`RoomRun.InRoom`, from walks that exist; `Route.Run.roomStandH`, `roomHighR`, `roomJumpH`, `roomLandW`), for each frame `n + 1` before the entering frame:

```
standH  :  st = 0 at the start, no new press of A                            →  page at the end = page at the start
highR   :  in the air, page 1 at the start, vstepR rising                     →  page at the end = page(vRunR(vE n, a))
jumpH   :  a takeoff, page 1 at the start                                       →  page at the end = page(vRun(flat(y), A, stored speed))
landW   :  in the air, y_F ≤ y(vstepR) ≤ landY, not rising, at Q: page 1, page 0, x < landX   →  the frame ends landed (VertAir.land)
```

* `standH`: the walk of `RoomStand` from the player's routine standing keeps the bytes of `RoomStand.vRestS`, the vertical page among them (`FloorLand.stand_roomH`).
* `highR`: `RoomHigh.air_roomH`: the page at `Q` is that of `vRunR`, and rising from `Q` no step writes it. Falling, `InRoom.high` (round 24) already gives the same.
* `jumpH`: `RoomHigh.jump_roomH`, from any height (`InRoom.highJ` had it only on the floor's height).
* `landW`: as `InRoom.land`, on every height of the floor's row: `RoomLand.stand_at` with the checks `RoomLand.Checks` on each height, all in one check on the ROM, `FloorLand.winB` (the coordinates below `landX` = 248 px).

The theorems:

```
q_posG       :  t0 < W ∧ C ≤ n ∧ n + 1 < t0  →  at Q of frame n + 1:  page = 0  ∧  x < landX                       (RoomRun.q_posG)
land_win     :  t0 < W ∧ C ≤ n ∧ n + 1 < t0 ∧ st(vE n) ≠ 0 ∧ hi(n) ∧ page(vRunR(vE n, a)) = 1 ∧ inWin(vstepR(vE n, a))
                  →  st(vE(n + 1)) = 0                                                                     (RoomRun.land_win)
floorHigh_of :  t0 < W  →  ∀ n ∈ [C, t0),  y(vE n) ≤ y_F  ∧  hi(n)                                     (RoomRun.floorHigh_of)
floorRuns    :  t ≤ t0 < W  ∧  (every stand before t with a next frame before t is on a row of the check)
                  →  ∀ n ∈ [C, t),  y(vE n) ≤ y_F  ∧  hi(n)  ∧  (st(vE n) = 0 → 16 ≤ y(vE n))                 (RoomRun.floorRuns)
standLow_of  :  t0 < W  →  ∀ n ∈ [C, t0),  st(vE n) = 0  →  y_top ≤ y(vE n) + 16                     (RoomRun.standLow_of)
floorEnd_of  :  t0 < W  →  ∀ n ∈ [C, t0),  y(vE n) ≤ y_F                                                (RoomRun.floorEnd_of)
fall_page    :  st(s) = 2  →  page(vRun(s, a)) = page(vRun(s with another jump force and origin, a))      (OffStand.fall_page)
```

`q_posG`: frame `n + 1` ends left of the block's right end (`first`), its end of the move is at most one pixel right of its end, and one pixel right of the block's right end is left of `landX` (the new check `Checks.landG`: `goalP + 256 ≤ 256·landX`).

**The argument of `floorHigh_of`** (`TopBand.floor_of_runs`). By induction from first control, as in `offTop_of_runs`. The invariant at frame `n`: `y(vE n) ≤ y_F`, `hi(n)`, and in the air `vE(n)` is a pair of the check `topRun` up to `SimF`.

* First control: a state of `vStart`, an entry of the check; `hi(C)` from `StartAt.high`.
* From the air (`InRoom.air`: `vstepR` or its landing). Its page at the end is `page(vRunR)`: `InRoom.high` falling, `highR` rising. The check asks `page(vRunR) = 1` of every pair (`pgR`), and a fall gives the same page on states that differ only in the jump force and the origin (`fall_page`). If `vstepR` falls into the floor's row, the frame lands (`land_win`), so a frame that stays in the air is a next pair of the check, at most at `y_F`. A landing ends at the landing's height, at most `y_F`.
* From a stand: it stays or lands lower and keeps the page (`InRoom.stand`, `standH`); or it falls off (keeping the page) or takes off (`jumpH`; the check asks the page 1 after every takeoff from the rows of the stands, `jumpPageOK`), an entry of the check.

`floorHigh_of` is `floorRuns` with `t = t0`; the rows of its stands come from `standLow_of`.

**The argument of `standLow_of`.** Suppose a stand before `t0 < W` is more than one row above the block's top, and take the first one, on frame `n₀`. If `n₀ < C + wallW`, the field `standLow` excludes it. Otherwise every stand before `n₀` is on a row of the check (from 112 px down), so `floorRuns` with `t = n₀ + 1` applies: the stand at `n₀` is at 16 px or lower (the landings of the check's runs are, and a stand keeps its height). Frame `n₀` is not a stand that went on (it would keep the height, a higher stand before `n₀`) nor a takeoff (no takeoff stands): it is a landing from the air. So `highLand` gives `P(n₀) < blockP`, and with the top speed `P(t0) ≤ P(n₀) + 16·top·(t0 − n₀) < blockP + 16·top·43 ≤ goalP` (`move_top_sum`, `high_back`), against `past`.

**Why `highLand` is not proved.** On the room's map the blocks higher than one row above the block's top, left of the block's right end, are those of the left wall's column and those of the room's top row; a stand on the top row (at 0 px) would be right of the block's left column, so `highLeft` is not a fact of one state of the map. `highLand` leaves out 0 px. For the other heights the walk `RoomWall.check1X` (from the end of the move through the collision routine) could show that a fall does not land at the end-of-move coordinates from 60 px on (left of them the frame ends left of the block's left column anyway). But there the cells that the collision routine reads include the room's coins over the block's columns, and the walks of `RoomWall` take a cell's value from the map only where it is not a coin (`cellsOKW`): `RoomBlocks.Solid` says nothing of a coin's cell. A proof needs the fact that a coin's cell of the block buffers holds the coin or nothing (the erase of a coin writes nothing else), which no walk has yet.

**The check `topRun`** (`TopBand.airRunB`, computed natively in the private `Proof/TopBand.lean`). Since this round:

* the closure does not keep a fall into the floor's row (`TopBand.nextP` with `inWin`): such a frame lands;
* every pair asks `floorOKP`: it is at most at `y_F`, and each next frame (A or not) has the vertical page 1 after the routine, ends at most at `y_F` or falls into the floor's row, and its landing is at most at `y_F`;
* `jumpPageOK`: the takeoff from each row of the stands, for every stored speed, has the vertical page 1 after the routine;
* the landing of every next frame (the height's low four bits cleared) is at 16 px or lower (`floorOKP` with `yC` = 16).

Without the cut the closure has next frames that fall below `landY`: from a pair at 176 px in a jump state, falling, to 181 px (72 of them). No real frame comes from such a pair: at 176 px falling the frame lands. With the cut no next frame falls below `landY`.

`offTop_of_steps` uses the same closure: a frame in the air that stays in the air there is not a fall into the floor's row, by `land_win` with the page from `floorHigh_of`.

The walk of two machines of `OffStand.keepOK` (the movement routine in a fall, with another jump force and origin) now also asks that the vertical page is the same on both (`OffStand.sameK`): this gives `fall_page`. For this the walk takes the detours over the horizontal parts that keep the vertical page (`OffStand.detoursP`, the same as `OpenVert.detoursH`); with the old detours the page is unknown after them, and the check is false.

## Measured

`room-top-band` (the check natively, with this round's measurement):

| | round 45 (no cut) | round 46 (the cut) |
|---|---|---|
| pairs of the closure | 178,126 | 171,400 |
| next frames that fall below `y_F` | 22,324, at 177 to 181 px | 12,008, at 177 to 180 px |
| of them below `landY` (181 px) | 72, from pairs at 176 px in the state 1 | 0 |
| next frames off the vertical page 1 | 0 | 0 |
| takeoffs from the rows (7 to 11) off the vertical page 1 | 0 | 0 |
| the least height of a next frame | 29 px | 29 px |
| `topRunB` | true (367 s natively) | true (451 s natively, on a loaded machine) |

The landing's checks of `RoomLand` on each height of the floor's row (176 px to 180 px, x below 248 px): all true, about 0.9 s each natively; the room's walk with the watch, true.

The fields that this round removes or keeps were measured by the commands of the checks below, which count `floorLand` (now a theorem), `standLow`, `highLeft`, `fastTake` and `farNear` on the frames that they ask:

| command (binary of the last edit) | runs | with `t0 < W` | against `floorLand`, `standLow` (before `C + 67`), `highLeft`, `fastTake`, `farNear` |
|---|---|---|---|
| `room-early FM2 3000` | 3000 | 1235 | 0 |
| `room-top-end FM2 300` | 3601 | 8 | 0 |
| `room-wall-top FM2 3000 700` | 3000 | 0 | 0 |
| `room-top-probe FM2 400` | 4992 | 0 | 0 |
| `room-wall-climb FM2 3000 900` | 3000 | 0 | 0 |
| `room-high-search FM2 111 3 150` | 150 launches | (298 high stands, 260 before `W`, the first on `C + 98`, all at x 13 px) | 0 |

`highLeft` holds on these frames, so `highLand` (which it gives) does too. Every one of the 38 commands of the checks exits 0.

## What remains (not proved)

* `standLow` on the frames before `C + 67` (round 44): a lower bound on the frames to a stand higher than one row above the block's top. On the measured runs the first is on frame `C + 98`.
* `highLand` (new, one frame): see above. On the measured runs every high stand is on the left wall's column (round 44), so it holds there; the commands above count `highLeft`, which gives it.
* `farNear`, `fastTake`, `sideStep`, `topStep` (1-1-c-7-8), unchanged.

**Files.** `Theorems/FloorLand.lean` (new: `stand_frameH`, `stand_roomH`, `checksB`, `winB`, `win_spec`). `Theorems/TopBand.lean` (`inWin`, `nextP` cuts the falls into the floor's row, `floorOKP` in place of `floorOK` in `airRunB`, `rowsOf`, `jumpPageOK`; `floor_of_runs` with the vertical page, the stands at `yC` or lower, and no `hfloor`; `offTop_of_runs` asks no fall into the floor's row of a frame that stays in the air). `Theorems/RoomJoin.lean` (the fields `floorLand` and `highLeft` gone, `highLand` new; `InRoom.standH`, `highR`, `jumpH`, `landW`; `Checks.landG`; `pgR`, `pjR`; `topRunB`, `topRunV` with the page, the window and `yC`; `q_posG`, `land_win`, `rowF0`, `floorRuns`, `floorHigh_of`; `standLow_of` and `floorEnd_of` from them; `offTop_of_steps`). `Theorems/OffStand.lean` (`sameK` with the vertical page, `detoursP`, `fall_page`). `Theorems/Route.lean` (`Run.roomStandH`, `roomHighR`, `roomJumpH`, `roomLandW`; `Run.inRoom` takes the landing's checks of the floor's row). `Main.lean`: the private `Proof/RoomLand.lean` gets `room_land_win` (`winB`), the private `Proof/RoomJoin.lean` gets `landG`, the private `Proof/Route.lean` passes `FloorLand.win_spec room_land_win`; `room-top-band` prints this round's measurement. No game data.

**Reproduce.**
```
.lake/build/bin/smbrta room-top-band      # the check topRun natively, the closure with and without the cut, the page, the landing's checks (about 20 min)
```
