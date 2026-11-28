[← Back](README.md) | [English](c-7-8-8-RoomQuiet.md) | [Japanese](c-7-8-8-RoomQuiet-ja.md)

# The clamp at the screen's edge on a slow jump after `t0`

In round 38 the field `offClamp` of [Joining the bonus room](c-5-RoomJoin.md) said: from `t0 + 1` to the entering frame `E`, on a frame that starts in a slow jump from the block's top, the clamp at the screen's edge chooses nothing at the end of the move (`PlayerSubs`). [The position after the end of the move in the room](c-7-8-7-RoomPush.md) needs it to bound what the rest of such a frame does to the position.

Since round 39 `offClamp` is gone, and no field takes its place. On those frames his position is bounded from both sides, and with the room's edges the clamp chooses nothing in that window.

## What is proved

`Q` is a frame's end of the move, `P` the position in 1/256 px, `A` the air threshold of the speed, `goalP` the block's right end, `aboveS` the number of frames of a slow jump from the block's top to the floor. `selM(Q)` is the clamp's choice (`ClampSide.selM`, part e): it reads his pixel and page and the pixels and pages of the screen's two edges.

**1. The clamp's choice with the room's edges.** `selR(pg, x)` is the clamp's choice for the page `pg` and the pixel `x` with the edges of the room's reference machine (the machine of the room's walks, `RoomJoin.edgesRef`). The room does not scroll: the left edge is at 0 px and the right edge at 255 px, both on page 0. The program lists the pairs: `selR(pg, x) = none` exactly for page 0 and `1 ≤ x ≤ 239` (239 pairs). At 0 px, from 240 px, and on every other page the clamp chooses an edge. The proof does not use this list; it uses only the window below.

**2. The walk knows the edges.** The walk of the room's whole frame from the end of the move (`RoomPush.checkP`) already split its state by his page and pixel at the routine of the offscreen bits, and needed the edges known there. Since round 39 it also needs the known edges to be the room's (`RoomPush.edgesR`; a state with other edges fails the walk). From `Q` to that routine no step writes the position or the edges. So:

```
push_frame :  (the frame's conditions of round 38)  →
                (Q comes at most once)
              ∧ ∀ j,  pc(trace j) = PlayerSubs  ∧  (selM(trace j) = none  ∨  selR(pg(trace j), x(trace j)) = none)  →  CollideM(trace j, F)
```

The new case is the piece `[9]` (the clamp chooses something at the routine of the offscreen bits): with the room's edges known there, `selM` there is `selR` of his pair there, which is his pair at `Q`. `InRoom.push` and `Route.Run.roomPush` say the same on the room's frames.

**3. The window.** Two facts of the numbers (`NumFacts`, checked on the ROM):

```
quiet_slow :  ∀ x ∈ [0, 255],  256·x + 255 ≥ goalP − 2288·aboveS  ∧  256·x < goalP + 16·(A − 1)·aboveS  →  selR(0, x) = none
quiet_page :  goalP + 16·(A − 1)·aboveS ≤ 2¹⁶
```

`selR_window` turns them into a statement about a machine:

```
selR_window :  goalP − 2288·aboveS ≤ P(M) < goalP + 16·(A − 1)·aboveS  →  selR(pg(M), x(M)) = none
```

With the room's numbers the window is from 65 px to 190 px on page 0, well inside 1 to 239 px.

**4. The frames of the slow jump.** `slow_run` follows the frames `D + i` from `t0 − 1 = D` to the entry, by induction on `i`. For `1 ≤ i < aboveS` the induction already gives

```
goalP ≤ P(D + i) + 2288·i                           (each frame moves him at most 16·(A − 1) + 256 ≤ 2288 left, and P(t0) ≥ goalP)
P(D + i) ≤ P(D) + 16·(A − 1)·i  <  goalP + 16·(A − 1)·i     (slow_sumTo: each earlier frame moves him at most 16·(A − 1) right; P(D) < goalP)
```

so the frame's start is at least `16·(A − 1)` inside the window (with `A ≤ 128`, so `16·(A − 1) ≤ 2032 ≤ 2288`). At the end of the move `P(Q) = P(start) + 16·v` with `|v| ≤ A − 1` (`FrameModel.air_pathA`), so `Q` is in the window (`window_step`), and `selR` chooses nothing there:

```
collideP_of :  C ≤ n < E  ∧  (in the air, or a jump starts)  ∧  SlowAt(fm n)
               ∧  16·(A − 1) + 256 ≤ P(fm n)  ∧  P(fm n) + 16·(A − 1) + 256 < 2²⁴
               ∧  goalP − 2288·aboveS + 16·(A − 1) ≤ P(fm n)  ∧  P(fm n) + 16·(A − 1) < goalP + 16·(A − 1)·aboveS
               →  ∀ j ≥ arr n,  pc(j) = PlayerSubs  →  CollideP(trace j, F)
```

The last line of hypotheses replaces the round 38 hypothesis "`selM = none` at every end of the move". The conclusions of `slow_run`, `off_arc`, `off_gap_of` and `route_1_1` (`1748 + j ≤ L`) are unchanged. Since round 43 `slow_run`, `off_arc` and `off_gap_of` take `t0 < C + 111` (`C + goalF + aboveF`). This is enough: a run with `t0 ≥ C + 111` needs no fact of the room, since `entry_ge` then follows from `t0 ≤ E` ([Before `t0`: the climb of the left wall, and six fields only on the room's first `goalF + aboveF` frames](c-7-8-11-WallClimb.md), item 1-1-c-7-8-11).

The arithmetic of `collideP_of` is in two lemmas on plain integers (`window_step`, `collide_tail`). Each `omega` in the context of `collideP_of` takes about 8 s of the kernel; with them the public check of `RoomJoin.lean` takes 128 s and at most 6.6 GB (round 38: 133 s, 7.7 GB).

## The fields

Removed:

```
offClamp :  ∀ n,  t0 ≤ n < E  ∧  st(vE n) = 1  ∧  vfd(vE n) ∈ F_slow  →  ∀ j ≥ arr n,  pc(j) = PlayerSubs  →  selM(trace j) = none
```

Added: none. New are the ROM checks `NumFacts.quiet_slow` and `quiet_page` (private `Proof/RoomJoin.lean`), and the walk `RoomPush.checkP` asks one more thing at its split (private `Proof/RoomPush.lean`; `Route.Run.inRoom` takes the same checks as before).

`offClamp` asked `selM = none` on every frame from `t0 + 1` with `st = 1` and a slow fall force, at any speed. The proof needs it only on the frames of `slow_run`, where the speed stays below `A`; there it is proved.

## Measured

`room-push FM2 400` (from `PLACE/git`): the movie's room frames and 400 runs of own inputs from the room's first control (as `room-air-move`).

| | |
|---|---|
| the room's edges (left pixel and page, right pixel and page) | 0 px and 255 px, both on page 0 |
| pairs where `selR` chooses nothing | 239: page 0, 1 to 239 px |
| the window of `quiet_slow` (aboveS = 12) | 65 to 190 px; `quietSlow` true, `quiet_page` true |
| the walk: `searchP` failures, states at the frame's end | 0, 100; `checkP` true, 14 to 27 s natively by the load |
| room frames that come to the end of the move | 150,928 |
| of them where `selR` differs from `selM` | 0 |
| of them where `selR` chooses nothing, and of those not `CollideM` | 150,928, 0 |
| frames of the old field `offClamp` (from `t0 + 1`, slow fall force) | 20,881 (pixel 172 to 228 px at the end of the move) |
| frames of `slow_run`'s window (from `t0 + 1`, slow fall force, `SlowAt`, the start at least `16·(A − 1)` inside the window) | 3,509 |
| of them with the end of the move outside the window, or `selR` not none | 0 (pixel 172 to 190 px) |

## What remains (not proved)

* `offTop` ([Off the block's top: the frames to the floor](c-7-8-2-OffDrop.md)): the last stand before `t0` is on the block's top, and the air frames after it are above the top. Not changed.

**Files.** `Theorems/RoomJoin.lean` (`selE`, `edgesRef`, `selR`, `quietSlow`, `NumFacts.quiet_slow`, `quiet_page`, `InRoom.push`, `selR_window`, `window_step`, `collide_tail`, `collideP_of`, `slow_sumTo`, `slow_run`; the field `offClamp` removed). `Theorems/RoomPush.lean` (`Spots.e0`..`p1`, `edgesR`, `split`, `PhiL`, `selM_ref`, `phi_step`, `after_QP`, `push_frame`). `Theorems/Route.lean` (`Run.roomPush`). `Main.lean`: the two lines of `room_nums` in the generator of the private `Proof/RoomJoin.lean`, and `room-push` prints the pairs, the window and the frames above.

**Reproduce.**
```
.lake/build/bin/smbrta room-push FM2 400        # the pairs, the window, the walk RoomPush.checkP, and the frames of this page (about 3 min)
```
