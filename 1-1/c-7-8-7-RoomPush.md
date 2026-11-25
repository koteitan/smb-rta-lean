[← Back](README.md) | [English](c-7-8-7-RoomPush.md) | [Japanese](c-7-8-7-RoomPush-ja.md)

# The position after the end of the move in the room: the clamp and the push

Until round 37 the field `offCollide` of [Joining the bonus room](c-5-RoomJoin.md) said: from `t0 + 1` to the entering frame `E`, on a frame that starts in a slow jump from the block's top, the rest of the frame after the end of the move (`PlayerSubs`) keeps the position, or moves it one pixel back, or one pixel forward from a speed at most 0 (`CollideP`). [The air speed cap after `t0`](c-7-8-6-AirMove.md) uses it to bound the move of each such frame.

Since round 38 `offCollide` is gone. A walk of the room's whole frame follows the position after the end of the move through the scroll handler and the push of the collision routine. What remains is a field about one state, the end of the move: `offClamp`, the clamp at the screen's edge chooses nothing there.

Since round 39 `offClamp` is gone too ([The clamp at the screen's edge on a slow jump after `t0`](c-7-8-8-RoomQuiet.md)): the walk also checks that the edges it knows are the room's, so `push_frame` holds when the clamp chooses nothing for his page and pixel with the room's edges (`selR`), and on the frames of `slow_run` his position is in a window where `selR` chooses nothing.

## What is proved

`Q` is a frame's end of the move (`PlayerSubs`), `F` the frame's end, `P` the position in 1/256 px (page, pixel, fraction), `v` the speed.

After `Q` two routines may move him. The scroll handler's clamp at the screen's edge (`KeepOnscr`) sets the position to an edge of the screen; the routine of the offscreen bits (`ChkPOffscr`) chooses whether, from his pixel and page and the two edges (`ClampSide.selM`: none, the left edge, or the right edge). The push of the collision routine (`ImpedePlayerMove`) moves him one pixel against the side he hits, and sets the speed to 0 when it moves him.

```
CollideM(Q, F) :=  ∃ d,  (d = 0  ∨  d = −1  ∨  (d = 1  ∧  v(Q) ≤ 0))  ∧  P(F) ≡ P(Q) + 256·d   (mod 2²⁴)

push_frame :  RoomCond(M)  ∧  (M has the ROM's program)  ∧  ∀ j, SiteOK(trace j)  ∧  (each instruction away from the idle loop runs at least 64 dots before the frame's end)  →
                (∀ j j',  pc(trace j) = PlayerSubs  ∧  pc(trace j') = PlayerSubs  →  j = j')
              ∧ (∀ j,  pc(trace j) = PlayerSubs  ∧  selM(trace j) = none  →  CollideM(trace j, F))
```

`push_frame` is `after_QP` on the walk `RoomPush.checkP` (file `Theorems/RoomPush.lean`). The walk is the abstract machine of `RoomMap` (the room's bytes and the target of every store are known), as the walk of the speed in `RoomSpeedKeep`. It follows one whole frame of the room and carries a phase in its list `log`:

* `[1]`: from `Q` to the routine of the offscreen bits. No step writes the position, the speed, or the two edges of the screen.
* At the routine of the offscreen bits the state is split by his page and pixel. For each pair with which the clamp chooses nothing (`selM`, read from the edges that the walk knows) there is one piece with the pair known (`[7, x, p]`); one more piece takes the rest (`[9]`). With the pair known the walk decides every branch of the routine, so it does not come to the clamp. Up to the scroll handler's return no step writes the position or the speed.
* `[5, 5]`: from the scroll handler's return to the push's entry. No step writes the position or the speed, and none is inside the push.
* `[6, 6]`: after a step that may write the speed (as on the path of the timer's end, after the player's routine), with no push before. No step writes the position, and the push does not come.
* `[2, 2]`: inside the push, from its entry to the first instruction outside it. At the entry no interrupt is pending, bit 7 of the PPU's control is known 0, and the return address on the stack is known and outside the push.
* `[3, 3]`: after the push. No step writes the position, and none is inside the push again.

The frame comes to `Q` at most once (a state at `Q` after `Q` fails the walk), and does not end inside the push. The walk asks the position, the speed and the edges to be apart from the block buffers, where the erase of a coin writes (`apartP`).

On the real machines (`after_QP`) the walk carries a fact `Phi` on the machines of the frame, by `frame_of_walkC`: `RoomVert.frame_of_walkV` with the piece of the zone chosen by the fact, so that at the split the piece `[9]` is taken only when the clamp chooses something. The pieces `[7, x, p]` and `[5, 5]` keep the position and the speed of `Q`. At the push's entry `a` the machine is `Good`, so `ImpedePosition.routine_return` (part e) brings it in `k ≤ 65` instructions to its return address with `P ≡ P(a) + 256·δ`, `δ ∈ {−1, 0, 1}`, and `δ = 1` only from a speed at most 0 (`positive_only`). The return address is outside the push, and the first instruction outside it after `a` comes no later than the return; from that instruction no step writes the position. So the frame ends with `P(Q) + 256·δ` modulo `2²⁴`.

On the frames of the room (`RoomJoin.lean`, `Route.lean`):

```
InRoom.push :  C ≤ n < E  →  (Q comes once)  ∧  ∀ k,  pc(trace k) = PlayerSubs  ∧  selM(trace k) = none  →  CollideM(trace k, F)        (Route.Run.roomPush)
collideP_of :  C ≤ n < E  ∧  (in the air, or a jump starts)  ∧  SlowAt(fm n)
               ∧  16·(A − 1) + 256 ≤ P(fm n)  ∧  P(fm n) + 16·(A − 1) + 256 < 2²⁴
               ∧  (∀ j ≥ arr n,  pc(j) = PlayerSubs  →  selM(trace j) = none)
               →  ∀ j ≥ arr n,  pc(j) = PlayerSubs  →  CollideP(trace j, F)
```

Since round 39 the hypothesis `selM(trace k) = none` of `push_frame` and `InRoom.push` is `selM(trace k) = none ∨ selR(pg, x) = none`, and the last hypothesis of `collideP_of` is a window of the position at the frame's start (page [c-7-8-8](c-7-8-8-RoomQuiet.md)).

`collideP_of`: the end of the move is `16·v` from the start, `|v| ≤ A − 1` (`FrameModel.air_pathA`), so it is at least 256 from both ends of the position's range, and `CollideM` is `CollideP` there. `slow_run` uses `collideP_of` for the frames after `t0`, with the field `offClamp`; the margins come from `NumFacts.slow_low` and `slow_hi` (the position stays at least `2288 + 2048` and far below the end of its range on those frames). Its conclusion, and those of `off_arc` and `off_gap_of`, are unchanged.

## The fields

Removed:

```
offCollide :  ∀ n,  t0 ≤ n < E  ∧  st(vE n) = 1  ∧  vfd(vE n) ∈ F_slow  →  ∀ j ≥ arr n,  pc(j) = PlayerSubs  →  CollideP(trace j, F)
```

Added (a field of `RoomRun`, one state: the end of the move):

```
offClamp :  ∀ n,  t0 ≤ n < E  ∧  st(vE n) = 1  ∧  vfd(vE n) ∈ F_slow  →  ∀ j ≥ arr n,  pc(j) = PlayerSubs  →  selM(trace j) = none
```

With the room's screen (both edges on the first page, the screen not scrolling) `selM = none` says: he is on the screen's page, right of its left edge, and not in the last pixels before its right edge.

`offClamp` is not weaker than `offCollide` in every way. It asks nothing of the rest of the frame. But at his pixel equal to the screen's left edge the clamp chooses the left edge and does not move him; `offCollide` allows such a frame and `offClamp` does not. No measured frame of the field is near either edge (see below).

New check: the walk `RoomPush.checkP` and `apartP` (private `Proof/RoomPush.lean`, built in about 40 s; `Proof/RoomJoin.lean` took 160 s, as before); `Route.Run.inRoom` also takes `ImpedePosition.check` (the private `impede_position_check` of part e). New fact of `InRoom`: `push`.

## Measured

`room-push FM2 400` (from `PLACE/git`): the movie's room frames and 400 runs of own inputs from the room's first control (as `room-air-move`).

| | |
|---|---|
| runs | 401 (the movie and 400 own) |
| room frames that come to the end of the move | 150,928 |
| of them with more than one end of the move, or more than one push after it | 0, 0 |
| of them where the clamp's entry is reached after the end of the move | 0 |
| of them where the clamp chooses nothing at the end of the move | 150,928 |
| of those with the position changed after the end of the move | 12,472 |
| of those not `CollideM` | 0 |
| frames of `offClamp` (from `t0 + 1`, in a slow jump) | 20,881 |
| of them where the clamp chooses something at the end of the move (against `offClamp`) | 0 |
| of them with the position changed after the end of the move | 2,200 |
| his pixel at the end of the move on those frames | 172 to 228 px, page 0 |

The walk: the search (`RoomPush.searchP`, no part of the proof) has no failure and 100 states at the frame's end; the check `checkP` takes about 15 s natively (13 to 25 s measured, by the load).

## What remains (not proved)

* `offClamp`: proved in round 39 and gone ([The clamp at the screen's edge on a slow jump after `t0`](c-7-8-8-RoomQuiet.md)).
* `offTop` ([Off the block's top: the frames to the floor](c-7-8-2-OffDrop.md)): not changed.

**Files.** `Theorems/RoomPush.lean` (new: the walk `checkP`, `apartP`, `frame_of_walkC`, `Phi`, `phi_step`, `after_QP`, `push_frame`). `Theorems/RoomJoin.lean` (`CollideM`, the field `offClamp` in place of `offCollide`, `InRoom.push`, `collideP_of`, `slow_run`). `Theorems/Route.lean` (`Run.roomPush`, `Run.inRoom`). `Main.lean`: `room-push`, `room-push-real`, the generator of the private `Proof/RoomPush.lean`; `Proof/Route.lean` passes the walk's checks to `Run.inRoom`.

**Reproduce.**
```
.lake/build/bin/smbrta room-push FM2 400        # the walk RoomPush.checkP, and the facts of this page on real frames (about 4 min)
.lake/build/bin/smbrta room-push-real FM2 400   # the real frames only
```
