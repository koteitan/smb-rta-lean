[← Back](README.md) | [English](c-7-8-9-TopEnd.md) | [Japanese](c-7-8-9-TopEnd-ja.md)

# The state at `t0 − 1`: a stand on the block's top or a jump from it

From round 34 to round 39 the field `offTop` of [Joining the bonus room](c-5-RoomJoin.md) said: the last frame before `t0` that ends standing ends on the block's top, and every frame after it before `t0` ends in the air above the top. `t0` is the first frame past the block's right end. [Off the block's top: the frames to the floor](c-7-8-2-OffDrop.md) uses it to show that the entry comes at least 12 frames after `t0` (`RoomRun.off_gap_of`).

`offTop` is a statement about many frames: the stand `T`, and every frame from `T` to `t0`. Since round 40 it is gone. In its place there is a field about one state: the vertical bytes at the end of frame `t0 − 1`.

## The field

`vE(n)` is the vertical state at the end of the room's frame `n`, read from the machine: the height `y`, the state `st` (0 standing, 1 in a jump, 2 falling), the fall force `vfd`, and the other vertical bytes. `y_top` is the standing height on the block's top. `arcStart(y_top)` is the set of the takeoffs from the block's top (one for each stored speed up to the top speed; with the room's numbers 3 different states: two slow fall forces and one fast). `x →ʲ w` means that `w` is reached from `x` by `j` frames of `vstep`, with A or not on each frame, before the floor's height (`arcSucc`).

Removed:

```
offTop :  ∃ T,  C ≤ T < t0  ∧  st(vE T) = 0  ∧  y(vE T) = y_top  ∧  ∀ j ∈ (T, t0),  st(vE j) ≠ 0  ∧  y(vE j) < y_top
```

Added:

```
topEnd :  (st(vE(t0 − 1)) = 0  ∧  y(vE(t0 − 1)) = y_top)
        ∨  ∃ x ∈ arcStart(y_top),  ∃ j w,  x →ʲ w  ∧  vE(t0 − 1) = w.s  ∧  y(w.s) < y_top
```

In words: at the end of frame `t0 − 1` he stands on the block's top, or his vertical bytes are a state of a jump from the block's top, above the top.

`topEnd` asks no more than `offTop`. This is a theorem: with the facts already proved, `offTop`'s condition gives `topEnd`'s (`RoomRun.topEnd_of_offTop`). Frame `T + 1` takes off (with no jump it would keep the height or fall), the takeoff is the first state of a jump from the block's top (`offT`), and the real frames up to `t0 − 1` follow that jump (`InRoom.air`, `bridgeB`). Until round 39 this was the first half of `off_arc`. The route does not use this theorem; it only shows that the new field is not stronger.

## What is proved

```
C_lt_t0          :  C < t0
jump_back        :  C + d < E  ∧  st(vE(C + d)) = 1  →
                      ∃ T,  C ≤ T < C + d  ∧  st(vE T) = 0  ∧  jump(T + 1)  ∧  ∀ j ∈ (T, C + d],  st(vE j) = 1
vfd_keep         :  T + 1 + k < E  ∧  (∀ j ∈ (T, T + 1 + k],  st(vE j) = 1)  →  vfd(vE(T + 1 + k)) = vfd(vE(T + 1))
slowAbsRow_spec  :  y mod 16 = 0  ∧  vfd(takeoff(y, s)) ∈ F_slow  →  s < A
off_arc          :  t0 < C + 111  ∧  x ∈ arcStart(y_top)  ∧  x →ʲ w  ∧  C < t0  ∧  vE(t0 − 1) = w.s  ∧  y(w.s) < y_top  →  t0 + aboveF ≤ E + 1
off_stand        :  st(vE(t0 − 1)) = 0  ∧  y(vE(t0 − 1)) = y_top  →  t0 + aboveF ≤ E + 1          (round 35, unchanged)
off_gap_of       :  t0 < C + 111  ∧  topEnd  →  t0 < E  ∧  t0 + aboveF ≤ E + 1
```

`jump(T + 1)` says that frame `T + 1` comes to its player's routine with a jump in the input that the model reads there. `takeoff(y, s)` is the takeoff from a stand at the height `y` with the stored speed `s` (`jumpOffR`). `F_slow` is the set of the fall forces of the slow takeoffs from the block's top (`OffDrop.slowF`), `A` the air threshold of the speed, `aboveF = 13`. Since round 43 `off_arc` and `off_gap_of` take `t0 < C + 111` (`C + goalF + aboveF`). This is enough: a run with `t0 ≥ C + 111` needs no fact of the room, since `entry_ge` then follows from `t0 ≤ E` ([Before `t0`: the climb of the left wall, and six fields only on the room's first `goalF + aboveF` frames](c-7-8-11-WallClimb.md), item 1-1-c-7-8-11).

**Why the frames between `T` and `t0` are not needed.** After `t0 − 1`, `off_arc` uses only the jump `x`, the state `w` and `y(w.s) < y_top`: the descent to the floor (`descend_k`), the count of frames to the floor (`floor_bound`, the check `drop`), a landing above the floor (`land_bound`, the check `landC`), and the frame before the entry near the floor (`offNear_of`). None of them looks at a frame before `t0 − 1`.

**The slow jump.** Only one case needs a frame before `t0 − 1`. If the jump is slow and the entry comes exactly `aboveS = 12` frames after `t0 − 1`, `slow_run` needs `SlowAt` at `t0 − 1`: the stored speed and `|v|` at most `A − 1`. `slow_start` gives it from the takeoff, when the takeoff read a stored speed below `A`. Until round 39 `offTop` gave the takeoff. Since round 40 it is found from the state at `t0 − 1`:

1. A slow jump from the block's top stays in the jump state with a slow fall force (`slowArcs`). So `st(vE(t0 − 1)) = 1` and `vfd(vE(t0 − 1)) ∈ F_slow`.
2. `jump_back` goes back from `t0 − 1` to the last frame `T` that does not end in the jump state. A frame that starts in the air keeps its state or lands (`InRoom.air`, `OffStand.air_keep`), so `T` does not end falling. A frame that starts standing with no jump ends standing or falling (`InRoom.stand`), so frame `T + 1` jumps. At first control he falls, so `T` is in the room.
3. In the jump state the fall force stays (`vfd_keep`). So the takeoff `vE(T + 1) = takeoff(y(vE T), s)` has a fall force of `F_slow`.
4. Every stand of the room is on a whole row (`stand_ok`). The new check `slowAbsRow` says: a takeoff from any of the 16 whole rows with a fall force of `F_slow` read a stored speed below `A`. So `s < A`.

The stand `T` need not be on the block's top: the check covers every whole row. `slow_start` asks only that the frames from `T + 1` to `t0 − 1` are in the air (until round 39 also that they are above the top).

New ROM check (`native_decide` in the private `Proof/RoomJoin.lean`, `room_checks`): `slowAbsR : slowAbsRow = true` (16 rows × 256 stored speeds of the takeoff; 1.2 to 1.4 s natively).

## Measured

`room-top-end FM2 300` (from `PLACE/git`): the movie's room and 3,600 own runs from the room's first control, each up to the entry or 500 frames. The kinds of input: the six of `room-off-ways`; Left first, then Right with A in a rhythm; Left until the first stand, then a jump to the right; two kinds with a big player; Left and Right in random segments; Left after a delay of 0 to 7 frames, with B or not, until the first stand, then Right with A held 4 to 32 frames (for a stand on the left wall).

| | |
|---|---|
| the jumps from the block's top | 3 takeoffs, 6,753 vertical states |
| runs | 3,601 |
| of them past the block's right end before the entry | 1,145 (338 with a big player) |
| `topEnd`: standing on the block's top at `t0 − 1` | 136 |
| `topEnd`: a state of a jump from the block's top above it at `t0 − 1` | 1,009 |
| `topEnd` false | 0 |
| `offTop` true / false | 1,145 / 0 |
| jump case: the search of `jump_back` finds a stand, and the frames after it to `t0 − 1` in the jump state | 1,009 of 1,009 (the stand at 128 px, the block's top, in all) |
| the last stand before `t0`, by height | 128 px (the block's top): 1,145 |
| runs that stand on the left wall (off the floor, x below 16) | 10 (first stand at 144 px: 8, at 160 px: 2); none of them got past `t0` within 500 frames |
| frames before `t0` from the air above the top to the top's height or below, ending with x over the block (52 to 172 px) | 1,910; all end standing on the top |
| before `t0`, the largest x at the end of a frame below the block's top | 59 px (the block's left column starts at 64 px; `cornerX` is 51 px) |
| `slowAbsRow` | true, 1.4 s |

The rows of the frames that come down over the block and of the largest x are measured only: they are the facts (c) and (b) below, on real frames.

`room-off-ways FM2 300` counts `topEnd` too, and its exit code asks `topEnd` in place of `offTop`: 333 runs past the block's right end, 0 against `topEnd`.

## What remains (not proved)

Since round 42 `topEnd` is no longer a field: `RoomRun.topEnd_of_steps` proves it from five fields of single frames and a check of the ROM (item 1-1-c-7-8-10, [Before `t0`: five facts of single frames in place of `topEnd`](c-7-8-10-TopBand.md)). There (a) is the check `topRun` with the field `slowJump` (a jump from a stand away from the floor and the top is slow), (d) the field `floorEnd`, and (b), (c) the fields `sideStep`, `topStep`; the field `standLow` keeps the stands at most one row above the top. Since round 43 (item 1-1-c-7-8-11, [Before `t0`: the climb of the left wall, and six fields only on the room's first `goalF + aboveF` frames](c-7-8-11-WallClimb.md)) `floorEnd` and `standLow` are known to be false on real runs that climb the left wall; the five fields are asked only on the frames before `C + goalF + aboveF`, `topEnd_of_steps` takes the premise `t0 < C + goalF + aboveF`, and `slowJump` is a theorem from the one-frame field `fastTake`. Until round 41:

* `topEnd` itself. At `t0 − 1` he is less than one frame at the top speed left of the block's right end (`move_top`, `first`, `past`), so his left foot is over the block's last column. A proof that he stands on the top there, or is in a jump from the top above it, needs the frames before:
  * (a) no jump from below the top passes over the whole block (`no_landing` shows it only for the case `Over` of `way`), and no jump from the left wall does (item 1-1-c-7-14);
  * (b) a frame below the top at the block's left side does not pass the corner, for frames of any kind (the corner walks cover only the approach's states);
  * (c) an air frame over the block that comes down to the top lands there (the walk of `RoomLand` at the top's heights, for x over the block, would give it when the vertical page is known);
  * (d) a jump from the top does not pass the floor's height in the air before `t0 − 1`, so that the real state at `t0 − 1` is a state of the jump: a fall at the floor's height lands. The walk of the landing, `RoomLand.stand_at`, gives this at the end of the move when the vertical page there is 1, which is known only on some frames (the first fall, the floor, the first frames of a jump from the floor).

**Files.** `Theorems/RoomJoin.lean` (the field `topEnd` in place of `offTop`; `slowAbsRow`, `Checks.slowAbsR`, `slowAbsRow_spec`, `RoomRun.C_lt_t0`, `jump_back`, `vfd_keep`, `topEnd_of_offTop`; `slow_start` asks only the state; `off_arc` and `off_gap_of` from `topEnd`). `Main.lean`: `room-top-end` (new, measured only), `room-off-ways` counts `topEnd`, and the line `slowAbsR` in the generator of the private `Proof/RoomJoin.lean`.

**Reproduce.**
```
.lake/build/bin/smbrta room-top-end FM2 300      # topEnd and offTop on real frames, the facts (b) and (c), and the check slowAbsRow (about 15 min)
.lake/build/bin/smbrta room-off-ways FM2 300     # the fields of 1-1-c-7-8-2, with topEnd (about 15 min)
```
