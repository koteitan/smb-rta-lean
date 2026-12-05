[← Back](README.md) | [English](e-2-10-3-38-LockWalk.md) | [Japanese](e-2-10-3-38-LockWalk-ja.md)

# After the scroll handler, a frame in control does not set the scroll lock

The field `OnFrames.lockAll` (round 46, [After frames that follow `hstep`, the clamp never runs with him far right on the screen](e-2-10-3-36-StopParts.md)) asks that each counted frame before the touch ends with the scroll lock 0. Up to the scroll handler the lock is a theorem: the walks of `SideTimer.keep_at` and `PlaceKeep.keep_place` keep it from the frame's start, and the frames that are not counted keep it (`OnFrames.nearLag`). Round 47 walks the rest of the frame.

**Where the lock is stored.** After the scroll handler the walk meets four instructions that store the lock by its address:

* the flagpole's collision adds 1 to it. On every path it then stores the routine byte, so a frame in control (no store to the routine byte) does not reach it;
* the hole's check of the player's routine stores 1 when the high byte of his height is 2 or more (he is below the screen);
* the warp zone's object stores 0;
* the area parser's scroll-lock object stores the lock with its bit 0 changed.

**Claim (round 47).** Write

```
lock(m) = the scroll lock (ScrollRule.places.lockB)
hy(m)   = the high byte of his height (Player_Y_HighPos)
MissL(m) := a store through an index or a pointer writes neither lock nor hy
Q       = the first scroll handler's call after the arrival
```

`LockWalk.frame_lock`: with the checks `checkL`, `AreaInv.check`, `SideAcross.check` true on the ROM, on one frame in control with the premises of `AreaInv.frame_inv` (start in the idle loop, `CleanK` of `guardE`, no store to the routine, the mode or the task, `FactsAt`, the jumpspring's byte 0, `AreaInv.Inv`, `MissA` and `StairIn`), and with `MissL` at each instruction from `Q` to the frame's end:

```
lock(Q) = 0  ∧  hy(Q) ≤ 1   ⟹   lock(frame end) = 0  ∧  AreaInv.Inv(frame end)
```

**The walk.** It is the walk of `AreaInv` (the area data's pointer known, the parser's four offsets even), with the lock known 0 and bits 1 to 7 of `hy` known 0 at `Q`, both protected by `MissL`. At a load of `hy` from the zero page its bit 0 is split (`hySplit`), so the hole's check knows `hy`. On this base the area parser does not reach the scroll-lock object, and the hole's check does not store. The warp zone's object reads the lock first and stores only when it is not 0.

**Measured (round 47, natively).**

| walk | table states | time |
|---|---|---|
| the lock alone, from `Q`, no area base, lock protected | 20,629 | 0.5 s; 2 paths end with the lock not 0 (the hole's check, the scroll-lock object) |
| the same, lock not protected | 14,032 | 209 places where a store through an index or a pointer may hit it |
| `AreaInv`'s walk (no lock) | 299,811 | 36 s; the scroll-lock object's entry is not in the table |
| `checkL` | 299,789 | 46 s (its search 38 s); true |

`checkL` takes about 46 s natively, more than a few seconds, like `AreaInv.check`.

On the TAS (part e: the frames above ground after the room, up to the touch; 240 frames that start in control): at every scroll handler's call `hy(Q) = 1` and `lock(Q) = 0`; no store through an index or a pointer after `Q` writes the lock or `hy`; every frame ends with the lock 0. On 40 runs of own random inputs from part e's control (at most 300 frames each, no Start, no Select; 9,624 frames, none reached the pole) the same holds on every frame.

**Used by the route (round 48).** `numbersCheck` has `checkL` (`Numbers.lockC`, `AreaRun.lk`). The field `lockAll` of `OnFrames` is gone: it is the theorem `OnFrames.lockAt`,

```
∀ j < g,  lock(seq j) = 0
```

by induction over the counted frames from control (`AreaRun.lock₀`), each step `OnFrames.lockStep` (`frame_lock` on the frame `j`; `lock(Q) = 0` from the frame's start by `OnFrames.lockQ`). Its premises are two fields: `hyQ` (`hy(Q) ≤ 1` at each scroll handler's call) and the second part of `areaW` (`MissL` at each instruction from `Q`).

On the program `surface-frames-check FM2 200` (8 sets of runs: the movie; the late touch and the long jump; random inputs from control; random inputs from the movie's frames; with Select; with Start; into the screen's left edge; states overwritten around the stairs; 239,510 frames): `hyQ` and `MissL` fail on 0 frames, and `lockAll` (now a theorem) on 0. On `edge-real FM2 256` (5 sets, 137,955 frames) also 0.

**Not weaker.** `hyQ` and `MissL` are conditions on one state and on single instructions, but they do not ask less than `lockAll` everywhere: `MissL` also protects `hy`, and `hyQ` is asked at every scroll handler's call.

**Not proved.** The place byte (`placeAll`) is in [The place byte at the end of a frame in control](e-2-10-3-39-PlaceWalk.md).
