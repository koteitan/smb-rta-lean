[← Back](README.md) | [English](e-2-10-3-39-PlaceWalk.md) | [Japanese](e-2-10-3-39-PlaceWalk-ja.md)

# The place byte at the end of a frame in control

The field `OnFrames.placeAll` (round 46, [After frames that follow `hstep`, the clamp never runs with him far right on the screen](e-2-10-3-36-StopParts.md)) asked `PlaceB` at the end of each counted frame before the touch:

```
PlaceB(b) := s(b) ≤ 1  →  lock(b) = 0  →  pfs(b) = (pixel16(b) − left16(b)) mod 256
```

Round 48 proves it (`OnFrames.placeAt`) from a walk over the rest of the frame after the scroll handler's call.

**Where the place byte is stored.** By its address only in the player's drawing routine, from the byte `Rel`: his place on the screen as the routine of the relative position stores it, through an index, as his pixel minus the screen's left pixel. The drawing routine returns early on odd frames while the injury timer is not 0.

**Two calls.** The routine of the relative position runs twice in a frame: in the player's routine, before his collision with the background, which may still move him by 1 px (the push), and again after the enemies, just before the drawing routine. The walk follows both. It also follows the side collision's timer (the push sets it to its value, which is at least 2), and `frame_place` concludes `pfs = x − l ∨ 2 ≤ s`, which gives `PlaceB` (its premise is `s ≤ 1`). On the ROM every end of the walk has `pfs = x − l` (measured below), since the second call comes after every push; the theorem keeps the disjunction.

**Claim (round 48).** Write

```
x(m)   = his pixel (Player_X_Position)
l(m)   = the screen's left pixel (ScrollRule.places.lx)
pfs(m) = the place byte (ScrollRule.places.pfs)
s(m)   = the side collision's timer
inj(m) = the injury timer (InjuryTimer)
Rel    = the byte that the drawing routine loads before it stores pfs
Q      = the first scroll handler's call after the arrival
MissP(m) := a store through an index or a pointer at m writes none of inj, x, l, pfs, s, and it writes Rel only if it is STA Rel,Y
NoCut(m) := pc(m) is not at a platform's entry  ∧  (m stores a byte of his position by its address → m is inside the push or the clamp)
```

`PlaceWalk.frame_place`: with the checks `AreaInv.check`, `SideAcross.check`, `checkP` true on the ROM, on one frame in control with the premises of `AreaInv.frame_inv` (start in the idle loop, `CleanK` of `guardE`, no store to the routine, the mode or the task, `FactsAt`, the jumpspring's byte 0, `AreaInv.Inv`, `MissA` and `StairIn`), and with `MissP` and `NoCut` at each instruction from `Q` to the frame's end:

```
inj(Q) = 0   ⟹   pfs(end) = x(end) − l(end)  (mod 256)   ∨   2 ≤ s(end)
```

`OnFrames.placeAt` (with `placeB_of_eq`: pixel16 mod 256 = x, left16 mod 256 = l):

```
∀ j,  1 ≤ j < g  →  PlaceB(seq j)
```

Its premises are the new field `injQ` (`inj(Q) = 0` at each scroll handler's call from the arrival on), the third part of `areaW` (`MissP` at each instruction from `Q`), and the fields `platNo` and the first half of `posW` (`NoCut`), which the route already had. `placeAll` asked `1 ≤ j`, `j + 1 < g`; `placeAt` also gives the frame `g − 1`.

**The walk.** TaintRun's abstract machine from `Q` to the frame's end carries claims in the state's log, which the machine does not read:

```
claim 0: Rel = x − l        claim 1: pfs = x − l        claim 2: A = x
claim 3: A = x − l          claim 4: 2 ≤ s
```

A claim stays over a step that writes none of its bytes (`StepWrites.keepOK`, or a store through an index or a pointer, which misses them by `MissP`). Seven instructions make claims: the load of his pixel (`LDA zp,X`, `X` = 0) makes 2; `SEC` keeps 2 and 3; `SBC` of the left pixel with the carry 1 makes 3 from 2; `STA Rel,Y` with `Y` = 0 makes 0 from 3; the load of `Rel` makes 3 from 0; the store of the place byte makes 1 from 3; `STY` to the side collision's timer with `Y` known at least 2 makes 4. At the frame's end the walk asks claim 1 or claim 4.

The walk's base is that of `AreaInv` (the area data's pointer known, the parser's four offsets even), with `inj` known 0 at `Q` (the drawing routine does not return early) and kept by `MissP`. Its split has no state at a platform's entry or at a store of a byte of his position outside the push and the clamp (`NoCut`): there a platform's code or the vine would store his pixel.

**Measured (round 48, natively).**

| walk | result |
|---|---|
| first form, the claims in the table's key, no widening of the time's bound | stopped at 20 min, 3.6 GB |
| with the widening of `SideRange`, the places found again at each step | 200,000 states taken in 188 s |
| the places found once | 200,000 states taken in 5.8 s |
| the key with the claims 0, 1 and 4 (or 1 and 4) | 1,125,199 keys, 12,429,311 steps, 98.6 s, the Lean process's peak 7.8 GB; 20 ends, each with claim 1 |
| the key `keyC` (`keyP`, in use) | 563,284 keys, 6,219,794 steps, 52 s, the Lean process's peak 4.2 GB; 10 ends, each with claim 1 |
| `checkP` with `keyP` | true, 62.7 s, the Lean process's peak 4.4 GB (0.7 GB before it) |

With the claims in the key, claim 0 is lost only at the push's store of his pixel, after the first call, and claim 4 is made at the push's store of the timer (2 paths). The claims double the table and change no end, so `keyP` is `keyC`. In `surface-frames-check`, `numbersCheck` with `checkP` stays below 3.8 GB.

On the program `surface-frames-check FM2 200` (the same 8 sets as for the lock, 239,510 frames) `injQ` and `MissP` fail on 0 frames, and `placeAll` (now a theorem, counted with the conclusion of `frame_place` at the end) on 0. On `edge-real FM2 256` (5 sets, 137,955 frames) also 0.

**Not weaker.** `injQ` is asked at every scroll handler's call, also on even frames: there the drawing routine stores the place byte even while the injury timer runs, so `placeAll` can hold where `injQ` fails (from the code; no measured frame had the injury timer running at the scroll handler). `MissP` asks conditions on single instructions that `placeAll` did not ask, and `areaW` asks more.

**Not proved.** `injQ` and `MissP` are fields. `checkP` takes about 1 minute natively, more than a few seconds.

**Round 49: claim 1 at every end.** The walk now asks claim 1 at each end of the frame (round 48 asked claim 1 or claim 4; the search had measured that every end has claim 1, `endNo1` = 0, since the routine of the relative position runs again after every push). So the theorem drops its second case:

```
inj(Q) = 0   ⟹   pfs(end) = x(end) − l(end)  (mod 256)
```

`OnFrames.placeEnd` says the same of every counted frame before the touch. The check `checkP` is the same walk with the stronger end; `surface-frames-check` evaluates it in `numbersCheck`.

**Files:** new `Theorems/PlaceWalk.lean`. `Theorems/SurfaceFrames.lean` (`numbersCheck`, `Numbers.placeC`, `AreaRun.pw`, `OnFrames.injQ`, `OnFrames.areaW`, `placeB_of_eq`, `OnFrames.placeEnd`, `OnFrames.placeAt`; `placeAll` removed). `Smbrta/Syms.lean`, `tools/smb-symbols.txt` (`InjuryTimer`). `Main.lean` (`surface-frames-check` counts `injQ` and `MissP`).
