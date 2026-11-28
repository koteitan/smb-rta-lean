[← Back](README.md) | [English](f-6-17-22-PoleUncut.md) | [Japanese](f-6-17-22-PoleUncut-ja.md)

# The block buffer's column after the touch's store of the routine

Round 36 ([the stores that may reach the control byte or the block buffer's column](f-6-17-19-PoleNear.md)) asked the field `bKeep` (a store through an index or a pointer does not write the block buffer's column `B`, on the frames up to the touch's frame) at two kinds of place:

* at a store through a pointer but the area parser's store of a column (`PoleNear.ResidB`);
* on the touch's frame, at each instruction after its first store of the routine, the mode or the task by its address.

This round proves the field at the second kind. `bKeep` is now asked only at `ResidB`.

## Why the walk of round 36 said nothing there

The walks of the frames stop at a store of the routine, the mode or the task by its address (the cut of `FrameKeep`). No frame before the touch's frame has such a store (`keep.noStore`). But the touch's frame has one: the touch stores the flagpole's routine, and the rest of the frame (the objects, the scroll, the area parser) runs after it.

## The walk (`Theorems/PoleUncut.lean`)

It is round 36's walk (`PoleNear.searchN`, the guard `FrameKeep.guardE`, the split `SideLoop.spL`) with two changes:

* no cut: the walk goes on after a store of the routine, the mode or the task, to the frame's end;
* the test `okU` asks only of `B`: at each store through an index or a pointer but the parser's store, the store misses `B` (`PoleNear.missT`), or it is a place of `ResidB`.

After a store of the routine the rest of the frame runs with the routine's new value, so the table holds the states of the rest of the frame once for each such value. On the ROM the search has no failure and the table has 337,941 states, about five times round 36's 66,996 (with the cut only at the mode's and the task's stores it is 337,756: the growth comes from the stores of the routine). The search takes 62 s, and the check `PoleUncut.uCheck` (with its search) 71 s natively, 2.3 GB (`pole-keep uncut-check`).

## What it proves

`uncut_frame`: a frame `m` in control whose instructions meet `CleanK` of `guardE`. For each `k`:

```
frame(trace(m, k)) = frame(m)  ∧  pc(trace(m, k)) ≠ store  ∧  ¬ResidB(trace(m, k))  →  NoW(B, trace(m, k))
```

There is no condition on the stores of the routine, the mode or the task before `k`. `uncut_frames`: the same on every frame `n < ix g`.

`PoleJoin.Run.bNoW` (same signature): at `ResidB` from `bKeep`, elsewhere from `uncut_frames`.

## The field

Narrowed (it asks less than before):

```
bKeep :  ∀ n, n < ix g → ∀ k,  ResidB(trace(all n, k))  →  BcR(trace(all n, k))
```

Round 36 asked `(ResidB(trace(all n, k)) ∨ ∃ j < k, CtlStore(trace(all n, j))) → BcR(trace(all n, k))`. No field is added.

`PoleNear.nCheck` is now `PoleStair.sCheck && PoleUncut.uCheck`, defined here; round 36's check `PoleNear.nCheckN` is no part of it. The private proof `pole_near_walk : PoleNear.nCheck sy ctx = true` imports `Theorems.PoleUncut`. Round 42 ([the head's stores into the block buffers miss the block buffer's column](f-6-17-25-PoleHead.md)): `PoleNear.nCheck` is these two and `PoleHead.hCheck`, defined in `PoleHead`, and `bKeep` is not asked at the head's two stores on a frame that starts with `InvS`, before its first store of the routine, the mode or the task. Round 43 ([the block objects' store into the block buffers misses the block buffer's column](f-6-17-26-PoleUpd.md)): `PoleNear.nCheck` is these two and `PoleUpd.dCheck`, defined in `PoleUpd`.

## Measured

`pole-keep parser FM2 96` (the frames that start in control above ground):

| | TAS | random 900–1089 | random from the first control |
|---|---|---|---|
| frames with a store of the routine, the mode or the task (the touch's, and others such as a death) | 2 | 14 | 17 |
| instructions after the first such store in the frame | 4,205 | 15,892 | 25,472 |
| of them where `BcR` is false | 0 | 0 | 0 |

Tried with the same search, no part of the proof (`pole-keep stair-try`):

* the walk of [`PoleStair`](f-6-17-21-PoleStair.md) with the test of `B` too fails only at the five stores of `ResidB` (55 failing states), as round 37 found: there the walk needs the player's height;
* the walk of `PoleStair` with the test that a store leaves no coin's tile in the block buffers (`PoleNear.missB`, for the field `coinBuf`) fails at 978 states at about 30 stores: stores through an absolute address and `X` or `Y` in the objects' code, where the walk knows neither the index nor `A`, and the parser's store, where `A` comes from the column that the parser draws. So `coinBuf` stays.

## What is not proved

* `bKeep` at the five stores of `ResidB`.
* `coinBuf`, `readC`, `bufAll`, `keepB`, `tilesCol`: unchanged.
* Build time: the private `Proof.PoleNear` (both checks) took 197 s in a full `prove.py` with other jobs on the machine; in round 37 it took 55 s.

**Files.** `Theorems/PoleUncut.lean` (new); `Theorems/PoleJoin.lean` (`bKeep`, `Run.bNoW`); `Main.lean` (`genPoleNear` imports `Theorems.PoleUncut`, `pole-keep uncut-check`, the counters of `pole-keep parser`).
