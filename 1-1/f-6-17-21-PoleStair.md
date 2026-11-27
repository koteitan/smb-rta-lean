[← Back](README.md) | [English](f-6-17-21-PoleStair.md) | [Japanese](f-6-17-21-PoleStair-ja.md)

# The staircase's read of its row table

Round 37 ([the head's collision with the block objects' offset known](f-6-17-20-PoleOffset.md)) asked the field `ctlKeep` (a store through an index or a pointer does not write the screen buffers' control byte `ctl`, on the frames before the touch's frame) at three places:

* the castle's loop of rows;
* the store of `RenderUnderPart`, the routine that draws a column of one metatile down from a row `X`;
* the two stores of the head's collision, on a frame that does not start with `InvS` (the block objects' offset 0 or 1).

This round proves the field at the last two. `ctlKeep` is now asked only in the castle's loop. The proof at `RenderUnderPart` needs a new field `stairRow` on one instruction.

## The head's collision on a frame without `InvS`

Every frame up to the touch's frame starts with `InvS` (`PoleOffset.invS_frames`, from the fields `keepB` and `bufAll` and the facts at control). Round 37 did not use it because `Run.ctlR` did not have the facts at control. Now `Run.ctlR` takes them:

* `hcY : PoleTileKeep.keepCheckOfY sy m0 = true` (the check of the walk of the frames with the two bytes);
* `hwb : FrameKeep.Watched (PoleTileKeep.watchB sy m0) (R.seq 0)` (the two bytes at control);
* `hmap : PoleTileWalk.ColMap (PoleFrame.spotsF sy m0) (R.seq 0)` (the map at control).

So the case without `InvS` does not happen, and the walk of this page (with the offset known) runs on every frame.

## Why the walk failed at `RenderUnderPart`

The staircase object draws each column of a staircase with `RenderUnderPart`. It takes the start row `X` from a table, at the index `Y` of its counter of steps (`StaircaseControl`):

```
counter := counter − 1;   Y := counter;   X := row table[Y];   … RenderUnderPart
```

At the first column the counter is set to its start value `top` (the operand of the staircase's `LDA #`) before it goes down. The counter lives across frames, so the walk of a frame does not know it. The walk took `Y` into all its 256 values, and with one of them, an index far beyond the table's end, the byte read gives the row whose store in `RenderUnderPart` is `ctl`.

## The words

* `rd` (`PoleStair.rd`): the staircase's read of its row table, the first `LDX abs,Y` of the staircase object (the new symbol `StaircaseObject`).
* `top` (`PoleStair.top`): the counter's start value, the operand of the first `LDA #` of the staircase object.
* `StairRow(m)` (`PoleStair.StairRow`): `pc(m) = rd → Y(m) < top`. It is a condition on one instruction: the staircase reads inside its table.
* `ResidC(m)` (`PoleStair.ResidC`): the castle's loop of rows (from `CRendLoop` to `ChkCFloor`). It is one of the two places of `PoleOffset.ResidC`.

## The walk (`Theorems/PoleStair.lean`)

It is the walk of round 37 (the offset known at the frame's start, `PoleOffset.startO`, `guardO`) with two changes:

* the split `spS`: at `rd`, `Y` into its values below `top`. It covers every machine that meets `StairRow` (`cov_spS`, part e's `SideAcross.CovH` with a condition). Elsewhere the split is `SideLoop.spL`, as before;
* the test `okS`: at each store through an index or a pointer but the parser's store, the store misses `ctl` (`PoleNear.missT`) or it is in the castle's loop. The store of `RenderUnderPart` is no longer let through.

On the ROM the search has no failure and the table has 63,946 states. The search takes 12 s and the check `PoleStair.sCheck` 15 s natively (`pole-keep stair-check`).

## What it proves

`stair_frame`: a frame `m` in control that starts with `InvS(m)`, whose instructions meet `CleanK` of `guardE`, `KeepB` and `StairRow`. For each `k`:

```
(∀ j < k, ¬CtlStore(trace(m, j)))  ∧  frame(trace(m, k)) = frame(m)  ∧  pc(trace(m, k)) ≠ store  ∧  ¬ResidC(trace(m, k))
    →  NoW(ctl, trace(m, k))
```

`stair_frames`: the same on every frame `n < ix g` that starts with `InvS` and whose instructions meet `StairRow`.

`PoleJoin.Run.ctlR`: on every frame `n` with `n + 1 < ix g`, at every instruction of the frame, `CtlR`:

* at the parser's store, from `PoleBcol.frames_bcol`;
* in the castle's loop, from `ctlKeep`;
* elsewhere from `stair_frames`, with `InvS` from `invS_frames` and `StairRow` from the field `stairRow`.

## The fields

Narrowed (it asks less than before):

```
ctlKeep :  ∀ n, n + 1 < ix g → ∀ k,  ResidC(trace(all n, k))  →  CtlR(trace(all n, k))
```

Round 37 asked `(PoleOffset.ResidC(trace(all n, k)) ∨ (¬InvS(all n) ∧ PoleNear.ResidC(trace(all n, k)))) → CtlR(trace(all n, k))`.

New (one instruction):

```
stairRow :  ∀ n, n + 1 < ix g → ∀ k,  StairRow(trace(all n, k))
```

`stairRow` is not weaker than the part of the old `ctlKeep` at `RenderUnderPart`. On a run whose staircase reads out of its table at an index that does not give the row of `ctl`, the old field held there and `stairRow` does not. No such run was measured.

## Why not an invariant of the counter

The counter's range at control and a frame that keeps it would give `stairRow`. But no range of the counter alone is kept by every frame. At 0, a column of the staircase gives 255, then 254, …. Whether that happens depends on the length of each staircase in the area's data: a staircase no longer than its table ends its counter at 0 or more. The walk of one frame does not know which object of the area's data it draws. Such a proof needs facts of the area's data: its pointer and the parser's offsets kept across the frames above ground.

## Signatures

* `PoleJoin.Run.ctlR` and `PoleJoin.Run.ctl6` take `(hcY) (hwb) (hmap)` (the types above) after `hIB`.
* `PoleParserRun.invJ_run`, `inv_run`, `colMono_run`, `colEdge_run`, `tilesCol_run` take `(hcY) (hwb) (hmap)` after `hIB`. `tilesCol_route` takes them after `htop`, at `R.pole.seq 0`.
* The private `route_1_1` passes `PoleTileKeep.keepY_of_Z pole_check_z`, the map and the two bytes at control (`PoleTileCtl.colMap₀`, `PoleTileCtl.watch₀`, which it already had). It still concludes `1748 + j ≤ L`.
* `PoleNear.nCheck` is now the check of this page and that of [`PoleUncut`](f-6-17-22-PoleUncut.md), defined in `PoleUncut`. `PoleOffset.oCheck` is no part of it.

## Measured

`pole-keep parser FM2 96` (the TAS, random runs from 900 to 1089, random runs from the first control; the frames that start in control):

| | TAS | random 900–1089 | random from the first control |
|---|---|---|---|
| frames that start in control | 719 | 14,318 | 25,980 |
| the staircase's reads of its table, above ground | 6 | 56 | 0 |
| of them with `StairRow` false | 0 | 0 | 0 |
| the indices read | 0 to 5 | 0 to 4 | none |
| most reads in one frame | 1 | 1 | 0 |
| the counter 0 when the staircase lowers it | 0 | 0 | 0 |
| the counter at the frame starts above ground | 0 to 6 | 0 to 5 | 0 |
| stores of `RenderUnderPart`; the largest row there | 77; 12 | 548; 10 | 170; 10 |
| instructions where round 37's `ctlKeep` was asked | 352 | 3,738 | 170 |
| instructions where the narrowed `ctlKeep` is asked | 275 | 3,190 | 0 |
| of them where it is false | 0 | 0 | 0 |

## What is not proved

* `ctlKeep` in the castle's loop of rows: the loop starts at a row from the castle object's data. Round 41: proved, and the field is gone ([the castle's loop of rows misses the screen buffers' control byte](f-6-17-24-PoleCastle.md)).
* `stairRow`: it needs the staircases' lengths in the area's data.

**Files.** `Theorems/PoleStair.lean` (new); `Theorems/PoleOffset.lean` (the definition of `PoleNear.nCheck` moved out); `Theorems/PoleJoin.lean` (`ctlKeep`, `stairRow`, `Run.ctlR`, `Run.ctl6`); `Theorems/PoleParserRun.lean` (the three hypotheses); `Smbrta/Syms.lean`, `tools/smb-symbols.txt` (the symbol `StaircaseObject`); `Main.lean` (the private route passes the three facts, `pole-keep stair-check`, `stair-search`, `stair-try`, the counters of `pole-keep parser`).
