[← Back](README.md) | [English](f-6-17-23-PoleFloor.md) | [Japanese](f-6-17-23-PoleFloor-ja.md)

# The floor after the scroll handler on the touch's frame

Up to round 38 the field `tilesCol` asked, on the touch's frame, right after a read of the side check with his page two or more before the pole's, at the pole's column, that the area parser's column at the frame's start had not come to the pole's column (`PoleSlot.TileSlotC`, [the slot of the area parser](f-6-17-14-PoleSlot.md)). This round proves it. The field is gone, and no field is added.

## Why the field was there

The walk of the touch's frame ([the pole's tiles at the touch](f-6-17-14-PoleSlot.md)) shows that a touch needs his position in the pole's range: it takes him left of the range at the end of the move and shows that the routine byte does not become the pole's. Far from the pole it did not know where the side check reads. So at a read with his page two or more before the pole's, at the pole's column, it could not exclude a pole's tile, unless the parser had not yet drawn the pole's column.

## The two cases

Write `c₀` for the parser's column at the start of the touch's frame (16 a page), `colP = 16·pg + col` for the pole's column, and `e₀` for the screen's left edge at the frame's start, in px.

* `c₀ < colP`: this is the conclusion of `TileSlotC`, so `TileSlotC` holds at every instruction. The walk of round 33 gives the range.
* `colP ≤ c₀`: the parser's invariant (`16·c₀ ≤ e₀ + 384`, [the area parser on the route's frames](f-6-17-10-PoleParserRun.md)) gives `e₀ ≥ lo`, with the floor `lo = 16·colP − 384`. The clamp at the end of the scroll handler keeps him at or right of the left edge, and the edge does not go back. So right after the scroll handler's call his pixel is at least `lo` (`floor_at`). A new walk of the touch's frame starts from that floor and asks nothing of the reads far from the pole.

## The floor on a real frame (`floor_at`)

A frame `m` in control that comes to the player's routine and to the scroll handler `Q`, with the right edge 255 px right of the left edge (mod 2¹⁶) at its start and `left16(m) + 384 < 65280`. Then at every instruction `j` of the frame at the instruction after the scroll handler's call:

```
left16(m)  ≤  pixel16(trace(m, j))
```

The proof:

* the frame keeps the edges' bytes from its start to `Q` (`keep_q0`: the walk of `EdgeStep.keep_q` with no cut at the stores of the routine, the mode or the task; the touch's frame has such a store, after `Q`);
* the scroll's part keeps the right edge's relation (`RightEdge.scroll_rel`); the routine of the offscreen bits and the clamp leave him at the left edge or at most 255 px right of it (`ClampSide.clamp_end`, `ClampSide.left_of`); the return keeps the RAM (`SurfaceFrames.ret_step`);
* the whole call keeps the left edge or moves it right by `Y ≤ X` (`ScrollRule.scroll_call`);
* both ways come to the instruction after the call, and the frame comes there once (`r_once`: the two walks of `SubsOnce` with that instruction in place of the scroll handler). So at that instruction his pixel is at least the left edge there, and that edge is at least `e₀`.

`PoleParserRun.floor_run` puts it on the touch's frame of the route: the frame starts in control with the right edge's relation (`OnFrames.relAll`, `OnFrames.edgeLag`) and the edge below 64,896 px (`OnFrames.readAllB` with the number on the ROM). With `colP ≤ c₀` and the parser's invariant this gives `lo ≤ px` there (`PoleFloor.FloorAt`).

## The floor walk (`PoleFloor.floorCheck`)

It is the walk of round 25 (`PoleTileKeep.walkZ`) with these changes:

* right after the scroll handler's call, the position is met with the pieces of the positions from `lo` on (`floorSplit`: his pixel on the page of `lo` in a few pieces from the pixel of `lo` on, or a later page);
* at the push's addition to his pixel (`ImpedePlayerMove`) the pixel is split into its values, so the push keeps the page known;
* at the side check's addition of his pixel, with the page at most two before the pole's, the pixel is split into its values; right after the read it is set back to the floor's piece that holds it (the state then knows less, which is safe);
* a test right after each read of the side check (`readLow`): the page is known to be at most one before the pole's, or it is known to be at most two before it and the place of the read is known and not in the pole's column.

So no read of the side check is two or more pages before the pole's with the place not known: the walk needs no condition on the reads far from the pole. Right after such a read the byte is not a pole's tile, from the map of the frame's start (`tileRead_afterL`).

On the ROM the search has no failure; the table has 738,319 states (the walk of round 33: 498,138), 15.9 million steps; the search takes 109 s and the check with its search 164 s natively, 5.3 GB (`pole-keep floor report`, `pole-keep floor check`). A first try that kept the pixel's value after the read grew past 6 GB and was stopped.

## What it proves

* `no_write_frameZL`: as `PoleTileKeep.no_write_frameZ`, with the floor right after the scroll handler's call (`FloorAt`) in place of `TileCol`.
* `inRange_of_frameZL`: a touch with the floor needs his position at the end of the move in the pole's range.
* `PoleJoin.Run.inRange` (same signature): by the two cases above.

Other new proved facts: `keep_q0`, `r_once`, `floor_at`, `cov_floor`, `cov_zoneTL`, `tileRead_afterL`.

## The field

Removed:

```
tilesCol :  ∀ n, WriteStep(fm g, n) → ∀ j ≤ n,
  pc = read + 2  →  save ∈ idx  →  page + 1 < pg  →  onCol(readAt)  →  c₀ < colP
```

Added: none.

`PoleJoin.Run.TileColAll` (a theorem from the checks and the rows of the change, `PoleParserRun.tilesCol_run`) has two more parts: the floor on the touch's frame when `colP ≤ c₀` (`floor_run`), and `floorCheck`.

Signatures:

* `PoleParserRun.tilesCol_run` and `tilesCol_route` take four more arguments at the end: `(hsub : SubsOnce.subsCheck sy m0 = true) (hq0 : PoleFloor.qCheck0 sy m0 v = true) (hro : PoleFloor.rOnceCheck sy m0 = true) (hcF : PoleFloor.floorCheck sy m0 = true)`.
* `PoleJoin.Run.inRange` and `route_1_1`: unchanged.

Three new private proofs in `Proof.PoleFloor`: `pole_floor_check : floorCheck sy ctx = true`, `pole_floor_q0 : qCheck0 sy ctx 1 = true` (1.5 s natively), `pole_floor_once : rOnceCheck sy ctx = true` (3 s natively).

## Measured

`pole-keep parser FM2 96` (the frames that start in control):

| | TAS | random 900–1089 | random from the first control |
|---|---|---|---|
| visits of the instruction after the scroll handler's call | 719 | 10,086 | 18,682 |
| most visits in one frame | 1 | 1 | 1 |
| least (his pixel there − the left edge of the frame's start) | 23 px | 0 px | 0 px |
| of them below 0 (`floor_at` false) | 0 | 0 | 0 |
| visits in frames where the parser's column has come to the pole's | 103 | 6,830 | 0 |
| of them below the floor (`FloorAt` false) | 0 | 0 | 0 |
| side reads at the pole's column with his page three or more before the pole's | 75 | 0 | 3,376 |
| of them in frames where the parser's column has come to the pole's | 0 | 0 | 0 |
| side reads at the pole's column with his page two before the pole's in such frames | 0 | 0 | 0 |

## What is not proved

* `bKeep` at the five stores of `PoleNear.ResidB`, `coinBuf`, `readC`, `bufAll`, `keepB`, `ctlKeep`, `stairRow`: unchanged.
* Build time: the private `Proof.PoleFloor` takes 174 s to 220 s in a full `prove.py` with other jobs on the machine (it holds the floor walk's check).

**Files.** `Theorems/PoleFloor.lean` (new); `Theorems/PoleJoin.lean` (`tilesCol` gone, `Run.TileColAll`, `Run.inRange`); `Theorems/PoleParserRun.lean` (`floor_run`, `tilesCol_run`, `tilesCol_route`); `Main.lean` (`genPoleFloor`, the route's call of `tilesCol_route`, `pole-keep floor report|check|q0|r-once`, the counters of `pole-keep parser`).
