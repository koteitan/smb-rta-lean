[← Back](README.md) | [English](f-6-17-24-PoleCastle.md) | [Japanese](f-6-17-24-PoleCastle-ja.md)

# The castle's loop of rows misses the screen buffers' control byte

Since round 38 the field `ctlKeep` asked one thing only in the castle's loop of rows (`PoleStair.ResidC`: from `CRendLoop` to `ChkCFloor`), on each frame before the touch's frame: no store through an index or a pointer writes the screen buffers' control byte (`PoleCoin.CtlR`; [the staircase's read of its row table](f-6-17-21-PoleStair.md)). The loop stores the rows of a castle's column into the metatile buffer, from the start row up to row 10. A start row of 11 or more would run it over the whole page, and one of its stores would be the control byte.

Part e proves the start row at most 10 at the loop's head (`SideAcross.CastleRow`) on each counted frame before the touch, from the scroll handler's call on ([the area parser's pointer and offsets across frames](e-2-10-3-29-AreaInv.md), `SurfaceFrames.OnFrames.frameInv`, `OnFrames.castleRowAt`). This round uses that row for `ctlKeep`, and the field is gone.

## Words

```
m            = the machine at a frame's start, i its input, trace(k) its k-th instruction
ResidC(x)    := CRendLoop ≤ pc(x) < ChkCFloor                         (the castle's loop of rows)
NoW_c(x)     := no write target t of x's instruction with t < 0x2000 has t mod 2048 = c   (c: the control byte)
CtlR(x)      := (the store is not one that PoleKeepFar.farStore settles) → NoW_c(x)
CastleRow(x) := pc(x) = CRendLoop → X(x) ≤ 10                          (part e's SideAcross.CastleRow)
arrAt        := the first instruction at the player's routine (CtrlKeep.arrAt)
RowAt(m, i)  := (∃ n₀, pc(trace n₀) = PlayerCtrlRoutine ∧ frame(trace n₀) = frame(m))
                → ∀ k n, arrAt ≤ k ≤ n → pc(trace k) = PlayerSubs → frame(trace n) = frame(m) → CastleRow(trace n)
```

## The claims

`PoleCastle.ctl_frame`. A frame from `m` that starts in control (`FrameKeep.StartK`), whose instructions meet `CleanK` of `FrameKeep.guardE` and write neither the routine, nor the mode, nor the task by their addresses, that starts with the area's values `AreaOK v` and with `SideAcross.FactsAt`, and with `RowAt(m, i)`:

```
∀ k,  frame(trace k) = frame(m)  →  ResidC(trace k)  →  NoW_c(trace k)
```

`PoleCastle.castle_all`. On the frames of part e's `OnFrames` with `AreaRun`, every frame before the touch's frame, counted or not, has the row:

```
∀ n,  n + 1 < ix g  →  RowAt(all n, inp n)
```

The checks on the ROM are `PoleCastle.xCheck sy m0 v` and part e's `SideAcross.check sy m0 v` (in `AreaRun`). Axioms of the new theorems: `propext`, `Classical.choice`, `Quot.sound`.

## The proof

`ctl_frame` has three walks:

1. **To the player's routine** (`preCheck`, first walk). The walk of `SubsOnce` from the frame's start, with a test at each state (`walkT`, `run_T`): the `pc` is not in the castle's loop and not at the scroll handler's call (`tpA`). Its table is a search of its own up to the player's routine (`s0Search`). So before the first arrival at the routine no instruction is in the loop or at the scroll handler's call. A frame that never comes to the routine has no instruction in the loop at all.
2. **To the scroll handler's call** (`preCheck`, second walk). The same walk on the table of `SubsOnce`, up to the first arrival at `PlayerSubs`, with the test: not in the castle's loop (`tpS`). So no instruction before the first arrival at the scroll handler's call is in the loop.
3. **From the scroll handler's call to the frame's end** (`castleCheck`, `castle_frameX`). The walk of part e's `SideAcross.near_sideA` (its table, and its split of `X` at the loop's head into the values 0 to 10 by `CastleRow`), with the test `okX`: in the castle's loop the store's target misses the control byte (`PoleNear.missT`). The loop's store adds the row to the metatile buffer's address, so with the row at most 10 the test holds there.

`castle_all` puts each frame `n` between two counted frames (`locate`: `ix(j − 1) ≤ n < ix j`):

* if `n + 1 < ix j`, the frame is not counted, and it does not come to the player's routine (`OnFrames.lagNo`), so `RowAt` holds with nothing to show;
* if `n + 1 = ix j`, it is the counted frame `j < g`. It starts with `AreaInv.Inv` (`OnFrames.invAll`, `OnFrames.invLag`), so part e's walk gives the row from the scroll handler's call on (`OnFrames.frameInv`), and the frame comes to that call once after the arrival (`GuardE.subs_onceE`). This is the proof of `OnFrames.castleRowAt`, which has one more premise that it does not use.

`PoleJoin.Run.ctlR`: at an instruction of the castle's loop of frame `n`, `ctl_frame` with `castle_all`.

## The field

Removed:

```
ctlKeep : ∀ n, n + 1 < ix g → ∀ k, ResidC(tr k) → CtlR(tr k)
```

No field is added. `stairRow` is unchanged (in full, `PoleStair.StairRow`): part e's `AreaRun.stair` uses it.

Signatures:

* `PoleJoin.Run.ctlR` and `PoleJoin.Run.ctl6` take after `hmap`: `(hck : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} (Ar : SurfaceFrames.AreaRun sy m0 R.keep.toFrames v) (hcX : PoleCastle.xCheck sy m0 v = true)`.
* `PoleParserRun.invJ_run`, `inv_run`, `colMono_run`, `colEdge_run` take `(hcX : PoleCastle.xCheck sy m0 v = true)` after `hmap`; `tilesCol_run` and `tilesCol_route` after `hcF`. They give `hck` and `Ar` from `Nm.ctrl` and their `AreaRun`.
* `route_1_1` and `PoleJoin.Run.bNoW`: unchanged.
* New private proof: `Proof.PoleCastle.pole_castle_check : PoleCastle.xCheck sy ctx 1 = true`.

No cycle: `AreaRun` comes from `OnFrames.areaRun` with `SideAcross.FactsAt` (from `bNoW`, `bKeep`, `keepB`, `bufAll`) and `stairRow`; it does not use `Run.ctlR`.

## Measured

On the ROM (natively, area type 1):

| check | result | time, memory |
|---|---|---|
| the walk to the player's routine (239 states) and the walk to the scroll handler's call (378 states), `pole-keep castle pre` | both true | 0.08 s |
| the search of the castle walk with `okX` (the table of `SideAcross`), `pole-keep castle search` | 0 failures, 53,298 keys | 13 s, 0.43 GB |
| `xCheck`, `pole-keep castle check` | true | 13.9 s, 0.51 GB |
| the private `Proof.PoleCastle` in a full `prove.py` | built | 23 s |

Round 40's walk for the same loop (on the table of `AreaCastle`, not merged) had 141,699 keys and took 28 s to 41 s.

`pole-keep parser FM2 96` (exit 0; frames that start in control):

| | TAS | random 900–1089 | random from the first control |
|---|---|---|---|
| frames that start in control | 719 | 14,318 | 25,980 |
| instructions of the castle's loop of rows (where `ctlKeep` was asked) | 275 | 3,190 | 0 |
| of them with `CtlR` false | 0 | 0 | 0 |

The other checks of the brief (`pole-frame-check`, `pole-rule-check`, `pole-read-check`, `pole-height-check`, `pole-far-check`, `pole-keep check`, `search`, `ctl`, `coin`, `bcol`, `near-check`, `offset-check`, `stair-check`, `uncut-check`, `floor check`, `floor q0`, `floor r-once`, `castle pre`, `castle search`, `castle check`, and `route-check` on the movie and from frame 1089) ran on the same binary and ended with exit 0. No guard changed, so `keep-frames-check` and `up-clean-u` were not run.

## What is not proved

* `stairRow` (the staircase reads inside its row table): it needs a fact across frames ([the staircase's read of its row table](f-6-17-21-PoleStair.md)).
* `bKeep` at the stores of `PoleNear.ResidB`, `coinBuf`, `readC`, `bufAll`, `keepB`: unchanged.

**Files.** `Theorems/PoleCastle.lean` (new); `Theorems/PoleJoin.lean` (`ctlKeep` removed, `Run.ctlR`, `Run.ctl6`); `Theorems/PoleParserRun.lean` (the six theorems above); `Main.lean` (`genPoleCastle`, the route's call of `tilesCol_route`, `pole-keep castle`).
