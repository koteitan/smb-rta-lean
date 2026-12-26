[← Back](README.md) | [English](f-6-17-32-PoleEToBGRead.md) | [Japanese](f-6-17-32-PoleEToBGRead-ja.md)

# The blank block under an enemy misses the block buffer's column at every row, if the column is below 32 where the enemy's block is read

When an enemy stands on a block that the player has just bumped from below, `HandleEToBGCollision` writes a blank metatile into the block buffers through the pointer of the enemy's block (`STA (zp),Y`). Round 48 ([1-1-f-6-17-31](f-6-17-31-PoleEToBG.md)) settled this store except where its row `Y` is the row of `B` in the second block buffer. There the field `bKeep` stayed asked.

The code excludes that row in two ways, and round 48 named both. This round follows the second one. The store runs only when the metatile that `BlockBufferCollision` read through the same pointer and the same row is the blank metatile of a bumped block. If the target were `B` (`BlockBufferColumnPos`), that read would give `B` itself. `B` is below 32, and the blank metatile is not.

The walk of `PoleUpd` does not know `B`. `B` is not among the bytes that its guard protects, and protecting it would ask for what is to be proved (that no store through an index or a pointer writes `B`). So this round adds a one-state field, `rdB`: at that read, where `Y` is the row of `B`, `B` is below 32. With it a second walk settles the store at every row. `bKeep` is no longer asked at this store on a frame that starts with the block objects' offset 0 or 1, before the frame's first store of the routine, the mode or the task.

Also, `bKeep` is now asked only on a frame that starts with the block objects' offset 0 or 1. Every frame up to the touch's frame starts so, by a theorem that does not use `bKeep` (claim 4). So at this store `bKeep` is asked only on the touch's frame, after its first store of the routine, the mode or the task.

## Words

```
tr_n(k)      := trace(all n, inp n, k)              the k-th instruction of frame n
noCtl_n(k)   := ∀ j < k, CtlStore(tr_n j) = false   no store of the routine, the mode or the task by its address before k
InvS(m)      = the block objects' offset is 0 or 1                                          (PoleOffset.InvS)
rd           = the first LDA (zp),Y of BlockBufferCollision after its addition to the height:
               the read of the metatile at the pointer and the row                         (PoleUpd.UP.rd)
eSt          = the first STA (zp),Y of HandleEToBGCollision                                 (PoleUpd.UP.eSt)
rowB         = the row of B in the second block buffer: B − Block_Buffer_2, from the symbols (PoleUpd.UP.rowB)
bLo          = the low byte of Block_Buffer_2, from the symbols                             (PoleUpd.UP.bLo)
B(m)         = the byte BlockBufferColumnPos of m                                           (RAM index PoleUpd.UP.bI = PoleBcol.Bc.bI)
RdB(m)       := pc(m) = rd → Y(m) = rowB → B(m) < 32                                        (PoleUpd.RdB)
NoW_B(m)     = the step of m through an index or a pointer does not write B                 (PoleBcol.NoW)
RowB(m)      := pc(m) = eSt ∧ Y(m) = rowB                                                   (PoleEToBG.RowB)
```

## The walk

The walk of round 48 (the first part of `PoleUpd.dCheck`) stays as it was. A second walk of the whole frame (`PoleUpd.rCheck`, now the last part of `dCheck`) starts from the same two states with the same guard. It differs in three things.

1. **The split** (`PoleUpd.spR`). At `rd`, when `Y` is known to be `rowB`, the walk takes `B`'s byte with its top three bits 0 (`PoleUpd.refB`), and it splits the pointer's low byte into the blocks of known bits of [0, bLo), {bLo} and [bLo + 1, 256) (`PoleUpd.piecesP`). Elsewhere it splits as the first walk (`spE`). The split covers every machine with `RdB` (`PoleUpd.cov_spR`, a `SideAcross.CovH`).
2. **The key** (`PoleUpd.keyR`). From the call before `HandleEToBGCollision` whose next instruction branches to it (the call of `ChkUnderEnemy`, `PoleUpd.UP.rgLo`) up to `eSt`, by the pc or by a return address on the stack (`PoleUpd.inRg`), the key also holds what the state knows of the row byte and, where the row may be `rowB`, which of the three pieces holds the pointer's low byte (`PoleUpd.pieceOf`). So the walk does not join the three pieces between the read and the store.
3. **The test** (`PoleUpd.okR`). At `eSt` it asks `PoleNear.missT` of `B` (the target misses `B` for every state that it allows), at every row. It asks nothing elsewhere.

In the piece {bLo} the target of the read is `B`, so the read gives a byte with its top three bits 0. The comparisons of `ChkForNonSolids` and the comparison with the blank metatile in `HandleEToBGCollision` then come out "not equal" (`TaintRun.aeqTri`: a known bit differs), and the walk does not reach the store from that piece. In the other two pieces the target is not `B`.

`pole-keep upd check`: the first walk: 0 failures, 179,702 keys, search 140 s; the second walk: 0 failures, 181,618 keys (the first walk: 179,702), search 162 s; the check `dCheck` (both walks) 305 s; at most 4.5 GB.

## The claims

**1. The store misses `B` at every row** (`PoleUpd.e_framesR`, `PoleEToBGRead.e_all`; from `PoleUpd.e_frame` and `PoleUpd.ok_prefixR`). With the checks `keepCheckOf` and `dCheck`, `keepB` and `rdB`:

```
∀ n < ix g, InvS(all n) → ∀ k, noCtl_n(k) → frame(tr_n k) = frame(all n) → pc(tr_n k) = eSt → NoW_B(tr_n k)
```

**2. `bKeep` is not asked at the store on those frames** (`PoleEToBGRead.not_asked`). The premise of `bKeep`, `PoleUpd.ResidU`, now reads:

```
ResidU(M,i,k) := ResidH(M,i,k) ∧
  ( (pc ≠ st ∧ pc ≠ vSt ∧ pc ≠ eSt) ∨ ¬InvS(M) ∨ (pc ≠ vSt ∧ pc ≠ eSt ∧ ¬InvU(tr k)) ∨ ∃ j < k, CtlStore(tr j) )
```

Here `pc` is that of `tr k`, `st` is the updater's store and `vSt` the vine's store. So `ResidU(M,i,k) ∧ pc(tr k) = eSt ∧ InvS(M) ∧ noCtl(k) → False`.

**3. It asks no more than round 48's** (`PoleEToBGRead.residU_48`, `PoleEToBGRead.residU48_e`). With `ResidU48` the round 48 premise (the same, and the disjunct `pc = eSt ∧ Y = rowB`): `ResidU → ResidU48`, and `ResidU48 ∧ ¬ResidU → RowB(tr k)`.

**4. `bKeep` is asked only on frames that start with `InvS`** (the field's new premise; `PoleJoin.Run.invS`, `PoleJoin.Run.bNoW`). Every frame up to the touch's frame starts with `InvS`: `PoleOffset.invS_frames` (round 38) gives it from the fields `keepB` and `bufAll`, the check of the walk of the frames with the two bytes and the two bytes and the map at control; it does not use `bKeep`. `Run.bNoW` now takes these three (`hcY`, `hwb`, `hmap`; its three users `Run.ctlR`, `PoleParserRun.tilesCol_run` and `SideAcrossRun.Run.factsK` have them). No frame before the touch's frame has a store of the routine, the mode or the task by its address (`keep.noStore`). So:

```
bKeep asked at (n, k) with pc(tr_n k) = eSt  →  n = ix g − 1 ∧ ∃ j < k, CtlStore(tr_n j)
```

`PoleUpdRun.bNoW_at` uses claim 1: at a place of `PoleHead.ResidH` where `ResidU` does not hold and the pc is `eSt`, by `PoleUpd.e_framesR`; at the other such places by the first walk (`PoleUpd.upd_frames`, unchanged). The theorems of round 48 (`PoleUpd.upd_frames`, `PoleEToBG.e_frames`) keep their statements and do not use `rdB`.

## The fields

* **Narrowed:** `bKeep` (its premise `PoleUpd.ResidU` is narrower). It is not asked at `HandleEToBGCollision`'s store on a frame that starts with `InvS`, before the frame's first store of the routine, the mode or the task, at any row. It asks less than the round 48 field (claim 3).
* **Narrowed:** `bKeep` again: it is asked only on a frame that starts with `InvS` (a new premise `InvS(all n)`; claim 4), at every place.
* **Added:** `rdB` (one state): `∀ n < ix g, ∀ k, noCtl_n(k) → RdB(tr_n k)`.
* **Removed:** none.
* Together they are not weaker than the round 48 field: on a run where `B` is 32 or more at `rd` with `Y = rowB`, `rdB` fails even if the round 48 `bKeep` held.

## Measured

`pole-keep parser FM2 96` (the movie; random inputs from frame 900 to 1089; random inputs from the first control):

| | movie | random 900–1089 | random from control |
|---|---|---|---|
| frame starts above ground | 608 | 14,318 | 25,980 |
| of them without `InvS` (round 37's count: frame starts in control) | 0 | 0 | 0 |
| frames above ground with a store of the routine, the mode or the task | 2 | 14 | 17 |
| instructions after the first such store | 4,205 | 15,892 | 25,472 |
| reads of `BlockBufferCollision` through the pointer (`rd`) on the frames above ground | 5,528 | 80,878 | 144,401 |
| of them with `Y` the row of `B` | 0 | 0 | 0 |
| of them where `rdB` is asked (`Y` the row of `B`, before the frame's first such store) | 0 | 0 | 0 |
| reads at `rd` with `B` 32 or more, at any row | 0 | 0 | 0 |
| `HandleEToBGCollision`'s stores into the block buffers (all instructions of those frames) | 0 | 0 | 0 |
| stores where the round 49 `bKeep` is asked | 0 | 0 | 0 |
| (round 48: stores where `bKeep` is asked) | 0 | 0 | 0 |

So on these runs the store is never reached, not even on the touch's frames after their store of the routine; the read never has `Y` at the row of `B`; and `B` is below 32 at every read.

## What is not proved

* `rdB`. `B` is `BlockBufferColumnPos`. At each frame's start up to the touch's frame `B` is the parser's column mod 32 (`PoleBcol.BInv`, proved by `PoleBcol.frames_bcol` from `BInv` at control and `Run.bNoW`), so it is below 32. Inside a frame the code writes `B` only at the parser's column step (`IncrementColumnPos`: an increment, then an `AND` that keeps it below 32), so `B` is 32 only between those two instructions, and the read `rd` is not between them. Not followed by a proof. The walk of `PoleBcol` knows `B` exactly in each of its 32 pieces: the probe `pole-keep upd rdb` (no part of the proof) finds 3,776 of its states at `rd` (from its 1,505,736 table states and the two starts of each piece), and every one knows `B` below 32. So a test at `rd` in that walk would give `rdB` up to each instruction before which no store through an index or a pointer but the parser's writes `B` (the induction of `PoleUpdRun.joint_frameP`, which would then carry `RdB`, and `PoleUpd.ok_prefixR` asking `RdB` only up to the instruction). It needs the frame to start with `PoleBcol.BInv`; `PoleUpdRun.bNoW_of` also treats frames that start with `InvS` but without `InvU` and `BInv` (the field's `AskedU` side), and there `ResidU` would have to keep the store. This round does not add that test.
* That the store's row is never `rowB` from the height test in `SubtEnemyYPos` (round 48's first reason): the walk keeps no relation between the enemy's height byte and the row, and at the start of `EnemyToBGCollisionDet` the enemy's index `X` is not known in most of the walk's states (6 of the 8 states there in the first walk's table).
* `bKeep` at the store on the touch's frame after its first store of the routine, the mode or the task (the touch sets the routine in the player's code, and the enemies' code runs after it in the frame). A proof needs a walk of the rest of that frame that follows `B` and the pointer (as `PoleUncut` walks with no cut, but with the second walk's split and key). Measured (above): the store is not reached on any frame, the touch's frames after their store of the routine included (2, 14 and 17 such frames, 4,205, 15,892 and 25,472 instructions after the store).
* the rest of round 48's list; `keepA` at the stores of `resAt`; `slots`; `coinBuf`, `readC`, `bufAll`, `keepB`, `stairRow`.

## No cycle

| theorem | fields of `PoleJoin.Run` it uses |
|---|---|
| `PoleUpd.e_framesR`, `PoleEToBGRead.e_all` | `keep.cleanE`, `keepB`, `rdB` |
| `PoleEToBGRead.not_asked`, `residU_48`, `residU48_e` | none |
| `PoleUpd.upd_frames`, `PoleEToBG.e_frames` | `keep.cleanE`, `keepB` (as in round 48) |
| `PoleJoin.Run.invS` (`PoleOffset.invS_frames`) | `keepB`, `bufAll` (not `bKeep`) |
| `PoleUpdRun.bNoW_at`, `bNoW_I`, `jointN`, `joint_frames`, `invU_run`, `askedU_none`, `bNoW_of`; `Run.invUAll`, `Run.askedUNone` | as in round 48, and `rdB` |
| `Run.bNoW` | as in round 48, and `rdB` and `bufAll` (through `Run.invS`) |

**Files.** `Theorems/PoleEToBGRead.lean` (new); `Theorems/PoleUpd.lean` (`UP.rd`, `UP.bLo`, `UP.rgLo`, `UP.bI`, `callBr`, `piecesP`, `refB`, `spR`, `inRg`, `pieceOf`, `keyR`, `okR`, `searchR`, `cfgR`, `rCheck`, `dCheck`, `RdBU`, `RdB`, `mem_lo32`, `cov_spR`, `cov_spRT`, `inv_prefix` (with a premise `H`), `ok_prefixR`, `dCheck_r`, `ResidU`, `of_not_residU`, `notInv_of_residU`, `residU_46`, `e_frame`, `e_framesR`); `Theorems/PoleUpdRun.lean` (`bNoW_at`, `bNoW_I`, `jointN`, `joint_frames`, `invU_run`, `askedU_none`, `bNoW_of`); `Theorems/PoleEToBG.lean` (`asked_e`: now with nothing left); `Theorems/PoleJoin.lean` (the field `rdB`; the field `bKeep` with the premise `InvS`; `Run.invS` (new); `Run.bNoW` with `hcY`, `hwb`, `hmap`; `Run.bKeep3` with `hS`; `Run.invUAll`, `Run.ctlR`); `Theorems/PoleParserRun.lean` (`tilesCol_run`); `Theorems/SideAcrossRun.lean` (`Run.factsK`); `Main.lean` (the parser's round 49 counters, `pole-keep upd places`, `pole-keep upd check`, the probes `pole-keep upd at` and `pole-keep upd rdb`).
