[← Back](README.md) | [English](f-6-17-31-PoleEToBG.md) | [Japanese](f-6-17-31-PoleEToBG-ja.md)

# The blank block under an enemy misses the block buffer's column, unless its row is the column's row

When an enemy stands on a block that the player has just bumped from below, `HandleEToBGCollision` writes a blank metatile into the block buffers. It writes through the pointer of the enemy's block (`STA (zp),Y`). `GetBlockBufferAddr` makes the pointer, and `BlockBufferCollision` makes the row `Y` from the enemy's height. Up to round 46 the field `bKeep` (a store through an index or a pointer does not write the block buffer's column `B`) was asked at this store on every frame.

Now the walk of `PoleUpd` settles this store, except where `Y` is the row of `B`. No field is added. `bKeep` is asked at this store, on a frame that starts with the block objects' offset 0 or 1 and before the frame's first store of the routine, the mode or the task, only where `Y` is the row of `B` in the second block buffer.

## Words

```
tr_n(k)      := trace(all n, inp n, k)              the k-th instruction of frame n
noCtl_n(k)   := ∀ j < k, CtlStore(tr_n j) = false   no store of the routine, the mode or the task by its address before k
InvS(m)      = the block objects' offset is 0 or 1                                         (PoleOffset.InvS)
eSt          = the first STA (zp),Y of HandleEToBGCollision                                (PoleUpd.UP.eSt)
eLd          = the instruction before it, its LDA #                                        (PoleUpd.UP.eLd)
rowB         = the row of B in the second block buffer: B − Block_Buffer_2, from the symbols (PoleUpd.UP.rowB)
RowB(m)      := pc(m) = eSt ∧ Y(m) = rowB                                                  (PoleEToBG.RowB)
NoW_B(m)     = the step of m through an index or a pointer does not write B                (PoleBcol.NoW)
```

## The walk

The walk of `PoleUpd` (`PoleUpd.dCheck`) gets three changes. The walk of `PoleEnemy` does not change.

1. At `eLd`, `Y` is split into its values when at most 4 of its bits are not known (`PoleUpd.spE`). The split covers every machine (`PoleUpd.cov_spE`). So the store at `eSt` has a known row.
2. The table's key also holds what the state knows of bit 7 of the store's pointer's low byte (`PoleUpd.keyU`). A pointer into the first block buffer and a pointer into the second are not joined. Without this, the low byte is known only in one bit after a join, and the store's target can reach `B` from three rows.
3. At `eSt` the walk asks `PoleNear.missT` of `B` (the target misses `B` for every state that it allows), or that `Y` is known to be `rowB` (`PoleUpd.rowOn`). In the second case `bKeep` stays asked.

Measured in round 47 with a probe on the walk with the player's number known (a mode of `pole-keep saved probe4` that is no longer in the program): with only the split, the store fails at `rowB` and at the two rows after it. With the split and the key bit, which this file's walk now has, it fails only at `rowB`, with the pointer in the second block buffer.

`pole-keep upd check` (the walk of this file): 0 failures, 179,702 keys (round 46: 141,179), search 164 s, check `dCheck` 154 s, at most 4.5 GB.

## The claims

**1. The store misses `B` off `rowB`** (`PoleEToBG.e_frames`; from `PoleUpd.upd_frames`). With the checks `keepCheckOf` and `dCheck`, and `keepB`:

```
∀ n < ix g, InvS(all n) → ∀ k, noCtl_n(k) → frame(tr_n k) = frame(all n) → pc(tr_n k) = eSt → ¬ RowB(tr_n k) → NoW_B(tr_n k)
```

**2. Where `bKeep` stays asked at the store** (`PoleEToBG.asked_e`). The premise of `bKeep`, `PoleUpd.ResidU`, now reads:

```
ResidU(M,i,k) := ResidH(M,i,k) ∧
  ( (pc ≠ st ∧ pc ≠ vSt ∧ pc ≠ eSt) ∨ ¬InvS(M) ∨ (pc ≠ vSt ∧ pc ≠ eSt ∧ ¬InvU(tr k)) ∨ (pc = eSt ∧ Y = rowB) ∨ ∃ j < k, CtlStore(tr j) )
```

Here `pc` and `Y` are those of `tr k`, `st` is the updater's store and `vSt` the vine's store. So `ResidU(M,i,k) ∧ pc(tr k) = eSt ∧ InvS(M) ∧ noCtl(k) → RowB(tr k)`.

Round 49 ([1-1-f-6-17-32](f-6-17-32-PoleEToBGRead.md)): `ResidU` no longer has the disjunct `pc = eSt ∧ Y = rowB`, and `asked_e` holds with no place left (`PoleEToBGRead.not_asked`); this round's `ResidU` is round 49's `PoleEToBGRead.ResidU48`.

**3. It asks no more than round 46's** (`PoleEToBG.residU_le`, `PoleUpd.residU_46`). The check shows `eSt ≠ st` and `eSt ≠ vSt` (`PoleUpd.dCheck_e`). Away from `eSt` the new `ResidU` is the old one, and at `eSt` the old one held everywhere.

`PoleUpdRun.bNoW_at` uses claim 1 through `PoleUpd.upd_frames`: at a place of `PoleHead.ResidH` where `ResidU` does not hold, the place is the updater's store with `InvU`, the vine's store, or `eSt` with `Y ≠ rowB` (`PoleUpd.of_not_residU`). `PoleUpd.dCheck` now also asks that `eSt` is none of the updater's store, the vine's store, the head's two stores and the parser's store of a column (`dCheck_e`).

## The fields

* **Narrowed:** `bKeep` (its premise `PoleUpd.ResidU` is narrower). It is not asked at `HandleEToBGCollision`'s store on a frame that starts with `InvS`, before the frame's first store of the routine, the mode or the task, where `Y ≠ rowB`. It asks less than the round 46 field (claim 3).
* **Added:** none. **Removed:** none.

## Measured

`pole-keep parser FM2 96` (the movie; random inputs from frame 900 to 1089; random inputs from the first control):

| | movie | random 900–1089 | random from control |
|---|---|---|---|
| `HandleEToBGCollision`'s stores into the block buffers above ground | 0 | 0 | 0 |
| of them with `Y = rowB` | 0 | 0 | 0 |
| stores where the round 48 `bKeep` is asked | 0 | 0 | 0 |
| of them writing `B` | 0 | 0 | 0 |

## What is not proved

* That `Y ≠ rowB` at `eSt`. The code excludes it: before `BlockBufferCollision` makes the row from the enemy's height byte, `SubtEnemyYPos` adds a constant to the same byte and compares the sum with another constant, and the enemy's code goes on to the block's check only when the sum is not smaller. Between that test and the store, nothing writes the height byte. This leaves `Y` at a row of the block buffer above `rowB`, or at the row just above the buffer's first row, so never at `rowB` (read from the code; measured on the movie: every one of the 10,745 entries of `HandleEToBGCollision` came this way, and nothing wrote the height byte on the way). The walk does not follow this: its addition of a byte that is not wholly known gives an unknown byte (`TaintRun.aadc`), so it does not keep the test's result to the row's computation.
* A second reason in the code, also not followed by the walk: the store runs only when the metatile that `BlockBufferCollision` read through the same pointer and row is the bumped block's blank metatile. If the target were `B`, that read gives the value of `B`, which is the parser's column mod 32 at the frame's start (`PoleBcol.BInv`) and at most 32 inside the frame, and that is not this metatile.
* `bKeep` at the store on a frame that does not start with `InvS` or after the frame's first such store, and the rest of round 46's list; `keepA` at the stores of `resAt`; `slots`; `coinBuf`, `readC`, `bufAll`, `keepB`, `stairRow`.

## No cycle

| theorem | fields of `PoleJoin.Run` it uses |
|---|---|
| `PoleEToBG.e_frames`, `PoleUpd.upd_frames` | `keep.cleanE`, `keepB` |
| `PoleEToBG.asked_e`, `PoleEToBG.residU_le` | none |
| `PoleUpdRun.bNoW_at`, `Run.bNoW` | as in round 46 |

**Files.** `Theorems/PoleEToBG.lean` (new); `Theorems/PoleUpd.lean` (`UP.eSt`, `UP.eLd`, `UP.eZ`, `UP.rowB`, `spE`, `bit7`, `keyU`, `rowOn`, `residU`, `okU`, `searchD`, `cfgD`, `dCheck`, `cov_spE`, `y_of_rowOn`, `cov_spET`, `dCheck_e`, `ResidU`, `of_not_residU`, `notInv_of_residU`, `residU_46`, `upd_frame`, `upd_frames`); `Theorems/PoleUpdRun.lean` (`bNoW_at`, `bNoW_I`); `Theorems/PoleJoin.lean` (the comment of `bKeep`); `Main.lean` (the parser's round 48 counters, `pole-keep upd places`, the probe `pole-keep enemy idprobe`).
