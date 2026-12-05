[← Back](README.md) | [English](f-6-17-26-PoleUpd.md) | [Japanese](f-6-17-26-PoleUpd-ja.md)

# The block objects' store into the block buffers misses the block buffer's column

Since round 42 the field `bKeep` is asked at the stores through a pointer (`STA (zp),Y`) of `PoleHead.ResidH` ([the head's stores](f-6-17-25-PoleHead.md)): such a store does not write the block buffer's column `B` (`PoleBcol.BcR`). On real runs the only one of them that runs above ground is the store of `BlockObjMT_Updater`. It writes the metatile of a block object (a bumped block, or a brick's chunks) into the block buffers when the object's flag asks it. Its pointer and row are not made on that frame: the head's collision with a block (`PlayerHeadCollision`) saves them, for each of the two block objects, as two bytes (the pointer's low byte and the row), and the updater reads them on the same frame (a brick) or on a later frame (when the bounce ends).

This round proves the updater's store with an invariant across frames on the four saved bytes. On a frame that starts with the block objects' offset 0 or 1 (`PoleOffset.InvS`), before the frame's first store of the routine, the mode or the task by its address, where the saved bytes have allowed values (`PoleUpd.InvU`), the store does not write `B`, and the field is no longer asked there. `InvU` holds at control (from the rows of the change), and every step keeps it if no store through an index or a pointer but the head's two saves writes a saved byte (`PoleUpd.KeepU`). That last condition is not proved.

## Words

```
m            = the machine at a frame's start, i its input, tr(k) := trace(m, i, k) its k-th instruction
yS(x), lS(x) = the saved row and the saved low byte of block object x ∈ {0, 1}   (RAM bytes read from the updater's two loads)
rB           = the row of B in the second block buffer: B − the second block buffer's start = 208 (13 rows of 16 px)
Rows         := [0, rB − 16] ∪ [rB + 16, 255]          (a row not within 15 of rB)
Lows         := [b₁, b₁ + 15] ∪ [b₂, b₂ + 15]           (bᵢ = the low byte of block buffer i: the first 16 columns of its first row)
InvU(m)      := ∀ x < 2,  yS(x) ∈ Rows ∧ lS(x) ∈ Lows                                        (PoleUpd.InvU)
uSt          := the updater's store: the first STA (zp),Y of BlockObjMT_Updater
saves        := the head's two saves: PlayerHeadCollision's STA abs,X to yS and to lS
KeepU(x)     := (PoleKeepFar.farStore of the saved bytes is false) → pc(x) ∉ saves →
                no target t of x's store through an index or a pointer with t < 0x2000 has t mod 2048 a saved byte      (PoleUpd.KeepU)
ResidH(m, i, k) := round 42's places                                                         (PoleHead.ResidH)
ResidU(m, i, k) := ResidH(m, i, k) ∧ (pc(tr k) ≠ uSt ∨ ¬ InvS(m) ∨ ¬ InvU(tr k) ∨ ∃ j, j < k ∧ CtlStore(tr j))   (PoleUpd.ResidU)
residU(pc, op)  := residH(pc, op) ∧ pc ≠ uSt
```

`B` is the byte right after the second block buffer, so the updater's target `256·hi + lS(x) + yS(x)` (with the high byte that the updater sets) is `B` only when `lS(x) + yS(x) = b₂ + rB`. With `InvU` this sum is at most `b₂ + 15 + rB − 16` or at least `b₂ + rB + 16`, or below `b₁ + 15 + 255 < b₂ + rB`.

## The claims

`PoleUpd.upd_frame`. A frame from `m` that starts in control (`FrameKeep.StartK`) and with `InvS(m)`, whose instructions meet `CleanK` of `FrameKeep.guardE` (the field `keep.cleanE`) and `PoleTileKeep.KeepB` (from the field `keepB`):

```
(1)  InvU(m) → ∀ d,  (∀ j < d, ¬ CtlStore(tr j)) → (∀ j < d, KeepU(tr j)) → InvU(tr d)
(2)  ∀ k,  (∀ j < k, ¬ CtlStore(tr j)) → frame(tr k) = frame(m) → pc(tr k) ≠ the parser's store
          → residU(pc(tr k), op(tr k)) = false → (pc(tr k) ≠ uSt ∨ InvU(tr k)) → NoW_B(tr k)
```

`PoleUpd.inv_frame`: a frame with `InvS(m)`, `InvU(m)`, `KeepU` at every instruction and no `CtlStore` ends with `InvU`. `PoleUpd.upd_frames` is `upd_frame` on every frame `n < ix g` of `FrameKeep.Frames` that starts with `InvS`. `PoleUpd.invU_frames`: if `InvU(seq 0)`, every frame starts with `InvS`, and the instructions of the frames before the touch's frame meet `KeepU`, then every frame `n < ix g` starts with `InvU` (no frame before the touch's frame has a `CtlStore`: `Frames.noStore`). `PoleUpd.invU_all`: then also each instruction up to its frame's first `CtlStore`, when `KeepU` holds on the instructions before it.

`PoleUpdCtl.invU₀`: the machine at control above ground has `InvU`, on a real run of the route, from the rows of the change out of the side pipe (as `PoleTileCtl.watch₀`; the check `PoleUpdCtl.invCheckK`, private proof `Proof.PoleUpdCtl.pole_upd_rows`).

`PoleJoin.Run.bNoW` (same signature): at an instruction of `ResidB`, the field `bKeep` where `ResidU` holds; at the head's two stores away from `ResidH` and at the updater's store away from `ResidU` the walk of this file (`upd_frames`); away from `ResidB` the walk of `PoleUncut`, as before. `PoleJoin.Run.invUAll`: `InvU` at each instruction up to the frame's first `CtlStore`, from `InvU` at control (`hU0`), `KeepU` on every instruction (`hK`) and the hypotheses of `PoleOffset.invS_frames` (`hcY`, `hwb`, `hmap`). With it `ResidU` asks nothing at the updater's store before the touch's first `CtlStore`.

## The proof

The walk is that of `PoleHead` (round 42: `PoleOffset.guardO`, `PoleOffset.startO`, the split `PoleHead.spH` of his height, size and crouching flag, the table's key `PoleHead.keyH`), with three more parts:

* the split `spU`: at the updater's two loads (`LDA abs,X` of the saved low byte and of the saved row), `X` is split into its values and the byte that the load reads into the blocks of known bits between the ends of its allowed ranges. Every piece is all inside or all outside the allowed values. It covers every machine (`cov_spU`), with no hypothesis on the machine.
* at the updater's store the test asks `PoleNear.missT` of `B` (every target that the state allows misses `B`), or that a saved byte of the state has no allowed value (`outB`; then the machine does not have `InvU`: `not_inv_of_outB`). With the in-range pieces of the pointer's low byte and the row, the range of the targets misses `B`.
* at every state the test `okW` asks of the saved bytes: the step writes none of them (`StepWrites.keepOK`), or the instruction is a store through an index or a pointer but the head's two saves (`KeepU` asks those of the machine), or, with `X` split into its values, every successor (`FrameKeep.kstep`) has only allowed values in each saved byte that the step may write. So a step keeps `InvU` when its instruction meets `KeepU` (`okW_spec`, with `AfterKeep.s_kstepL`, `StepWrites.keep_step`, `PoleKeepFar.far_locs`).

`inv_prefix` carries a property of machines along the walk of a frame (the induction of `PoleStair.ok_prefixH` with the property): each step from a covered state whose test holds keeps it. With `InvU` and `KeepU` it gives (1); (2) is the test at the instruction. `upd_frame` with `PipeEntryRule.frame_trace` gives `inv_frame`, and `invU_frames` is the induction over the frames with `Frames.next`.

The check `PoleUpd.dCheck` also asks that the saved bytes are past the stack and that the updater's store is not one of the head's two stores. From this round `PoleNear.nCheck = sCheck ∧ uCheck ∧ dCheck` (`nCheck_s`, `nCheck_u`, `nCheck_d`, `nCheck_of`, now in `PoleUpd`): the walk of `PoleUpd` proves all that `PoleHead.hCheck` proved, so `hCheck` is no longer a part of it and `Proof.PoleHead` is no longer generated.

## The field

Narrowed (it asks less than round 42's field: `PoleUpd.residU_old`):

```
bKeep : ∀ n, n < ix g → ∀ k, ResidU(seq(a + n), inp(a + n), k) → BcR(tr k)        (round 42: ResidH(…) → BcR(tr k))
```

No field is added or removed. `KeepU` is a hypothesis of `invU_frames`, `invU_all` and `Run.invUAll` only, not a field. At the updater's store the field is still asked on a frame that does not start with `InvS`, after the frame's first store of the routine, the mode or the task, and where the machine does not have `InvU`. `Run.bNoW` cannot take the hypotheses of `PoleOffset.invS_frames` and of `invU_all` (part e's `SideAcrossRun` uses its signature), so these parts stay in the field; on the route the first two are as in round 42, and the third is empty when `KeepU` holds (`Run.invUAll`).

Why `KeepU` is not proved: asked of the walk at every store, it fails at 22 places. All are stores through an index or a pointer whose index the walk of one frame does not know: the stores into the two screen buffers (the index is the buffer's offset, a byte that lives across frames), into the enemies' tables of the same page of RAM (the index is the enemy's slot), and four stores through a pointer (the vine's, `ErACM`'s, `HandleEToBGCollision`'s and one more) where the abstract address of `STA (zp),Y` is known only when the pointer is known. It is the same kind of fact as the field `keepB` for the block objects' offset, a byte of the same page of RAM.

Signatures: `route_1_1`, `Run.bNoW`, `Run.ctlR`, `Run.ctl6` unchanged. New private proofs `Proof.PoleUpd.pole_upd_walk : PoleUpd.dCheck sy ctx = true` and `Proof.PoleUpdCtl.pole_upd_rows`; `Proof.PoleNear` proves `nCheck` from `pole_near_su` and `pole_upd_walk`.

## Measured

On the ROM (natively):

| check | result | time, memory |
|---|---|---|
| the search of the walk (`pole-keep upd check`) | 0 failures, 141,181 keys | 51 s (95 s under more load) |
| `dCheck` (`pole-keep upd check`) | true | 60 s (108 s under more load); 4.3 GB for search and check; round 42's `hCheck` in the same run: 58 s |
| the same walk with a bound of 192 px on the rows | 8 failures, at the head's save of the row (rows 224 and 240 px in states with a size above 1) | |
| the same walk with `okW` asked at every store too | 3,102 failures at 22 places (the stores of the table above) | 142 s, 2.0 GB |
| `invCheckK` on the rows of the change (`pole-keep upd rows`) | true: 4 states with control, the saved bytes known 0 there | 19 s for the check (35 s with the rows, under more load) |
| the private `Proof.PoleUpd` in a full `prove.py` | built | 153 s (three `prove.py` on the machine; the search and check of the program: 95 s and 108 s) |
| the private `Proof.PoleUpdCtl` in a full `prove.py` | built | 53 s |
| the private `Proof.PoleNear` (`sCheck ∧ uCheck`, then `nCheck`) | built | 178 s (round 42: 121 s on a quieter machine) |

The rows 224 and 240 px are the two rows that wrap above the buffer's first row (height plus adder below 32 px). The walk reaches them at the head's save in states where the size byte is above 1, so the head's bound is read past its two entries; they also miss `B`, so the invariant allows them.

`pole-keep parser FM2 96` (exit 0):

| | TAS | random 900–1089 | random from the first control |
|---|---|---|---|
| frame starts in control above ground | 608 | 14,318 | 25,980 |
| of them without `InvU` | 0 | 0 | 0 |
| saved rows at those frame starts (px) | 0, 112 | 0, 112 | 0, 48, 112 |
| saved low bytes there | the first buffer's columns 0 and 10, the second's column 7 | the first buffer's columns 0 and 10 | the first buffer's column 0, the second's columns 0, 4 to 8 |
| writes of a saved byte | 4 | 8 | 22 |
| of them not at the head's two saves | 0 | 0 | 0 |
| the updater's stores | 2 | 12 | 11 |
| of them with `BcR` false | 0 | 0 | 0 |
| of them on a frame without `InvU` | 0 | 0 | 0 |
| stores where the narrowed `bKeep` is asked (`ResidU`) | 0 | 0 | 0 |

The checks of the brief (`pole-frame-check`, `pole-rule-check`, `pole-read-check`, `pole-height-check`, `pole-far-check`, `pole-keep check`, `search`, `parser`, `ctl`, `coin`, `bcol`, `near-check`, `offset-check`, `stair-check`, `uncut-check`, `floor check`, `floor q0`, `floor r-once`, `castle pre`, `castle search`, `castle check`, `head check`, and `route-check` on the movie and from frame 1089), with `upd check` and `upd rows`, ran on the final binary and ended with exit 0. No guard of `FrameKeep` changed, so `keep-frames-check` and `up-clean-u` were not run.

## What is not proved

* `KeepU`: a store through an index or a pointer but the head's two saves does not write a saved byte (measured: never on the runs above). With it and `InvU` at control (`PoleUpdCtl.invU₀`), `bKeep` asks nothing at the updater's store up to the touch's first store of the routine, the mode or the task.
* `bKeep` at the other places of `ResidU`: the stores of `ErACM`, the vine and `HandleEToBGCollision`; the head's two stores and the updater's store on a frame that does not start with `InvS` or after the frame's first store of the routine, the mode or the task by its address; the updater's store where the machine does not have `InvU`. (Round 48 narrows `bKeep` at `HandleEToBGCollision`'s store: [the blank block under an enemy misses the block buffer's column](f-6-17-31-PoleEToBG.md).)
* `stairRow`, `coinBuf`, `readC`, `bufAll`, `keepB`: unchanged.

`ErACM`'s store (the second goal of this round) was tried and is not proved. `ErACM` erases the cell that the coin's test read, with the pointer and the row of the last block buffer's routine; if the target were `B`, the test read `B` itself as a coin, but `B` is a column number below 32. Two walks were tried, and are not kept:

| try | result |
|---|---|
| at the block buffer's read whose target may be `B` (pointer's low byte and `Y` with at most 6 unknown bits): the pointer and `Y` into their values, and where the target is `B`, `B` into the values below 32 and from 32; the table keeps `B`; at `ErACM`'s store `missT` of `B` or the state's `B` from 32 | 12 failures, all at `ErACM`'s store (round 42: 21); 140,310 keys, 509 s under load. In the failing states the pointer's low byte is in the second buffer's first row, and the row's byte, `Y` and `B` are not known at the store; the table states that lead there pass the side check's helper routines (outside the collision routine's code) with the height and the row not known |
| the same, with the key holding the height and the row in the collision routine and the routines it calls | 32 failures at `ErACM`'s store (the row still not known there), 248,919 keys, 390 s, 4.7 GB |

On the measured runs `ErACM`'s store never runs above ground (0, 0 and 0 stores in the three columns of the table above).

Round 44: the walk tests the stores through a pointer and through the zero page and an index, so `KeepU` is replaced by `PoleUpd.KeepV` in the claims of this page and by `PoleUpd.KeepA` (only the stores through an absolute address and an index) in `Run.invUAll`; `KeepA` is not proved ([the saved rows and low bytes](f-6-17-27-PoleSaved.md)). The store of `ErACM` is not reached on the frames before the touch's frame ([no frame before the touch's frame reaches the coin's erase](f-6-17-28-PoleErase.md)).

Round 45 ([the saved bytes and the block buffer's column, followed together](f-6-17-29-PoleUpdRun.md)): `InvU` and the facts of the walk of `PoleBcol` are proved together by one induction on the instructions of a frame (`PoleUpdRun.joint_frame`), with `PoleUpd.KeepA` as the new field `keepA`. So `bKeep` is asked at the updater's store only on a frame that does not start with both `InvU` and `BInv` (`PoleUpdRun.AskedU`); with them at control there is no such frame up to the touch's frame (`Run.askedUNone`). `PoleUpd.notInv_of_residU` is new.

**Files.** `Theorems/PoleUpd.lean`, `Theorems/PoleUpdCtl.lean` (new); `Theorems/PoleHead.lean` (`PoleNear.nCheck` moved out); `Theorems/PoleJoin.lean` (`bKeep`, `Run.bNoW`, `Run.invUAll`); `Main.lean` (`genPoleUpd`, `genPoleUpdCtl`, `genPoleNear`, `pole-keep upd`, the parser's round 43 counters).
