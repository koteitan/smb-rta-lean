[← Back](README.md) | [English](f-6-17-27-PoleSaved.md) | [Japanese](f-6-17-27-PoleSaved-ja.md)

# The block objects' saved rows and low bytes: only the stores through an absolute address and an index are left

Round 43 ([the block objects' store into the block buffers misses the block buffer's column](f-6-17-26-PoleUpd.md)) proved that the four saved bytes of the block objects (the saved row and the saved low byte of the pointer of each of the two objects) keep their allowed values (`PoleUpd.InvU`) from instruction to instruction and from frame to frame, if no store through an index or a pointer but the head's two saves writes one of them (`PoleUpd.KeepU`). With `InvU` the field `bKeep` is not asked at the store of `BlockObjMT_Updater`. `KeepU` was not proved: the walk did not test those stores at all.

This round the walk tests them. At a store through a pointer, and at a store through the zero page and an index, it asks that every target that the state allows misses each saved byte. At the area parser's store of a column the walk of `PoleBcol`, which knows that store's target, asks it too. What is left of `KeepU` is the new condition `PoleUpd.KeepA`: only at the stores through an absolute address and an index. It is still not proved, so the field `bKeep` is not narrowed by it; it is a hypothesis of `PoleJoin.Run.invUAll` only, as `KeepU` was.

## Words

```
m            = the machine at a frame's start, i its input, tr(k) := trace(m, i, k) its k-th instruction
S            = the four saved bytes: yS(0), yS(1), lS(0), lS(1)             (PoleUpd.uI; RAM bytes read from the updater's two loads)
saves        = the head's two saves: PlayerHeadCollision's STA abs,X to yS and to lS
farStore(x)  = PoleKeepFar.farStore of S at x: x's store goes through an absolute address and an index from a base that no index brings to S,
               or through the zero page and an index (S is past the zero page)
absW(op)     = op stores through an absolute address and an index   (PushTimer.absWOps: STA, INC, DEC, ROR abs,X and STA abs,Y)
pSt          = the area parser's store of a column (PoleNear's `near.store`)
resV(pc, op) := absW(op) ∨ pc = pSt                                       (PoleUpd.resV)
missT(s, A)  = every target that the abstract state A allows misses the byte s      (PoleNear.missT)

KeepU(x) := ¬farStore(x) → pc(x) ∉ saves → ∀ t, wTarget(x) = some t → t < 0x2000 → t mod 2048 ∉ S          (round 43)
KeepV(x) := ¬farStore(x) → pc(x) ∉ saves → resV(pc(x), op(x)) → ∀ t, wTarget(x) = some t → t < 0x2000 → t mod 2048 ∉ S
KeepA(x) := ¬farStore(x) → pc(x) ∉ saves → absW(op(x))        → ∀ t, wTarget(x) = some t → t < 0x2000 → t mod 2048 ∉ S
```

`KeepU → KeepV → KeepA` (`PoleUpd.keepV_of_U`, `PoleUpd.keepA_of_V`): each asks less than the one before.

## The claims

`PoleUpd.okW_spec`, `upd_frame`, `inv_frame`, `invU_frames`, `invU_all`: as in round 43, with `KeepV` in place of `KeepU`. A step at a state of the walk keeps `InvU` if its instruction meets `KeepV`.

`PoleBcol.frames_bcol` (its conclusion has one more part): at the parser's store `pSt` of each frame before the touch's frame,

```
pc(tr k) = pSt  →  StoreRing(tr k) ∧ NoW_B(tr k) ∧ NoW_ctl(tr k) ∧ ∀ s ∈ sv, NoW_s(tr k)
```

where `sv` (`PoleBcol.Bc.sv`, found in the ROM as `PoleUpd.uI` finds `S`) holds the saved bytes, and `NoW_s(x)` says that no target `t < 0x2000` of x's store through an index or a pointer has `t mod 2048 = s`. The check `PoleUpd.dCheck` also asks `S ⊆ sv` (`PoleUpd.dCheck_sv`).

`PoleUpd.keepV_of_A`: `KeepA(x) ∧ (pc(x) = pSt → ∀ s ∈ S, NoW_s(x)) → KeepV(x)`.

`PoleUpd.invU_allA`: `InvU` at each instruction of the frames up to the touch's frame, up to the frame's first store of the routine, the mode or the task by its address (`CtlStore`), from

```
InvU(seq 0) ∧ (∀ n < ix g, InvS(all n)) ∧ keepB ∧ (∀ n < ix g, ∀ k, KeepA(tr_n k)) ∧ BInv(seq 0)
  ∧ (∀ n < ix g, ∀ k, frame(tr_n k) = frame(all n) → pc(tr_n k) ≠ pSt → NoW_B(tr_n k))
  →  ∀ n < ix g, ∀ k, (∀ j < k, ¬CtlStore(tr_n j)) → InvU(tr_n k)
```

and the checks `FrameKeep.keepCheckOf`, `PoleUpd.dCheck`, `PoleBcol.bcolCheck` (tr_n k := trace(all n, inp n, k)).

`PoleJoin.Run.invUAll` (new hypotheses `hcB`, `hIB`; `hK` asks `KeepA` in place of `KeepU`): the same on the route's run above ground. The last premise above is `Run.bNoW`. The route does not use `Run.invUAll` yet.

## The proof

The test `okW` of the walk of `PoleUpd` asked, at each state: the step writes no saved byte (`StepWrites.keepOK`), or the instruction is a store through an index or a pointer but the head's two saves, or, with `X` split into its values, every successor has only allowed values in each saved byte that it may write. The second case now asks also `resV(pc, op) ∨ ∀ s ∈ S, missT(s, A)`. In `okW_spec` the case `missT` gives `NoW_s` from the state (`PoleNear.noW_of_missT`), and the case `resV` takes `KeepV` of the machine.

At the parser's store `PoleBcol`'s test `missS` already asked that the known target is not `B` and not the control byte; it now also asks that it is not in `sv`. `invU_allA` gives `KeepV` at the parser's store from `frames_bcol` and `dCheck_sv`, and elsewhere from `KeepA`, and then is `invU_all`.

No cycle: `frames_bcol` takes `Run.bNoW` (the field `bKeep`, the walks of `PoleUncut` and `PoleUpd`), and `Run.bNoW` does not use `InvU` of the machine (where the machine has no `InvU`, `bKeep` is asked).

## Why `KeepA` is not proved

The walk with `okW` asked at every store but the head's two saves (`pole-keep saved probe`) fails 449 times at 19 places (round 43's test: 3,102 times at 22 places). Every store through a pointer but the parser's store of a column passes, among them those of `ErACM`, the vine and `HandleEToBGCollision`, which round 43 could not settle: at each of them every target that the state allows misses the saved bytes. The 19 places are:

| stores | places | what the walk does not know |
|---|---|---|
| into the two screen buffers, with the buffer's offset as the index | 9: `ClrGetLoop`, `GameTextLoop`, `EndGameText`, `RenderAreaGraphics`, `AttribLoop`, `GetBlankPal`, `RemBridge`, `SetupNums`, `UpdateNumber` | the offset is a byte that lives across frames. The screen update at a frame's start empties only the buffer that it draws; on frames that end with the control byte 6 (the parser's render tasks) the first buffer keeps its bytes, so its offset adds up over several frames |
| into the enemies' tables, with the object's slot as the index | 8: `CheckpointEnemyID`, `InitHammerBro`, `InitShortFirebar`, `InitDropPlatform`, `RunNormalEnemies`, `EraseEnemyObject`, `LargePlatformCollision`, `CMBits` | `X` is not known: the walk joins it over the callers of the routines that the player and the enemies share (for example after `PlayerBGCollision` returns) |
| into the vine's table | 1: `NextVO` | `Y` is not known |
| the parser's store of a column | 1 | the walk of `PoleUpd` does not follow `B`; the walk of `PoleBcol` settles it (above) |

The search took 70 s and 4.2 GB, with 108,243 keys. A bound on the screen buffers' offsets needs the parser's cycle of tasks over several frames, and the enemies' stores need `X` kept through the shared routines. Both are left.

## Measured

On the ROM (natively, with other jobs on the machine):

| check | result | time, memory |
|---|---|---|
| the search of the walk of `PoleUpd` with the new test (`pole-keep upd check`) | 0 failures, 141,181 keys | 101 s |
| `dCheck` (`pole-keep upd check`) | true | 117 s; 4.3 GB for search and check |
| `bcolCheck` with the test of the saved bytes (`pole-keep bcol`) | true: 32 pieces, about 47,000 states each, 0 failing | 227 s, 0.5 GB |
| the walk with `okW` asked at every store but the head's two saves (`pole-keep saved probe`) | 449 failures at 19 places (the table above) | 70 s, 4.2 GB |
| the private `Proof.PoleUpd` in a full `prove.py` | built | 138 s |
| the private `Proof.PoleBcol` | built | 256 s |
| the private `Proof.PoleJoin` | built | 225 s |

`pole-keep parser FM2 96` (exit 0):

| | TAS | random 900–1089 | random from the first control |
|---|---|---|---|
| frame starts in control above ground | 608 | 14,318 | 25,980 |
| of them without `InvU` | 0 | 0 | 0 |
| stores of `KeepA` (through an absolute address and an index, not settled by `farStore`, not a save) | 16,457 | 202,556 | 266,639 |
| their places | 40 | 39 | 40 |
| of them writing a saved byte | 0 | 0 | 0 |

With the probe's test the walk settles every such place but the 18 of the table above, by the range of the index; `KeepA` asks all of them, as a condition on single instructions.

## The field

No field is added, removed or narrowed by this page. `KeepA` is a hypothesis of `PoleUpd.invU_allA` and `PoleJoin.Run.invUAll` only, as `KeepU` was. It does not show that `bKeep` asks nothing at the updater's store where the machine has no `InvU`: `invU_allA` gets `KeepV` at the parser's store from `PoleBcol.frames_bcol`, which `Run.invUAll` feeds with `Run.bNoW`, and `Run.bNoW` uses the field `bKeep` at exactly those places (a cycle). The form that does not use `bKeep` is `PoleUpd.invU_all` with `KeepV`.

Signatures changed: `PoleUpd.okW_spec`, `upd_frame`, `inv_frame`, `upd_frames`, `invU_frames`, `invU_all` (`KeepV` in place of `KeepU`); `PoleBcol.store_miss`, `live_stepB`, `frame_of_walkB`, `frame_bcol`, `frames_bcol` (one more part in the conclusion); `PoleJoin.Run.invUAll` (`hcB`, `hIB`, `hK : KeepA`). `route_1_1`, `Run.bNoW`, `Run.ctlR` and `Run.ctl6` are unchanged.

## Round 46

`KeepA` (the field `keepA` since round 45) is asked only at the stores into the two screen buffers and the vine's table on a frame that starts with the block objects' offset 0 or 1 and the player's number 0: a walk with the player's number known and the enemies' slots split settles the enemies' tables ([the enemies' stores miss the block objects' saved bytes](f-6-17-30-PoleEnemy.md)).

## What is not proved

* `KeepA`: a store through an absolute address and an index that `farStore` does not settle and that is not one of the head's two saves writes no saved byte. On the measured runs no such store writes a saved byte (Measured).
* So `bKeep` is still asked at the updater's store where the machine does not have `InvU`.

Round 45 ([the saved bytes and the block buffer's column, followed together](f-6-17-29-PoleUpdRun.md)): the cycle is gone. `PoleUpdRun.joint_frame` proves `InvU` and the facts of the walk of `PoleBcol` together, instruction by instruction, so `PoleJoin.Run.invUAll` no longer uses `Run.bNoW`; it uses `bKeep` only away from the updater's store (`Run.bKeep3`). `KeepA` is now the field `keepA` (asked before each frame's first store of the routine, the mode or the task), and `bKeep` is asked at the updater's store only on a frame that does not start with both `InvU` and `BInv`. `KeepA` itself is still not proved.

**Files.** `Theorems/PoleSaved.lean` (new: `KeepA`, `keepA_of_V`, `keepV_of_A`, `invU_allA`); `Theorems/PoleUpd.lean` (`resV`, `okW`, `KeepV`, `keepV_of_U`, `dCheck`, `dCheck_sv`); `Theorems/PoleBcol.lean` (`Bc.sv`, `svOf`, `missS`, `frames_bcol`); `Theorems/PoleJoin.lean` (`Run.invUAll`); `Main.lean` (`pole-keep saved probe`, the parser's round 44 counters).
