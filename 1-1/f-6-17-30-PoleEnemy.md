[← Back](README.md) | [English](f-6-17-30-PoleEnemy.md) | [Japanese](f-6-17-30-PoleEnemy-ja.md)

# The enemies' stores miss the block objects' saved bytes

The field `keepA` (round 45) asks, at each instruction of the frames up to the touch, up to each frame's first store of the routine, the mode or the task by its address, that a store through an absolute address and an index writes no saved row or low byte of the block objects (`PoleUpd.KeepA`). Only 88 places of the code can reach a saved byte at all: the two screen buffers, the enemies' tables and the vine's table. Round 45 found why the walk of `PoleUpd` did not know the index at the enemies' tables: the score's digits are written at a place that depends on the player's number, which that walk does not know, and the walk then forgets the enemy's slot.

Here a second walk of the whole frame settles the stores into the enemies' tables. `keepA` is asked only at the stores into the two screen buffers and the vine's table, on the frames that start with the player's number 0. For this the walk needs one new field of one state: at four places where the enemies' code takes an enemy slot from the RAM, the slot is below 6 (`slots`).

Also, the walk of `PoleUpd` now splits the vine's row at the vine's check of it, so the field `bKeep` is no longer asked at the vine's store into the block buffers (claim 4).

## Words

```
tr_n(k)      := trace(all n, inp n, k)              the k-th instruction of frame n
noCtl_n(k)   := ∀ j < k, CtlStore(tr_n j) = false   no store of the routine, the mode or the task by its address before k
S            = the four saved bytes: the two saved rows and the two saved low bytes        (PoleUpd.uI)
InvS(m)      = the block objects' offset is 0 or 1                                          (PoleOffset.InvS)
InvC(m)      = the player's number is 0                                                     (PoleEnemy.InvC)
InvU(m)      = each saved byte has an allowed value                                         (PoleUpd.InvU)
KeepA(x)     = a store at x through an absolute address and an index, not settled by farStore and not one of the head's two saves, writes no byte of S
                                                                                            (PoleUpd.KeepA)
resAt(x)     = x is such a store whose base is in the two screen buffers (from 8 bytes before the first buffer's offset byte up to 128 bytes after it)
               or is the vine's table of objects VineObjOffset                              (PoleEnemy.resAt)
KeepA2(x)    = KeepA(x) at the stores of resAt only                                         (PoleEnemy.KeepA2)
AskA(M,i,k)  := InvS(M) → InvC(M) → resAt(tr k)                                             (PoleUpdRun.AskA)
SlotsOK(x)   = at CheckBalPlatform's TAY:            A < 6   (the other balance platform's slot)
               at CopyFToR's first STA abs,Y:        Y < 6   (the slot of Bowser's other half)
               at CopyFToR's first STX zero page:    X < 6   (the same slot)
               at KillVine's JSR:                    X < 6   (the slot of the vine's object)  (PoleEnemy.SlotsOK)
```

## The walk

The walk of `PoleEnemy` (`PoleEnemy.aCheck`) is the walk of `PoleUpd` with four more things:

1. The player's number is known to be 0 at the frame's start (`InvC`) and is protected in the guard (`PoleEnemy.guardC`). The field `keepB` says that no store through an index or a pointer writes it (`PoleTileKeep.KeepB`), so `CleanK` of the guard holds (`PoleEnemy.cleanK_C`). `InvC` holds at every frame's start up to the touch's frame on the route (`PoleTileKeep.frames_keepY`, from `keepB` and `bufAll`).
2. Inside the enemies' loop (`ProcELoop`: at its instructions or with one of its two return addresses on the stack) the table's key also holds what the state knows of `X` and of the enemy's slot `ObjectOffset` (`PoleEnemy.keyA`). So the six passes of the loop are not joined.
3. At the four places of `SlotsOK` the register that holds the slot is split into its values below 6 (`PoleEnemy.spA`; the split covers every machine that meets `SlotsOK`, `PoleEnemy.cov_spA`).
4. At each store through an index or a pointer but the head's two saves, the walk asks `PoleNear.missT` of each byte of `S`, but at the parser's store of a column and at the stores of `resAt` (`PoleEnemy.okA`).

Why 2 and 3 are needed (measured with `pole-keep saved probe4`, no part of the proof):

* With only 1 and 4, the stores into the enemies' tables still fail: the passes of the loop are joined, `ObjectOffset` is then known only partly, and the walk's increment of a byte that is not wholly known gives an unknown byte, so the slot is lost.
* With 1, 2 and 4, they fail on three paths where the code takes a slot from the RAM: the second fall of a pair of balance platforms (`PlatformFall` moves the other platform with `X` = its slot, from `Enemy_State`), Bowser's other half (`CopyFToR`, from `DuplicateObj_Offset`) and the kill of a vine (`KillVine`, from `VineObjOffset`). With `X` not known, `ImposeGravity`'s store `sta SprObject_Y_Position,x` (zero page and `X`) may reach `ObjectOffset`, and `EraseEnemyObject`'s `sta Enemy_Flag,x` likewise.
* With all four: no failure. 315,278 keys, 0 failures, about 116 s for the search and 132 s for the check, 5.53 GB (`pole-keep enemy check`).

## The claims

**1. One frame** (`PoleEnemy.inv_frameA`). With the check `aCheck`, the field `keep.cleanE` and `KeepB` on the frame's instructions:

```
StartK(m) ∧ InvS(m) ∧ InvC(m) ∧ InvU(m) →
  ∀ d, (∀ j < d, ¬CtlStore(tr j)) → (∀ j < d, KeepV2(tr j)) → (∀ j < d, SlotsOK(tr j)) → InvU(tr d)
```

`KeepV2(x)` is `KeepA2(x)` and, at the parser's store of a column, no store to a byte of `S` (`PoleEnemy.keepV2_of_A2`). One step from a state where `okA` holds keeps `InvU` (`PoleEnemy.okA_spec`); the induction is `PoleEnemy.inv_prefixH` (the walk's induction for a split that needs `SlotsOK`).

**2. One frame, `InvU` and the block buffer's column together** (`PoleUpdRun.joint_frameP`, `joint_frame`, `joint_frameC`, `joint_frameF`). Round 45's `joint_frame` now takes the step of `InvU` as a hypothesis (`joint_frameP`). On a frame that starts with `InvS`, `InvU` and `BInv`:

* if it starts with `InvC`, the step comes from claim 1, with `KeepA2` and `SlotsOK` before the frame's first such store (`joint_frameC`);
* if not, from the walk of `PoleUpd` with `KeepA` there (`joint_frame`, as in round 45).

`joint_frameF` takes `KeepA` where `AskA` holds and `SlotsOK`: on a frame with `InvC`, `AskA` holds at every store of `resAt` (`PoleUpdRun.keepA2_of_ask`); on a frame without `InvC`, `AskA` holds everywhere (`PoleUpdRun.askA_of_not`).

**3. The frames** (`PoleUpdRun.joint_frames`, `invU_run`, `askedU_none`, `bNoW_of`). As in round 45, with the field `keepA` in its new form and the new field `slots`:

```
keepA : ∀ n < ix g, ∀ k, noCtl_n(k) → AskA(all n, inp n, k) → KeepA(tr_n k)
slots : ∀ n < ix g, ∀ k, noCtl_n(k) → SlotsOK(tr_n k)
```

`PoleJoin.Run.bNoW`, `Run.invUAll` and `Run.askedUNone` take these from the run; their signatures are unchanged. `PoleNear.nCheck` has a sixth part, `PoleEnemy.aCheck` (`nCheck_a`; `nCheck` and its parts moved from `PoleUpd` to `PoleEnemy`); `Proof.PoleNear` gets it from the new private proof `Proof.PoleEnemy`.

**4. The vine's store and the block buffer's column** (`PoleUpd.spU`, `PoleUpd.residU`, `PoleUpd.ResidU`, `PoleUpd.of_not_residU`, `PoleUpdRun.bNoW_at`). The field `bKeep` asks, at the stores through a pointer that the walks leave (`PoleUpd.ResidU`), that the store does not write the block buffer's column `B`. One of them is the vine's store of its climbing tile into the block buffers (from `KillVine`'s code, `WrCMTile`). Its row `Y` comes from the block buffer routine with its low 4 bits known to be 0 and its high 4 bits not known; the vine checks that `Y` is inside the block buffer's rows (a `CPY #`) and leaves otherwise, but the walk's compare does not narrow `Y`. Now the walk of `PoleUpd` splits `Y` into its values at that check (when at most 4 of its bits are not known; the split covers every machine). Then the check decides the branch, and the store's target misses `B` (`PoleNear.missT`). So `ResidU` leaves out the vine's store on a frame that starts with `InvS`, before the frame's first such store, and `bKeep` is not asked there. No field is added for this.

The store of `HandleEToBGCollision` stays: its row may be past the block buffer's rows in the walk (measured with `pole-keep saved probe4`: with `Y` split there too, the walk still fails at three such rows), because no check bounds it before that store; the store happens only if the byte read there is one certain blank tile, and `B` never holds that value (`PoleBcol.BInv`), but the walk does not know the byte it reads there. (Round 48 narrows `bKeep` at this store: with bit 7 of the pointer's low byte in the walk's key it fails only at the row of `B`, [the blank block under an enemy misses the block buffer's column](f-6-17-31-PoleEToBG.md).)

## No cycle

| theorem | fields of `PoleJoin.Run` it uses |
|---|---|
| `PoleEnemy.inv_frameA` | `keep.cleanE`, `keepB` (and `KeepV2`, `SlotsOK` as hypotheses) |
| `PoleUpdRun.joint_frameC`, `joint_frameF` | `keep.cleanE`, `keepB`, `keepA`, `slots` (and `hN`) |
| `PoleUpdRun.joint_frames`, `invU_run`, `askedU_none`; `Run.invUAll`, `Run.askedUNone` | as in round 45, and `slots` |
| `Run.bNoW` (`PoleUpdRun.bNoW_of`) | as in round 45, and `slots` |

`InvC` is not used as a fact of the run here: each theorem splits on it at the frame's start.

## The fields

* **Narrowed:** `keepA`: asked only where `AskA` holds (round 45: at every instruction before the frame's first such store). On the route every frame starts with `InvS` and `InvC` (`PoleOffset.invS_frames`, `PoleTileKeep.frames_keepY`), so `keepA` is asked there only at the stores of `resAt`: the 69 stores into the two screen buffers and the vine's store `NextVO` (70 places of the code; round 45: 88 near places, of which the walk of `PoleUpd` settled 18). It asks less than the round 45 field.
* **Narrowed:** `bKeep`: not asked at the vine's store on a frame that starts with `InvS`, before the frame's first such store (its premise `PoleUpd.ResidU` is narrower). It asks less than the round 45 field.
* **Added:** `slots` (`SlotsOK`, one state, at four places).
* Together they are not weaker than the round 45 field: on a run where one of the four slots is 6 or more, `slots` fails even if `keepA` held.
* **Removed:** none.

Symbols added: `CheckBalPlatform`, `CopyFToR`, `KillVine`, `VRAM_Buffer1_Offset`, `VineObjOffset`.

## Measured

`pole-keep parser FM2 96` (the movie; random inputs from frame 900 to 1089; random inputs from the first control):

| | movie | random 900–1089 | random from control |
|---|---|---|---|
| frame starts above ground | 608 | 14,318 | 25,980 |
| of them without the player's number 0 (`InvC` false) | 0 | 0 | 0 |
| stores where the round 46 `keepA` is asked (`AskA`) | 8,316 | 88,587 | 117,503 |
| of them at the stores of `resAt` | 8,316 | 88,587 | 117,503 |
| of them writing a saved byte | 0 | 0 | 0 |
| (round 45: stores of `keepA`) | 16,370 | 202,432 | 266,383 |
| visits of the four places of `SlotsOK` | 0 | 0 | 0 |
| instructions where `SlotsOK` is false | 0 | 0 | 0 |
| the vine's stores into the block buffers | 0 | 0 | 0 |
| stores where the round 46 `bKeep` is asked | 0 | 0 | 0 |
| the first screen buffer's offset at frame starts above ground: the largest | 37 | 37 | 37 |
| frame starts above ground with the screen buffers' control byte 6 | 196 | 1,384 | 995 |
| the largest index at the stores of `resAt` | 64 | 64 | 64 |
| the second screen buffer's offset at frame starts above ground: the largest | 29 | 29 | 29 |
| frame starts above ground where it is not 0 and the control byte is not 6 | 0 | 0 | 0 |

So on these runs every frame starts with the player's number 0, `keepA` is asked only at the screen buffers' stores (the vine's store `NextVO` is not reached), no store writes a saved byte, the four places of `SlotsOK` are never reached, and "the control byte is 6 or the second buffer's offset is 0" holds at every frame's start.

## What is not proved

* `keepA` at the stores of `resAt`:
  * The screen buffers. The index is the buffer's offset, a byte that lives across frames. The walk's arithmetic forgets a byte that it knows only partly: an increment or an addition of such a byte gives an unknown byte (`TaintRun.aincV`, `TaintRun.aadc`). So the walk needs the offset's exact value at each store.
  * The second buffer (11 of the 69 stores): the screen update at a frame's start sets its offset to 0 when the screen buffers' control byte is 6; when it is not 6, the offset is already 0 (only the area parser's two drawing routines raise it, and they end by setting the control byte to 6). So at each frame's start "the control byte is 6 or the offset is 0" should hold (on the measured runs it does at every frame's start: above). This is a disjunction of two bytes; the walks of the frames carry only known bits of single bytes (`FrameKeep.Watched`), so it is not proved here.
  * The first buffer (58 stores): its offset is set to 0 at a frame's start only when the control byte is not 6. The parser's tasks go in a cycle of 8 (`AreaParserTaskHandler`): its core, two drawings, a column's step, its core, two drawings, a column's step with the attribute table. So up to 3 frames in a row end with the control byte 6, and the offset adds up over them (read from the code; measured: the offset is at most 37 at a frame's start on the runs above). Inside one frame the walk joins paths with different offsets (one more score print adds 9 bytes, read from the code), so the offset is not known exactly at the later stores. A bound needs both: the parser's cycle across frames, and the offset in the table's key (more keys: the walk is already at 5.53 GB).
  * The vine's store `NextVO`: the index is the vine's count `VineFlagOffset`, a byte that lives across frames.
* `slots` (`SlotsOK`). The four slots are bytes that live across frames (`Enemy_State` of a balance platform, `DuplicateObj_Offset`, `VineObjOffset`). None of the four places is reached on the measured runs (above).
* `bKeep` at the store of `HandleEToBGCollision`, at the vine's store on a frame that does not start with `InvS` or after the frame's first such store, and the rest of round 45's list; `coinBuf`, `readC`, `bufAll`, `keepB`, `stairRow`.

**Files.** `Theorems/PoleEnemy.lean` (new; also `PoleNear.nCheck` and its parts, moved from `PoleUpd.lean`); `Theorems/PoleUpdRun.lean` (`AskA`, `askA_of_not`, `keepA2_of_ask`, `joint_frameP`, `joint_frameC`, `joint_frameF`; `joint_frame` through `joint_frameP`; `joint_frames`, `invU_run`, `askedU_none`, `bNoW_of` with `AskA` and `slots`); `Theorems/PoleUpd.lean` (`nCheck` moved out; `UP.vCp`, `UP.vSt`, the split at the vine's check in `spU`, `residU`, `ResidU`, `of_not_residU`, `notInv_of_residU`, `dCheck`, `dCheck_v`); `Theorems/PoleUpdRun.lean` also `bNoW_at`; `Theorems/PoleJoin.lean` (`keepA`, new `slots`, `Run.bNoW`, `Run.invUAll`); `Smbrta/Syms.lean`, `tools/smb-symbols.txt` (five symbols); `Main.lean` (`genPoleEnemy`, `genPoleNear`, `pole-keep enemy check|places`, `pole-keep saved probe4`, the parser's round 46 counters).
