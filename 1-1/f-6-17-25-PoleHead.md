[← Back](README.md) | [English](f-6-17-25-PoleHead.md) | [Japanese](f-6-17-25-PoleHead-ja.md)

# The head's stores into the block buffers miss the block buffer's column

Since round 38 the field `bKeep` was asked at every store through a pointer (`STA (zp),Y`) but the area parser's store of a column (`PoleNear.ResidB`), on each frame up to the touch's frame: such a store does not write the block buffer's column `B` (`PoleBcol.BcR`; [the block buffer's column after the touch's store of the routine](f-6-17-22-PoleUncut.md)). On real runs only two of these stores run above ground: the head's store and the store of `BlockObjMT_Updater`.

The head's store is the store of `PlayerHeadCollision` that writes the bumped block's cell of the block buffers. Its target is the pointer of the block buffer's routine plus the row that this routine made from his height. `B` is the byte right after the second block buffer. The store writes `B` only when the pointer is the second buffer's first column and the row is the one right after the buffer's 13 rows, which comes from a height plus adder of 240 to 255 px. On the head's path his height is less than the bound of the collision routine's check (207 px), and the adder is at most 32 px, so the row is never that one. The store of `CheckTopOfBlock` (it takes a coin one row above the bumped block) uses the same pointer one row up; it writes `B` only from a height plus adder below 16 px. On the head's path an adder below 16 px is that of a big player who does not crouch, whose head's bound is 32 px, and the other adder is 18 px. This round proves both by a walk that follows his height, size and crouching flag, and the field is no longer asked there.

## Words

```
m            = the machine at a frame's start, i its input, tr(k) := trace(m, i, k) its k-th instruction
ResidB(x)    := op(x) = STA (zp),Y ∧ pc(x) ≠ the parser's store of a column          (PoleNear.ResidB)
hSt          := the head's store: the first STA (zp),Y in PlayerHeadCollision through the pointer of the block buffer's routine
tSt          := the store of CheckTopOfBlock: its first STA (zp),Y through that pointer
InvS(m)      := bits 1 to 7 of the block objects' offset (SprDataOffset_Ctrl) are 0 at m   (PoleOffset.InvS)
CtlStore(x)  := x's instruction stores the routine, the mode or the task by its address
NoW_B(x)     := no write target t of x's instruction with t < 0x2000 has t mod 2048 = B
BcR(x)       := (the store is not one that PoleKeepFar.farStore settles) → NoW_B(x)
residH(pc, op) := op = STA (zp),Y ∧ pc ≠ the parser's store ∧ pc ≠ hSt ∧ pc ≠ tSt
ResidH(m, i, k) := ResidB(tr k) ∧ ((pc(tr k) ≠ hSt ∧ pc(tr k) ≠ tSt) ∨ ¬ InvS(m) ∨ ∃ j, j < k ∧ CtlStore(tr j))
```

## The claims

`PoleHead.head_frame`. A frame from `m` that starts in control (`FrameKeep.StartK`) and with `InvS(m)`, whose instructions meet `CleanK` of `FrameKeep.guardE` (the field `keep.cleanE`) and `PoleTileKeep.KeepB` (from the field `keepB`):

```
∀ k,  (∀ j, j < k → ¬ CtlStore(tr j))  →  frame(tr k) = frame(m)  →  pc(tr k) ≠ the parser's store
      →  residH(pc(tr k), op(tr k)) = false  →  NoW_B(tr k)
```

`PoleHead.head_frames` is the same on every frame `n < ix g` of `FrameKeep.Frames` that starts with `InvS`. The check on the ROM is `PoleHead.hCheck sy m0`, now a part of `PoleNear.nCheck` (`nCheck = sCheck ∧ uCheck ∧ hCheck`).

`PoleJoin.Run.bNoW` (same signature): at an instruction of `ResidB`, the field `bKeep` where `ResidH` holds; elsewhere `head_frames` (`PoleHead.of_not_residH` gives `InvS(m)`, no `CtlStore` before, and `residH = false`); away from `ResidB` the walk of `PoleUncut`, as before.

## The proof

The walk is that of `PoleOffset` and `PoleStair` (part e's `SideRange` table, `SideAcross.walkP` with `SideAcross.fixP`), from the frame's start up to its first store of the routine, the mode or the task by its address, with:

* the guard `PoleOffset.guardO` (the block objects' offset protected) and the start `PoleOffset.startO` (its bits 1 to 7 known 0). The head's collision stores the block's state to the zero page at the offset; with the offset known that store does not reach the zero page bytes of the pointer and the row, so they stay known up to the head's store.
* the split `spH` (it covers every machine: `cov_spH`):
  * at each load of the height in the player's collision routine (from `PlayerBGCollision` to `ErACM`) the height is split into the blocks of known bits between the heights the routine compares it with (read from the code: 0, 8, 16, 32, 207, 208, 228 px), so each comparison is known;
  * at each load of the size or of the crouching flag in that routine, the byte is split into 0, 1, and the blocks from 2^j to 2^(j+1) − 1, so that the size's offset of the adders and the index of the head's bound agree; the search's table keeps the two bytes, and its key holds them up to the head's check;
  * at the addition of the height's adder in the block buffer's routine and at the addition of the buffer's low byte (in the routine of the block buffer's address, when the block buffer's routine called it), and at an addition of the collision routine or the head's collision whose `A` has its four high bits known, `A` and `Y` are split into their values. The abstract addition knows its result only when both terms and the carry are known (`TaintRun.aadc`), so the row and the pointer's low byte are known after it;
  * at a load of the row's byte (a zero page byte, read from the code) with at most 4 unknown bits, in the collision routine, the head's collision or at `ErACM`, that byte is split into its values;
  * at the block buffer's routine the row's byte is forgotten, and after the call of the collision routine the height and the row's byte are forgotten.
* the test `okH`: at a store through an index or a pointer, the parser's store, or every target that the state allows misses `B` (`PoleNear.missT`), or a place of `residH`.

A split asks the computer that its pieces cover every value that the state allows (`splitB`), so the cover proof is short (`cov_splitB`, `cov_splitAY`). The table's key (`keyH`: in the collision routine and the routines it calls, bits 7, 6, 4 of the row and what the state knows of the height and of the pointer's bit 7; in the block buffer's routines also `X`, `Y` and the byte of the adders' offset) is no part of what the walk proves.

## The field

Narrowed (it asks less than round 38's field):

```
bKeep : ∀ n, n < ix g → ∀ k, ResidH(seq(a + n), inp(a + n), k) → BcR(tr k)        (round 38: ResidB(tr k) → BcR(tr k))
```

No field is added or removed. At the head's two stores the field is still asked on a frame that does not start with `InvS`, and after the frame's first store of the routine, the mode or the task. Every frame of the route starts with `InvS` (`PoleOffset.invS_frames`, from the fields `keepB` and `bufAll`), but `Run.bNoW` (part e's `SideAcrossRun` uses it) does not have the hypotheses of that theorem (`hcY`, `hwb`, `hmap`). A walk with no cut (as `PoleUncut`) passes too at the head's store (0 failures, 421,900 keys), but its search alone took 229 s, and a private proof runs the search and then the walk from every state of its table; so the cut walk is used. Only the touch's frame has instructions after such a store (`keep.noStore`).

Signatures: `route_1_1`, `Run.bNoW`, `Run.ctlR`, `Run.ctl6` unchanged. `PoleNear.nCheck` moved from `PoleUncut` to `PoleHead` and has the new part `hCheck` (`nCheck_s`, `nCheck_u`, `nCheck_h`, `nCheck_of`). New private proof `Proof.PoleHead.pole_head_walk : PoleHead.hCheck sy ctx = true`; `Proof.PoleNear` proves `sCheck ∧ uCheck` natively and `nCheck` from both.

## Measured

On the ROM (natively; the walk of the frames above ground):

| check | result | time, memory |
|---|---|---|
| the search of the walk, both stores asked (`pole-keep head check`) | 0 failures, 141,323 keys | 48 s, 0.98 GB |
| `hCheck` (`pole-keep head check`) | true | 57 s |
| the same walk without the splits of the size and the crouching flag, the head's store asked | 0 failures, 143,812 keys | 80 s (under load) |
| the same, the store of `CheckTopOfBlock` asked too | 16 failures there | |
| the walk with no cut, the head's store asked, no split of the size | 0 failures, 421,900 keys | 229 s for the search (under load), 2.85 GB |
| the private `Proof.PoleHead` in a full `prove.py` | built | 74 s (99 s in an earlier run under more load) |
| the private `Proof.PoleNear` (`sCheck ∧ uCheck`, then `nCheck`) | built | 107 s (148 s in the earlier run; round 40: 146 s) |

Without the splits of the size and the crouching flag, the walk's states do not know that the size's offset of the adders and the index of the head's bound come from the same two bytes: with the size 0, not crouching, the adder is 4 px and the bound 32 px, but a state with that adder and another bound reaches the head's check with his height below 8 px. Then the row byte is 32 px above row 0, and one row up from it (mod 256), at `CheckTopOfBlock`, is `B`'s row. With the splits, and with the table keeping the two bytes (the search's normalization forgets the RAM outside the zero page), the store passes.

`pole-keep parser FM2 96` (exit 0):

| | TAS | random 900–1089 | random from the first control |
|---|---|---|---|
| frames that start in control | 719 | 14,318 | 25,980 |
| stores through a pointer but the parser's above ground (round 38's `bKeep`) | 4 | 16 | 22 |
| of them at the head's store | 2 | 4 | 11 |
| of them at the store of `CheckTopOfBlock` | 0 | 0 | 0 |
| head's stores on a frame without `InvS` | 0 | 0 | 0 |
| head's stores after the frame's first store of the routine, the mode or the task | 0 | 0 | 0 |
| stores where the narrowed `bKeep` is asked (`ResidH`) | 2 | 12 | 11 |
| of them with `BcR` false | 0 | 0 | 0 |

The other checks of the brief (`pole-frame-check`, `pole-rule-check`, `pole-read-check`, `pole-height-check`, `pole-far-check`, `pole-keep check`, `search`, `ctl`, `coin`, `bcol`, `near-check`, `offset-check`, `stair-check`, `uncut-check`, `floor check`, `floor q0`, `floor r-once`, `castle pre`, `castle search`, `castle check`, `head check`, and `route-check` on the movie and from frame 1089) ran on the final binary and ended with exit 0. No guard of `FrameKeep` changed, so `keep-frames-check` and `up-clean-u` were not run.

Asked at all the other stores of `ResidB` too, the walk (with the splits) fails at four places, so they stay in `ResidH`:

| store | failures | why the walk does not know the target |
|---|---|---|
| `ErACM` (a coin or the axe that he touches) | 21 | from a side check with his height 216 to 227 px and an adder of 24 px the row is the one after the buffer's 13 rows, and the pointer can be the second buffer's first column; then the coin's test read `B` itself, so `ErACM` writes `B` only if `B` held a coin's tile. The walk does not know `B` (`B` below 32 is what `bKeep` keeps). |
| `BlockObjMT_Updater` | 6 | its pointer's low byte and its row come from the block objects' saved bytes (`Block_BBuf_Low`, `Block_Orig_YPos`), which the head's collision stored on an earlier frame. |
| the vine's store | 2 | its row comes from the vine's height, which the walk does not follow. |
| `HandleEToBGCollision` | 6 | its row comes from an enemy's height, which the walk does not follow. |

## What is not proved

* `bKeep` at the places of `ResidH`: the stores of `ErACM`, `BlockObjMT_Updater`, the vine and `HandleEToBGCollision`, and the head's two stores on a frame that does not start with `InvS` or after the frame's first store of the routine, the mode or the task by its address. Measured false there: 0 (above).
* `stairRow`, `coinBuf`, `readC`, `bufAll`, `keepB`: unchanged.

Round 43 ([the block objects' store into the block buffers misses the block buffer's column](f-6-17-26-PoleUpd.md)): the store of `BlockObjMT_Updater` is proved where the block objects' saved bytes have allowed values (`PoleUpd.ResidU`). The walk of `PoleUpd` is this walk with more splits and tests and proves the head's two stores too, so from round 43 `PoleNear.nCheck` has `PoleUpd.dCheck` in place of `hCheck` (defined in `PoleUpd`), and `Proof.PoleHead` is no longer generated.

**Files.** `Theorems/PoleHead.lean` (new); `Theorems/PoleUncut.lean` (`PoleNear.nCheck` moved out); `Theorems/PoleJoin.lean` (`bKeep`, `Run.bNoW`); `Main.lean` (`genPoleHead`, `genPoleNear`, `pole-keep head`, the parser's round 42 counters).
