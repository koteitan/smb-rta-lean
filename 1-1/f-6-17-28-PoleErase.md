[← Back](README.md) | [English](f-6-17-28-PoleErase.md) | [Japanese](f-6-17-28-PoleErase-ja.md)

# No frame before the touch's frame reaches the coin's erase

The field `bKeep` asks, at some stores through a pointer, that the store does not write the block buffer's column `B` (`PoleBcol.BcR`). One of them is the store of `ErACM`: it erases a coin or the axe from the block buffers, through the pointer and the row of the last block buffer's routine. Round 43 tried to show that this store misses `B`, by following `B` and his height, and failed: a side check at a height that gives a row past the second buffer reads `B` itself, and the walk did not know enough there ([the block objects' store](f-6-17-26-PoleUpd.md)).

This round shows that the store is not reached at all on the frames before the touch's frame. The field `bKeep` is no longer asked there.

## What the code does

* `ErACM` runs after the player's collision routine finds a coin's tile (with his head, his feet or his side: `HandleCoinMetatile`), or after his foot finds the axe's tile (`HandleAxeMetatile`, which runs into `ErACM`).
* The axe's code first writes the mode by its address. No frame before the touch's frame writes the routine, the mode or the task by its address (`FrameKeep.Frames.noStore`).
* Above ground in 1-1 the block buffers hold no coin's tile.

## Words

```
m           = the machine at a frame's start, i its input, tr(k) := trace(m, i, k) its k-th instruction
eSt         = the store of ErACM: its first STA (zp),Y                                   (PoleErase.eStOf)
ColMap(m)   = the coin's map: no byte of the block buffers holds a coin's tile           (PoleTileWalk.ColMap of PoleCoin.Coin.Q, as in PoleCoin)
early(n)    := n + 1 < ix g   (frame n is before the touch's frame)
Asked(early, m, i, k) := early → pc(tr k) = eSt → ¬ColMap(m)                             (PoleErase.Asked)
```

## The claims

`PoleErase.frame_erase`, `PoleErase.frames_erase`: a frame `n` with `early(n)` that starts with the coin's map keeps it, and none of its instructions is the store of `ErACM`:

```
early(n) ∧ ColMap(all n) ∧ (∀ k, BufAt(tr_n k) ∧ ReadC(tr_n k))
   →  ColMap(all (n + 1)) ∧ ∀ k, frame(tr_n k) = frame(all n) → pc(tr_n k) ≠ eSt
```

with the walk of `FrameKeep` (every frame starts in control), the walk of this file (`PoleErase.eCheck`) and the field `keep.cleanE` (tr_n k := trace(all n, inp n, k)). `BufAt` and `ReadC` are the fields `coinBuf` and `readC` (round 35, [the coin's map](f-6-17-17-PoleCoin.md)).

`PoleErase.frames_eraseAll`: with `ColMap(seq 0)`, every frame `n` with `early(n)` starts with the coin's map, and none of its instructions is the store of `ErACM`.

`PoleJoin.Run.eraseNo`: the same on the route's run above ground, from `ColMap(seq 0)` (on the route the theorem `PoleParserRun.coinMap₀`, from the rows of the change). `PoleJoin.Run.askedAll`: with it `Asked` holds at every instruction of every frame (where `early(n)` holds, the frame starts with the map and is never at `eSt`).

`PoleJoin.Run.bNoW` (same signature): at an instruction where `Asked` is false (a frame with `early(n)` that starts with the map, at `eSt`) the frame is never at `eSt` (`frames_erase`), so there is nothing to prove; at the other places as in round 43.

## The proof

The walk (`PoleErase.walkE`) is the walk of `PoleCoin` (`PoleCoin.walkC`, the walk of one whole frame in control with the coin's map) with two changes:

* The guard is that of `FrameKeep` (`FrameKeep.guardK`). `PoleCoin`'s guard also protects the screen buffers' control byte, and that comes from `Run.ctlR`, which needs `Run.bNoW`: a cycle if `Run.bNoW` used it. The test of the control byte at `UpdScrollVar` (`ctlOK`) is left out.
* At every state the test asks that the state is not at `eSt`.

As in `PoleCoin`: right after the player's read in the collision routine (`X` = 0) and right after the read above a bumped block, the byte read is split into pieces that are not a coin's tile (`PoleCoin.pieceC`), when no coin's tile is there (`PoleCoin.CoinRead`). That comes from the map, which every step keeps (`BufAt`), and from `ReadC` (a coin's tile that is read is in the block buffers). So the coin's branch of the tests is never taken. A path stops at an instruction that writes the routine, the mode or the task by its address, so the axe's branch stops before `ErACM`. The other steps are those of `FrameKeep`. `live_stepE` is one step, `frame_of_walkE` one frame by induction on the instructions, and `frames_eraseAll` the induction over the frames with `Frames.next`.

The walk's table comes from the search of `PoleCoin` with the guard of `FrameKeep` (`PoleCoin.searchOfC`), no part of the proof. The private proof `Proof.PoleErase.pole_erase_walk : PoleErase.eCheck sy ctx = true` (native_decide) is the fourth part of `PoleNear.nCheck` (`PoleNear.nCheck_e`; `Proof.PoleNear` proves `nCheck` from `pole_near_su`, `pole_upd_walk` and `pole_erase_walk`).

No cycle: `frames_erase` uses the fields `keep.cleanE`, `coinBuf`, `readC` and the checks; it does not use `bKeep` or `Run.bNoW`.

## The field

Narrowed (it asks less than the round 43 field):

```
bKeep : ∀ n, n < ix g → ∀ k, ResidU(seq(a + n), inp(a + n), k) → Asked(early(n), seq(a + n), inp(a + n), k) → BcR(tr k)
        (round 43: ResidU(…) → BcR(tr k))
```

`Asked` is a condition on the frame's start and the instruction's place. No field is added or removed. On the route `Asked` holds everywhere (`Run.askedAll`), so the field asks at the same instructions as the round 43 field, except that the store of `ErACM` on the frames before the touch's frame is never reached.

Signatures: `route_1_1`, `Run.bNoW`, `Run.ctlR`, `Run.ctl6` unchanged. `PoleNear.nCheck_of` takes a third check (`PoleErase.eCheck`).

## Measured

On the ROM (natively):

| check | result | time, memory |
|---|---|---|
| the walk's table (`pole-keep erase`: the search of `PoleCoin` with the guard of `FrameKeep`) | 5,314 states, 0 failures; 0 states at the store of `ErACM`; 21 states right after a read with the pieces | |
| `eCheck` (`pole-keep erase`) | true | 0.6 s, 0.1 GB |
| the private `Proof.PoleErase` in a full `prove.py` | built | 1.6 s |
| the private `Proof.PoleNear` (`sCheck ∧ uCheck`, then `nCheck`) | built | 147 s |

`pole-keep parser FM2 96` (exit 0):

| | TAS | random 900–1089 | random from the first control |
|---|---|---|---|
| frame starts in control above ground | 608 | 14,318 | 25,980 |
| of them without the coin's map | 0 | 0 | 0 |
| stores of `ErACM` above ground | 0 | 0 | 0 |
| stores where the narrowed `bKeep` is asked (`ResidU` and `Asked`, every frame counted as before the touch's frame) | 0 | 0 | 0 |

## What is not proved

* `bKeep` at the store of `ErACM` on the touch's frame: the fields `coinBuf` and `readC`, which the walk needs, are asked only on the frames before it.
* `bKeep` at the other places of `ResidU`: the vine's store and that of `HandleEToBGCollision`; the head's two stores and the updater's store on a frame that does not start with `InvS` or after the frame's first store of the routine, the mode or the task by its address; the updater's store where the machine does not have `InvU` ([the saved rows and low bytes](f-6-17-27-PoleSaved.md) give `InvU` from `KeepA` only through `Run.bNoW`, which uses `bKeep`, so they do not remove this part).

Round 45 ([the saved bytes and the block buffer's column, followed together](f-6-17-29-PoleUpdRun.md)): `Asked(M,i,k) := noCtl≤(k) → pc(tr k) = eSt → ¬ColMap(M)` (no `early`; `noCtl≤(k)`: no store of the routine, the mode or the task by its address up to `k`). The prefix lemmas `key_pre`, `pc_pre`, `frame_erase_pre`, `frames_erase_pre` and `frames_eraseTo` show that no frame up to the touch's frame reaches the store of `ErACM` before its first such store, with `coinBuf` and `readC` asked on the touch's frame too, up to that store. So `bKeep` is not asked at that store on the touch's frame either, up to there. `Run.eraseNo` and `Run.askedAll` cover every frame up to the touch's frame.

**Files.** `Theorems/PoleErase.lean` (new); `Theorems/PoleUpd.lean` (`PoleNear.nCheck`, `nCheck_e`, `nCheck_of`); `Theorems/PoleJoin.lean` (`bKeep`, `Run.bNoW`, `Run.eraseNo`, `Run.askedAll`); `Main.lean` (`genPoleErase`, `genPoleNear`, `pole-keep erase`, the parser's round 44 counters).
