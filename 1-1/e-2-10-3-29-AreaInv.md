[← Back](README.md) | [English](e-2-10-3-29-AreaInv.md) | [Japanese](e-2-10-3-29-AreaInv-ja.md)

# The area parser's pointer and offsets across frames, and the castle's start row on every frame

Round 38 ([The castle's start row on a frame whose area parser reads the area's data](e-2-10-3-28-AreaCastle.md)) proved the castle's start row on a frame whose area parser reads through the area data's pointer of control and loads only even offsets (`Good`). The field `castleRow` stayed for the other frames. Here each frame keeps these facts from its start to its end. So they hold on every frame from control on, and the field `castleRow` is gone. In its place there is a field on single instructions, `areaW`: after the scroll handler's call, no store through an index or a pointer writes the area data's pointer.

**Claim (round 39).** Write

```
m0           = the machine at control (above ground); P = AreaCastle.placesOf sy m0
z, z+1       = the two bytes of the area data's pointer (zero page); p = its value at m0
a            = the area data's offset (AreaDataOffset); o, o+1, o+2 = the three objects' offsets (AreaObjOffsetBuffer)
Inv(m)       := m[z] + 256·m[z+1] = p  ∧  m[a], m[o], m[o+1], m[o+2] are even
MissA(m)     := a store through an index or a pointer at m writes neither z nor z+1
StairIn(m)   := pc(m) = the staircase's read of its row table → Y(m) < the start value of the staircase's counter
CastleRow(m) := pc(m) = CRendLoop → X(m) ≤ 10
```

1. `AreaInv.frame_inv`: take a frame from `m` that starts in control and meets `CleanK` of `FrameKeep.guardE`, with no store to the routine, the mode or the task by its address, `AreaOK v`, `SideAcross.FactsAt`, the jumpspring's byte 0, and `Inv(m)`. Each of its instructions meets `StairIn`, and each instruction from the scroll handler's call on meets `MissA`. Let `n₀` be its first instruction at the player's routine. Then

```
∃ kq > n₀,  pc(trace kq) = PlayerSubs ∧ frame(trace kq) = frame(m) ∧ (∀ j, n₀ < j < kq → pc(trace j) ≠ PlayerSubs)
            ∧ (∀ j ≥ kq, frame(trace j) = frame(m) → CastleRow(trace j))
            ∧ Inv(frame m i)
```

2. `AreaInv.keep_noCutI`: a frame in control that does not come to the player's routine (a paused frame) keeps the six bytes of `Inv`.
3. `OnFrames.invAll`: `∀ j < g, Inv(seq j)`. At control it is `AreaRun.inv₀` (the six bytes are those of the box's machine, `Start.areaB`, and `Inv` holds there, `numbersCheck`). Each counted frame keeps it (`OnFrames.frameInv`), and so do the frames that are not counted between them (`OnFrames.invLag`).
4. `OnFrames.castleRowAt`: the old field `castleRow` (rounds 36 to 38), on every counted frame before the touch:

```
∀ j, 1 ≤ j → j < g → ∀ k n, arrAt ≤ k ≤ n → pc(trace k) = PlayerSubs → frame(trace n) = frame(fm j) → CastleRow(trace n)
```

5. The new field `OnFrames.areaW`:

```
areaW : ∀ j, 1 ≤ j → j < g → ∀ k n, arrAt ≤ k ≤ n → pc(trace k) = PlayerSubs → frame(trace n) = frame(fm j) → MissA(trace n)
```

**Why no bound on the offsets.** The parser adds 2 to the area data's offset (modulo 256) and copies it into an object's offset, so "even" is kept. Round 37 checked on the ROM that at every even offset from 0 to 254 a castle object starts at a row of at most 10, and the walk checks the row at the loop's head. So `Inv` asks only that the offsets are even. Round 38's `Good` also asked that they are at most the end mark's offset; that bound is not needed here.

**The walks.**

- From the frame's start to the first arrival at the player's routine, and on a frame that does not come there: for each of the six bytes, the walk of `CtrlKeep` follows the byte (no store before the arrival has a target that the walk does not know). So the bytes there are those of the frame's start (`AreaInv.keep_cutI`, `AreaInv.keep_noCutI`).
- From the arrival to the scroll handler's call: for each byte, the walk of `PlaceKeep` follows it (`AreaInv.keep_subsI`). For the pointer's two bytes the walk starts with the jumpspring's byte known to be 0. The player's move routine takes its index from that byte, so its stores through `X` have known targets. Without it the walk fails at the move routine's store of the pixel (from 14 of its table's states). On the route the byte is 0 at each frame's start by the field `state` (`CtlState.spring`), and the frames that are not counted keep it (`OnFrames.lagKeep`).
- From the scroll handler's call to the frame's end: the walk of `AreaCastle.walkC` with
  - the pointer known and protected (its `CleanK` from `CleanK` of `FrameKeep.guardE`, `SideAcross.MissB` and `MissA`: `AreaInv.cleanK_I`);
  - the offsets known even at the start (`AreaInv.setI`);
  - the two bytes of `SideAcross.InvB` (`SideAcross.setB`);
  - a split (`AreaInv.spI`, `AreaInv.cov_spI`) that asks nothing of the frame but `MissA` and `StairIn`. At each load or increment of the area data's offset, and at the decoder's load of an object's offset, it splits the offset into the values its known bits allow. Where states join, it forgets the offsets back to "even". It splits bit 7 of an object's length at its loads. At the staircase's read of its row table it splits `Y` below the counter's start value (by `StairIn`). It drops each piece whose store has a known target that is a byte of the pointer (by `MissA`).
  - At the loop's head it checks the row (`AreaCastle.okC`), and at the frame's end the facts of `Inv` (`AreaInv.finI`).

  Without `StairIn` the walk loses an object's offset: the staircase reads its row table at an index from its counter of steps, which lives across frames, and with an index past the table's end `RenderUnderPart` stores into the offsets. That is part f's field `PoleJoin.Run.stairRow` (round 38, [The staircase's read of its row table](f-6-17-21-PoleStair.md)). The route passes it to part e as the new hypothesis `hS` of `OnFrames.areaRun` (and of `quiet_upto`, `surface_of_frames`); `AreaRun.stair` holds it.

The search that makes the walk's table is no part of the proof: 299,811 states (203,728 in the table). The checks are `AreaInv.check`: the walk's check takes about 38 s natively and the follow walks 2.3 s. That is more than a few seconds. It runs once, in `numbersCheck` (`Numbers.invC`), in place of round 38's `AreaCastle.check` (22 s).

**The pointer (`areaW`).** Without `MissA` the walk does not prove that the stores after the scroll handler's call miss the pointer. With the pointer not protected, it stops at 74 instructions (at least: the search stops at each), all stores through `X` or `Y` that the walk does not know, most of them in the enemies' code (for example `EraseEnemyObject`'s `sta Enemy_Flag,x`, the hammer's `sta Enemy_State,y` with `Y` from `HammerEnemyOffset`, the balance platforms' stores with `Y` from `Enemy_State`). Round 38 measured that with `X` and `Y` in the table's key, `ObjectOffset` below 16 and `CurrentPlayer` 0 (set, not proved) there are still 7 such stores, in code for enemies that 1-1 does not have (the hammer, the balance platforms, Bowser). To prove them, the walk would need the enemies' kinds across frames (their identifiers come from the enemies' data through another pointer). That is not done. So the pointer is a field. It asks the same kind of thing as `FrameKeep.Frames.cleanE` (no store through an index or a pointer writes a protected byte), for two more bytes and only after the scroll handler's call.

`areaW` is not weaker than `castleRow`: `castleRow` asked the row only on a frame whose parser reads were not `Good`, and no measured frame had one; `areaW` asks every store after the scroll handler's call on every counted frame before the touch. It is a condition on single instructions, and it holds on every measured instruction.

**Fields.** Removed: `OnFrames.castleRow`. New: `OnFrames.areaW`. Used from part f: `PoleJoin.Run.stairRow` (as `AreaRun.stair`).

Axioms of the new and changed theorems: `propext`, `Classical.choice`, `Quot.sound`. There is no game data in the files: the bytes and routines are symbols or found in the program, and the pointer's value is read from m0.

**Measured.**

| check | what | result |
|---|---|---|
| ROM (`AreaInv.check`) | the walks above | true (about 40 s natively) |
| rows at control | the 6 bytes in every state of the rows of the side pipe's exit that has control | the 4 such states of `SideChangeSound`'s rows and the 4 of `SideChangeEnd`'s rows all know them, with the values of the box's machine (pointer = p, all four offsets even) |
| `surface-frames-check FM2 200` | `areaW`, `Inv` at each frame's start and end, `CastleRow` (new measures) | exit 0 (1:38:24, 2.2 GB): 8 sets, 239,510 frames; 0 frames with a store to the pointer after the scroll handler's call, 0 frames that do not start or end with `Inv`, 0 failures of `CastleRow`; the rest of the output is round 38's |
| `edge-real FM2 256` | as in round 38 | exit 0 (1:07:47, 72 MB): the output is round 38's (times aside) |
| `route-check` (the TAS, 1089 `02808080`, 996 with round 23's jump run), `up-clean-u`, `keep-frames-check 100`, `pos-keep-real 64`, `collide-real 200`, `pos-after-real 200` | as in round 38 | all exit 0; the outputs are round 38's (times aside) |

**What is not proved.** `areaW`. The other fields of 1-1-e-2-10-3 (`collide`, `CollideS`, `posW`, `clampR`, `endKeep`) are unchanged. Round 38's walk (`AreaCastle.castle_frame`) is no longer used by the route.

**Files:** new `Theorems/AreaInv.lean` (`offs`, `ptrI`, `bytes`, `Inv`, `invB`, `inv_of_B`, `inv_of_eq`, `MissA`, `missAB`, `stairRd`, `stairTop`, `StairIn`, `evenB`, `low_of_mem`, `mem_evenB`, `forgetE`, `sim_forgetE`, `forgetEO`, `spSt`, `cov_spSt`, `opnd1`, `zpx_eq`, `hitsPtr`, `not_hits`, `spI`, `cov_spI`, `setI`, `sim_setI`, `finI`, `inv_of_fin`, `guardI`, `cleanK_I`, `searchW`, `cfgW`, `startW`, `atW`, `cfgPW`, `checkW`, `springI`, `springW`, `pbCfgS`, `cfgPbS`, `checkF`, `check`, `check_parts`, `keep_cutI`, `keep_noCutI`, `subs_gen`, `springW_lt`, `keep_subsI`, `frame_inv`). Changed: `Theorems/SurfaceFrames.lean` (`areaBytes`, `Start.areaB`, `rowStart`, `start_of_state`, `numbersCheck`, `Numbers.invC`, `invB`, `invI` in place of `castleC`, the field `castleRow` replaced by `areaW`, `AreaRun.ai`, `inv₀`, `stair` in place of `cc`, `OnFrames.areaRun`, `OnFrames.invLag`, `OnFrames.frameInv`, `OnFrames.invAll`, `OnFrames.castleRowAt`, `quiet_upto`, `surface_of_frames`, `movesScan`), part f's `Theorems/PoleJoin.lean` and `Theorems/PoleParserRun.lean` (each call of `areaRun` and `surface_of_frames` passes `R.stairRow`), `Main.lean` (two counts in `surface-frames-check`), and the comments of `Theorems/AreaCastle.lean` and `Theorems/SideAcross.lean`.
