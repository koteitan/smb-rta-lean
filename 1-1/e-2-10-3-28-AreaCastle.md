[← Back](README.md) | [English](e-2-10-3-28-AreaCastle.md) | [Japanese](e-2-10-3-28-AreaCastle-ja.md)

# The castle's start row on a frame whose area parser reads the area's data

Round 36 added the field `castleRow` at the castle's loop of rows ([The stores that may reach the side timer, with two bytes kept across frames and the castle's start row](e-2-10-3-26-SideAcross.md)): at the loop's head the row is at most 10. Round 37 measured why it holds: above ground the area data's pointer has one value, the parser's offsets into the data are even, and in the area's data every castle object at an even offset starts at a row of at most 10. Here a walk over one frame proves the row on every frame where the parser's reads and loads are like that. The field is now asked only on the other frames.

Round 39: the field `castleRow` is gone. Each frame keeps the pointer and the offsets even, so the row is a theorem on every frame, and the route no longer uses `castle_frame` ([The area parser's pointer and offsets across frames, and the castle's start row on every frame](e-2-10-3-29-AreaInv.md)).

**Claim (round 38).** Write

```
m0           = the machine at control (above ground)
z, p         = the area data's pointer (a zero page address; the high byte is next) and its value at m0
a            = the area data's offset (AreaDataOffset)
o            = the three objects' offsets (AreaObjOffsetBuffer: o, o+1, o+2)
e            = the first even offset of the end mark in the area's data at p (the end mark is the operand of the compare after the
               parser loop's first read through z)
Good(m)      := (m runs LDA (z),Y                         → m[z] + 256·m[z+1] = p)
              ∧ (m runs LDY a                             → m[a] is even ∧ m[a] ≤ e)
              ∧ (m is at the decoder's LDY o,X ∧ X(m) < 3 → m[o+X] is even ∧ m[o+X] ≤ e)
CastleRow(m) := pc(m) = CRendLoop → X(m) ≤ 10
```

`AreaCastle.placesOf sy m0` finds z, p, a, o, e and the parser's places from the symbols, the program and m0.

1. `AreaCastle.castle_frame`: take a frame from `m` that starts in control and meets `CleanK` of `FrameKeep.guardE`, with no store to the routine, the mode or the task by its address, and with `AreaOK v`. Let `n₀` be the first instruction at the player's routine. If every instruction of the frame from the scroll handler's call on is `Good`, then the row is at most 10 from there to the frame's end:

```
(∀ k n, n₀ ≤ k ≤ n → pc(trace k) = PlayerSubs → frame(trace n) = frame(m) → Good(trace n))
  → ∃ kq > n₀,  pc(trace kq) = PlayerSubs ∧ frame(trace kq) = frame(m) ∧ (∀ j, n₀ < j < kq → pc(trace j) ≠ PlayerSubs)
                ∧ ∀ j ≥ kq, frame(trace j) = frame(m) → CastleRow(trace j)
```

   The ROM check is `AreaCastle.check sy m0 v (placesOf sy m0)`, in `numbersCheck` (`Numbers.castleC`, `AreaRun.cc`).
2. The field `castleRow` of `OnFrames` has a new premise: a frame that has, after the scroll handler's call, an instruction that is not `Good`.

```
castleRow : ∀ j, 1 ≤ j → j < g → side(seq j) ≠ t₁₆ →
              (∃ k n, arrAt ≤ k ≤ n ∧ pc(trace k) = PlayerSubs ∧ frame(trace n) = frame(fm j) ∧ ¬Good(trace n)) →
              ∀ k n, arrAt ≤ k → k ≤ n → pc(trace k) = PlayerSubs → frame(trace n) = frame(fm j) → CastleRow(trace n)
```

3. `OnFrames.castleRowAt` is round 36's field (without the premise). On a frame with an instruction that is not `Good` it is the field. On another frame it is `castle_frame`, and the frame comes to the scroll handler's call once (`GuardE.subs_onceE`). `OnFrames.sideWAt` takes it in place of the field.

Axioms of the new and changed theorems: `propext`, `Classical.choice`, `Quot.sound`. There is no game data: the bytes and routines are symbols, the places are found in the program, the pointer's value is read from m0 and the end mark from the program.

**The walk.** It starts at the scroll handler's call (from `AfterKeep`'s first walk) and runs to the frame's end. It keeps nothing across frames. By `Good` it may (`AreaCastle.cov_spC`):

- at a read through z, set the pointer to p;
- at a load of a, split the offset into its even values from 0 to e;
- at the decoder's load of an object's offset, forget a and split the object's offset into its even values from 0 to e;
- at a load of an object's length, split bit 7 of it (the object is new or not), so that the parser's two tests of it agree.

With the pointer and the offset known, the parser's reads of the area's data give exact bytes of the program. So the walk knows which object the parser decodes, which routine the dispatch calls, and at the castle's routine the row. To let states join it forgets the four offsets and `Y` after the parser loop's call of the decoder, at the dispatch for another routine than the castle's, and at the loop's branch for an object that is not new, and the four offsets at the loop's test of the length. At the loop's head it checks the row (`okC`): in the area's data no castle object at an even offset up to e starts at a row above 10. The bound e keeps the walk out of the bytes after the end mark.

The search that makes the table is no part of the proof: 141,699 states. The check takes about 22 s natively (more than a few seconds); it runs once, in `Proof.PoleJoin`'s `numbersCheck`. Its key keeps `X`, `Y`, the slot, the two zero page bytes that the dispatch adds and bit 7 of the slot's length apart in the parser's code.

**Fields.** Changed: `OnFrames.castleRow` (asked only on a frame with an instruction that is not `Good` after the scroll handler's call). Removed: none. New: none.

**Measured.**

| check | what | result |
|---|---|---|
| `surface-frames-check FM2 200` | frames with an instruction after the scroll handler's call that is not `Good` (new measure); `castleRow` (now asked only on those frames) | exit 0 (1:24:44, 1.1 GB): 8 sets, 239,510 frames; 0 frames with an instruction that is not `Good`, so no measured frame asks `castleRow`; 0 failures; the rest of the output is round 37's |
| `edge-real FM2 256` | as in round 37 | exit 0 (59:24, 72 MB): the output is round 37's (times aside) |
| `route-check` (the TAS, 1089 `02808080`, 996 with round 23's jump run), `up-clean-u`, `keep-frames-check 100`, `pos-keep-real 64`, `collide-real 200`, `pos-after-real 200` | as in round 37 | all exit 0; the outputs are round 37's (times aside) |

**Files:** new `Theorems/AreaCastle.lean` (`walkC`, `tableOKC`, `LiveC`, `cover_liveC`, `live_stepC`, `okC_all`, `CP`, `Good`, `goodB`, `splitAt`, `even0`, `evenAt`, `with7`, `splitBit`, `setPtr`, `forgetK`, `forgetO`, `oldObj`, `spC`, `cov_spC`, `okC`, `okC_row`, `findJsr`, `wordAt`, `placesOf`, `fbOf`, `keyC`, `searchC`, `cCfg`, `atC`, `cfgPC`, `check`, `castle_frame`). Changed: `Smbrta/Syms.lean` and `tools/smb-symbols.txt` (11 symbols: `AreaData`, `AreaDataOffset`, `AreaObjOffsetBuffer`, `AreaObjectLength`, `ObjectOffset`, `ProcessAreaData`, `DecodeAreaData`, `CastleObject`, `WaterPipe`, `ChkLrgObjLength`, `GetAreaObjXPosition`), `Theorems/SurfaceFrames.lean` (the field `castleRow`, `OnFrames.castleRowAt`, `OnFrames.sideWAt`, `numbersCheck`, `Numbers.castleC`, `AreaRun.cc`, `OnFrames.areaRun`, `movesScan`), `Main.lean` (a count in `surface-frames-check`).
