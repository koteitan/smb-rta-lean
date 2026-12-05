[← Back](README.md) | [English](f-6-17-29-PoleUpdRun.md) | [Japanese](f-6-17-29-PoleUpdRun-ja.md)

# The block objects' saved bytes and the block buffer's column, followed together

The field `bKeep` asks, at some stores through a pointer, that the store does not write the block buffer's column `B` (`PoleBcol.BcR`). Round 44 left two of its places that this round takes away:

1. The store of `ErACM` (the coin's erase) on the touch's frame. Round 44 showed that no frame before the touch's frame reaches it ([no frame before the touch's frame reaches the coin's erase](f-6-17-28-PoleErase.md)); the touch's frame was left, because the fields `coinBuf` and `readC` were asked only on the frames before it.
2. The store of `BlockObjMT_Updater` (the updater) where the machine does not have `PoleUpd.InvU` (the block objects' saved rows and low bytes at allowed values). Round 44 proved `InvU` from `PoleUpd.KeepA` ([the saved rows and low bytes](f-6-17-27-PoleSaved.md)), but through the walk of `PoleBcol`, which needed `Run.bNoW`, which used `bKeep` at exactly this place: a cycle (round 44's verifier).

Here (1) is done by asking `coinBuf` and `readC` on the touch's frame too, up to its first store of the routine, the mode or the task by its address. (2) is done by one induction on the instructions of a frame that proves `InvU` and the facts of the walk of `PoleBcol` together, so that neither needs `bKeep` at the updater's store. `KeepA` becomes a field (`keepA`).

## Words

```
tr_n(k)       := trace(all n, inp n, k)              the k-th instruction of frame n (all n = seq(a + n), inp n its input)
noCtl_n(k)    := ∀ j < k, CtlStore(tr_n j) = false   no store of the routine, the mode or the task by its address before k
noCtl≤_n(k)   := ∀ j ≤ k, CtlStore(tr_n j) = false
eSt           = the store of ErACM                                                     (PoleErase.eStOf)
uSt           = the updater's store: the first STA (zp),Y of BlockObjMT_Updater        (PoleUpd.UP.st)
pSt           = the area parser's store of a column                                    (PoleBcol.Bc.store)
ColMap(m)     = the coin's map: no coin's tile in the block buffers                    (PoleTileWalk.ColMap of PoleCoin.Coin.Q)
InvS(m)       = the block objects' offset is 0 or 1                                    (PoleOffset.InvS)
InvU(m)       = each saved row and low byte has an allowed value                       (PoleUpd.InvU)
BInv(m)       = B = (the parser's page · 16 + its column) mod 32, the column < 16      (PoleBcol.BInv)
NoW_B(x)      = no store through an index or a pointer at x writes B                   (PoleBcol.NoW)
KeepA(x)      = a store at x through an absolute address and an index, not settled by farStore and not one of the head's two saves, writes no saved byte
                                                                                       (PoleUpd.KeepA)
ResidU(M,i,k) = the places of bKeep that round 43 left                                 (PoleUpd.ResidU)
Asked(M,i,k)  := noCtl≤(k) → pc(tr k) = eSt → ¬ColMap(M)                               (PoleErase.Asked, round 45)
AskedU(M,i,k) := pc(tr k) = uSt → InvS(M) → noCtl(k) → ¬(InvU(M) ∧ BInv(M))            (PoleUpdRun.AskedU)
```

## The claims

**1. The coin's erase up to the touch's first such store** (`PoleErase.frames_erase_pre`, `PoleErase.frames_eraseTo`). With the walk of `FrameKeep` (every frame starts in control), the walk of `PoleErase` (`eCheck`) and the field `keep.cleanE`:

```
ColMap(seq 0) ∧ (∀ n < ix g, ∀ k, noCtl_n(k) → BufAt(tr_n k) ∧ ReadC(tr_n k))
  →  ∀ n < ix g, ColMap(all n) ∧ ∀ k, noCtl≤_n(k) → frame(tr_n k) = frame(all n) → pc(tr_n k) ≠ eSt
```

The frames before the touch's frame have no such store (`Frames.noStore`), so they are round 44's `frames_eraseAll`; the touch's frame starts with the map (the step of the frame before it) and the walk of `PoleErase`, which stops at such a store, covers it up to there (`key_pre`, `pc_pre`: the induction of round 44 with the hypotheses asked only before the instruction).

**2. The walk of `PoleBcol` up to a parser's store** (`PoleBcol.frame_bcol_pre`, `PoleBcol.frame_bcolF`). On a frame that starts with `BInv`, at a parser's store `d`, the store's facts (the ring's column, not `B`, not the control byte, no saved byte) hold if no instruction before `d` but a parser's store writes `B`:

```
BInv(all n) → ∀ d, (∀ j < d, frame(tr_n j) = frame(all n) → pc(tr_n j) ≠ pSt → NoW_B(tr_n j)) → pc(tr_n d) = pSt →
  StoreRing ∧ NoW_B(tr_n d) ∧ NoW_ctl(tr_n d) ∧ ∀ s ∈ saved bytes, NoW_s(tr_n d)
```

**3. One frame, `InvU` and `B` together** (`PoleUpdRun.joint_frame`). On a frame up to the touch's frame that starts with `InvS`, `InvU` and `BInv`, with `KeepA` before its first such store and `hN` (no store writes `B` at an instruction where, at the updater's store, the machine has `InvU`):

```
∀ d, noCtl_n(d) → InvU(tr_n d) ∧ ∀ j < d, frame(tr_n j) = frame(all n) → pc(tr_n j) ≠ pSt → NoW_B(tr_n j)
```

By induction on `d`: `hN` gives `NoW_B` at `d` from `InvU` at `d`; with `NoW_B` before `d + 1` the walk of `PoleBcol` knows the target of each parser's store up to `d` (claim 2), so each instruction up to `d` meets `KeepV` where it meets `KeepA` (`PoleUpd.keepV_of_A`), and the walk of `PoleUpd` gives `InvU` at `d + 1` (`PoleUpd.upd_frames`).

`hN` is `PoleUpdRun.bNoW_I`: what round 44's `Run.bNoW` did at one instruction (the walks of `PoleUncut`, `PoleUpd` and `PoleErase`), with the field `bKeep` asked only away from the updater's store on a frame with `InvS` before its first such store (`hb3`; `Run.bKeep3`): at that store `ResidU` asks the machine not to have `InvU` (`PoleUpd.notInv_of_residU`), and the induction gives `InvU`.

**4. The frames** (`PoleUpdRun.joint_frames`, `PoleUpdRun.invU_run`, `PoleUpdRun.askedU_none`). With `InvU(seq 0)`, `BInv(seq 0)`, `InvS` on every frame, `keepA`, `keepB`, `coinBuf`, `readC`, `keep` and `hb3`:

```
∀ n < ix g, InvU(all n) ∧ BInv(all n)
∀ n < ix g, ∀ k, noCtl_n(k) → InvU(tr_n k)
∀ n < ix g, ∀ k, pc(tr_n k) = uSt → noCtl_n(k) → ¬AskedU(all n, inp n, k)
```

A frame before the touch's frame has no such store, so claim 3 covers it whole, and it ends with both (`PoleBcol.frame_bcolF`, `PipeEntryRule.frame_trace`). On the run: `PoleJoin.Run.invUAll` (with `PoleUpdCtl.invU₀` and `PoleParserRun.bInv₀` at control it holds on the route) and `PoleJoin.Run.askedUNone`.

**5. `Run.bNoW`** (`PoleUpdRun.bNoW_of`; same signature as before). No store through an index or a pointer but `pSt` writes `B` on a frame up to the touch's frame:

```
(∀ n < ix g, ∀ k, ResidU → AskedU → Asked → BcR(tr_n k)) ∧ keepA ∧ keepB ∧ coinBuf ∧ readC ∧ keep
  →  ∀ n < ix g, ∀ k, frame(tr_n k) = frame(all n) → pc(tr_n k) ≠ pSt → NoW_B(tr_n k)
```

On a frame that starts with `InvS`, `InvU` and `BInv` claim 3 gives `InvU` at the updater's store; on the others `AskedU` holds there.

## No cycle

| theorem | fields of `PoleJoin.Run` it uses |
|---|---|
| `PoleErase.frames_eraseTo`, `Run.eraseNo`, `Run.askedAll` | `keep` (`cleanE`, `clean`, `noStore`), `coinBuf`, `readC` |
| `PoleUpdRun.joint_frame` | `keep.cleanE`, `keepB`, `keepA` (and `hN`) |
| `PoleUpdRun.joint_frames`, `invU_run`, `askedU_none`; `Run.invUAll`, `Run.askedUNone` | `keep`, `keepB`, `keepA`, `coinBuf`, `readC`, `bufAll` (for `InvS`), and `bKeep` only away from the updater's store on frames with `InvS` before their first such store (`Run.bKeep3`) |
| `Run.bNoW` (`PoleUpdRun.bNoW_of`) | `keep`, `keepB`, `keepA`, `coinBuf`, `readC`, `bKeep` |

None of them uses `Run.ctlR`, `Run.ctl6` or round 44's `PoleUpd.invU_allA`. So `Run.invUAll` does not use the part of `bKeep` that `AskedU` asks, and on the route (`InvU` and `BInv` at control) `AskedU` never holds at the updater's store: `bKeep` asks nothing there.

## The fields

* **Added:** `keepA`: `∀ n < ix g, ∀ k, noCtl_n(k) → KeepA(tr_n k)` (round 44's hypothesis `PoleUpd.KeepA` of `invU_allA`, now asked of the run, before each frame's first store of the routine, the mode or the task).
* **Narrowed:** `bKeep`: `∀ n < ix g, ∀ k, ResidU → AskedU → Asked → BcR(tr_n k)` (round 44: `ResidU → Asked(early(n), …) → BcR`). `Asked` no longer needs the frame to be before the touch's frame; `AskedU` is new. It asks less than the round 44 field.
* **Asks more:** `coinBuf` and `readC`: `∀ n < ix g, ∀ k, noCtl_n(k) → …` (round 35: `∀ n, n + 1 < ix g → ∀ k, …`). On the frames before the touch's frame `noCtl_n(k)` always holds (`keep.noStore`), so there they ask the same; on the touch's frame they ask it up to its first such store. They are not weaker than the round 35 fields.
* **Removed:** none.
* `PoleNear.nCheck` has a fifth part, `PoleBcol.bcolCheck` (`nCheck_b`); `Proof.PoleNear` gets it from `Proof.PoleBcol`.

Signatures: `route_1_1`, `Run.bNoW`, `Run.ctlR`, `Run.ctl6` unchanged. `Run.invUAll` takes no `hcB` and no `hK` (they are in `hcN` and the field `keepA`) and also gives `InvU` and `BInv` at each frame's start. `Run.eraseNo` covers every frame up to the touch's frame (`n < ix g`, up to its first such store); `Run.askedAll` takes `hn : n < ix g`. `PoleErase.Asked` takes no `early`.

## Measured

`pole-keep parser FM2 96` (the movie; random inputs from frame 900 to 1089; random inputs from the first control):

| | movie | random 900–1089 | random from control |
|---|---|---|---|
| instructions up to each frame's first store of the routine, the mode or the task | 3,116,556 | 52,722,654 | 92,839,687 |
| of them on a frame that has such a store | 5,550 | 42,484 | 63,661 |
| of them where `BufV` of the coin's places is false (`coinBuf`) | 0 | 0 | 0 |
| of them where `ReadC` is false (`readC`) | 0 | 0 | 0 |
| of them at the store of `ErACM` | 0 | 0 | 0 |
| frame starts above ground | 608 | 14,318 | 25,980 |
| of them without `InvU` or without `BInv` | 0 | 0 | 0 |
| the updater's stores where `AskedU` holds | 0 | 0 | 0 |
| stores where the new `bKeep` is asked (`ResidU`, `AskedU`, `Asked`) | 0 | 0 | 0 |
| stores of `keepA` | 16,370 | 202,432 | 266,383 |
| of them writing a saved byte | 0 | 0 | 0 |

So on these runs the touch's frame keeps the coin's map and reads no coin's tile outside the block buffers up to its first such store, every frame starts with `InvU` and `BInv`, and the new `bKeep` is never asked.

## Round 46

`joint_frame` now takes the step of `InvU` as a hypothesis (`joint_frameP`). On a frame that starts with the player's number 0 (`PoleEnemy.InvC`) the step comes from the walk of `PoleEnemy`, which needs `KeepA` only at the stores into the two screen buffers and the vine's table and the new one-state field `slots`; on the other frames from the walk of `PoleUpd` as here (`joint_frameC`, `joint_frameF`). So `keepA` is asked only where `PoleUpdRun.AskA` holds. `PoleNear.nCheck` has a sixth part, `PoleEnemy.aCheck`, and moved to `PoleEnemy`. See [the enemies' stores miss the block objects' saved bytes](f-6-17-30-PoleEnemy.md).

## What is not proved

* `keepA` (`PoleUpd.KeepA`). Measured this round (the searches are programs, no part of the proof):
  * `PoleKeepFar.farStore` already settles every store whose address is more than 255 below each saved byte. So `KeepA` is asked only at the 88 places of the code whose address is near a saved byte: the two screen buffers, the enemies' tables and the vine's table, in the same page of RAM.
  * The walk of `PoleUpd` with `PoleNear.missT` at each of those stores (`pole-keep saved probe2 none EX`, about 80 s, 4.2 GB) fails at 18 of them (and at the parser's store, which `PoleBcol` settles). With those left out (`EX`) it goes on and fails at the next stores of the same routines. Twelve more runs, each leaving out also what the run before failed at, end with no failure and 70 places left out: 54 stores into the screen buffers, the vine's `NextVO`, and 15 stores into the enemies' tables. The walk settles only 18 of the 88 places (the screen update's own reset, the routines of the relative position and of the offscreen bits, and routines of the title screen, the game's end and the warp zone). A narrowing of `keepA` by place would take only these 18 places out of it; it is not done.
  * Why the walk does not know the enemy's slot `X` (`pole-keep saved probe3`: the walk of `PoleUpd`, with the table's key holding `X` and `ObjectOffset` inside the enemies' loop, and a failure where the loop's body returns with `X` not known; 258,699 keys, 145 s, 5.2 GB): the body returns from `EnemiesAndLoopsCore` with `X` and `ObjectOffset` known. Then `FloateyNumbersRoutine` adds points: `AddToScore` reads `CurrentPlayer`, which the walk does not know, so the digit's index `Y` in `DigitsMathRoutine` is not known. Its store `sta DisplayDigits,y` may then reach the zero page through the RAM's mirror, so the walk forgets `ObjectOffset` there, and `UpdateNumber`'s `ldx ObjectOffset` gives an unknown `X`. It is not a join over callers.
  * With `CurrentPlayer` assumed 0 at each frame's start (an assumption of the probe only, given on the command line; 227,241 keys, 122 s), 6 of the 8 enemy places of round 44 pass: `CheckpointEnemyID`, `InitHammerBro`, `InitShortFirebar`, `InitDropPlatform`, `RunNormalEnemies`, `LargePlatformCollision`. `EraseEnemyObject` and `CMBits` still fail: on another path, through the large platform's drawing, the walk loses `ObjectOffset` too. The probe also loses `CurrentPlayer` itself on one path (at a store of the timers' loop `DecTimersLoop`), because its guard does not protect that byte.
  * The screen buffers: the index is the buffer's offset, which lives across frames (the screen update at a frame's start empties only the buffer that it draws). `NextVO`: the index is the vine's offset.
  * What would settle more: the walk of `PoleUpd` starting with `CurrentPlayer = 0` and protecting it. That fact is already proved at every frame's start up to the touch's frame (`PoleTileKeep.frames_keepY`, from the fields `keepB` and `bufAll`: `PoleTileKeep.watchB`, the player's number is 0), and `keepB` asks that no store through an index or a pointer writes it. Then the walk's precision on the large platform's path, and a bound across frames on the two buffers' offsets.
* `bKeep` at the other places of `ResidU`: the store of `ErACM` after the touch's first store of the routine, the mode or the task; the vine's store and that of `HandleEToBGCollision`; the head's two stores and the updater's store on a frame that does not start with `InvS`, or after the frame's first such store; the updater's store on a frame that does not start with both `InvU` and `BInv` (on the route there is no such frame, given the fields). (Round 48 narrows `bKeep` at `HandleEToBGCollision`'s store: [the blank block under an enemy misses the block buffer's column](f-6-17-31-PoleEToBG.md).)
* `coinBuf` and `readC` (now also on the touch's frame up to its first such store), `bufAll`, `keepB`, `stairRow`.

**Files.** `Theorems/PoleUpdRun.lean` (new); `Theorems/PoleErase.lean` (`Asked`, `of_not_asked`, `key_pre`, `pc_pre`, `frame_erase_pre`, `frames_erase_pre`, `frames_eraseTo`); `Theorems/PoleBcol.lean` (`key_preB`, `store_preB`, `frame_bcol_pre`, `frame_bcolF`); `Theorems/PoleUpd.lean` (`PoleNear.nCheck` with `bcolCheck`, `nCheck_b`, `nCheck_of`, `PoleUpd.notInv_of_residU`); `Theorems/PoleJoin.lean` (`coinBuf`, `readC`, `bKeep`, `keepA`, `Run.bNoW`, `Run.eraseNo`, `Run.askedAll`, `Run.bKeep3`, `Run.invUAll`, `Run.askedUNone`, `Run.ctl6`); `Main.lean` (`genPoleNear`, the parser's round 45 counters, `pole-keep saved probe2`, `pole-keep saved probe3`).
