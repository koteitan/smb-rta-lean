[← Back](README.md) | [English](e-2-10-3-33-ClampPlace.md) | [Japanese](e-2-10-3-33-ClampPlace-ja.md)

# Right of the left edge, the clamp after the scroll handler runs only in the last 16 px of the screen

Round 43 ([A push is undone on its frame only by the clamp or by a second push](e-2-10-3-32-PushCancel.md)) asks the field `Moves.stop` only on frames that run the clamp at the screen's edge after the scroll handler's call `Q`, or the push again after a call of it that moved him. Here the first case is narrowed to a condition on `Q`: on a frame in control where he is right of the screen's left edge at `Q` and the clamp runs after `Q`, he is at `Q` in the last 16 px of the screen or beyond it. The same theorem narrows the field `clampR`.

**Claim (round 44).** Write

```
Q = trace k      the scroll handler's call (PlayerSubs), the only one after the arrival at the player's routine
left16(m)        the screen's left edge (page and pixel);  pixel16(m) = his page and pixel
amt₁             the right clamp's amount (ClampSide.amt … 1, read from the ROM: 16)
Clamp(k)  :=  ∃ n ≥ k in the frame, pc(n) = the clamp's entry
```

1. `ClampPlace.far_frame`: take one frame from `m` in control with the hypotheses of `PositionWriters.writers_end` and the time of each instruction; `k` is the frame's only scroll handler's call after the arrival; at `k` the machine is `Good`, the right edge is the left edge plus 255 px (`RightEdge.Rel`), `EdgeStep.NearX` holds and the platforms' force on the scroll is 0; from `k` on no instruction of the frame is a cut of `EdgeStep.keep_r` (from the field `posW`). Then

```
left16(Q) < pixel16(Q)  ∧  Clamp(k)   →   left16(Q) + 256 ≤ pixel16(Q) + amt₁
```

2. `ClampPlace.stack_q`: at the scroll handler's call the stack is that of the player's routine (`FrameModel.ctrlStack`).
3. `ClampPlace.far_of_sel`: with the right edge 255 px right of the left edge (modulo 2¹⁶) and him right of the left edge, a choice of a clamp by the routine of the offscreen bits puts him at least `256 − amt₁` px right of the left edge.
4. `SurfaceFrames.OnFrames.clampFarAt`: `far_frame` on each counted frame before the touch (`k` once: `GuardE.subs_onceE`; `Good` and the edges at `Q`: `EdgeStep.keep_r`, `EdgeStep.keep_q`; the 255 px: `OnFrames.relAll`, `OnFrames.edgeLag`; `NearX`: `OnFrames.nearAt`; the platforms' force 0: `OnFrames.platQ`).

Two fields are narrowed.

`Moves.stop`, before (round 43):

```
stop : ∀ k ≥ n₀, pc(Q) = PlayerSubs → 0 < v(Q) → v(b) = 0 → P(b) = P(Q) →
         left16(Q) < pixel16(Q) → s(b) = t → Undo(k) → P(Q) ≤ P(a) + 256
```

now:

```
stop : … → s(b) = t → UndoP(k) → P(Q) ≤ P(a) + 256
UndoP(k) := (Clamp(k) ∧ left16(Q) + 256 ≤ pixel16(Q) + amt₁) ∨ (the second case of PushPlatform.UndoQ)
```

The second case is that of [After a push that moved him, the push runs again only from the platforms' side collision](e-2-10-3-34-PushPlatform.md). `OnFrames.stopAt` gives `UndoP(k)` from `OnFrames.cancelAtP` and `OnFrames.clampFarAt` (`ClampPlace.undoP_of`).

`clampR`, before (round 23):

```
clampR : ∀ j, 1 ≤ j < g → ∀ k n, arr ≤ k ≤ n → pc(Q) = PlayerSubs → 0 < v(Q) → v(seq j) = v(Q) →
           frame(n) = the frame → ClampR(trace n)
```

now one more premise before the conclusion:

```
           … → (left16(Q) < pixel16(Q) → left16(Q) + 256 ≤ pixel16(Q) + amt₁) → ClampR(trace n)
```

On the other frames no clamp runs after `Q` (`OnFrames.clampFarAt`), so `ClampR` at the clamp's entry holds there with nothing to show; `OnFrames.keepAt` splits on this. Both fields ask less than before.

Axioms of the new theorems: `propext`, `Classical.choice`, `Quot.sound`. No game data: the amount is read from the clamp's code, and the check `selCheck` runs over all 65,536 differences.

**Proof.**

* The routine of the offscreen bits (`ClampSide.chk_run`) and the scroll's part before it (`RightEdge.scroll_relA`) are pieces of known code. Round 44 makes each piece stop also at the clamp's entry, where its goal fails unless the goal is that entry (`ClampSide.InFrameA`, `pieceSY` and `pieceYA` with `stopA`). So a piece that succeeds does not come to the clamp's entry before its end: from `Q` the frame comes to the clamp's entry first at the end of the routine, and only when the routine's choice `ClampSide.selM` is a clamp.
* When the choice is no clamp, the routine ends at the scroll handler's return instruction, which is not the clamp's entry (`selCheck`). One step later the stack is that of `Q`, which is the stack of the player's routine (`stack_q`: a walk of `AfterKeep`'s first part, with the stack asked at its end `atS`). There the scroll handler's call is closed (`PositionWriters.Ph0` is false), while at a later clamp's entry it is open (`PositionWriters.AtW.phC`), and so it is open at every machine back to the one after the return (`PositionOrder.ph_down`): a contradiction. So no clamp's entry comes after `Q`.
* When the choice is a clamp: the left edge at the routine's start `Q₂` is that of `Q`, or moved right by `Y ≤ X` with the scroll allowed (`ScrollRule.scroll_call`); both the clamp's return and the scroll handler's return come to the instruction after the call, where the edge is that of the frame's end (`EdgeStep.keep_r`), so the two edges are equal. With `NearX` the scroll does not take the edge past him, so he is still right of it at `Q₂`, and `far_of_sel` gives the bound at `Q₂`, so at `Q` (his pixel is the same).
* `selCheck` (on the ROM): for every difference `d` of the right edge and his pixel, the routine chooses no clamp, or `d < amt₁`, or `255 ≤ d`. With the right edge = left edge + 255 and left < pixel, `d = left + 255 − pixel < 255`, so `d < amt₁`, which is the bound.

**Measured.**

| check | what | result |
|---|---|---|
| native test (scratch) | `ClampSide.checkAll` with the pieces that stop at the clamp's entry; `RightEdge.check` likewise | true (3.8 s); true (0.7 s) |
| native test (scratch) | `selCheck`; the differences where the routine chooses a clamp | true, `amt₁` = 16; a clamp exactly for `d < 16` (the right clamp) and for `d ≥ 255` (the left clamp) |
| native test (scratch) | `stackCheck` (the walk to `Q` with the stack asked there) | true (1.4 s) |
| `surface-frames-check FM2 200` | the frames where the clamp runs after `Q` and he is right of the left edge at `Q`; of them, those in the last 16 px (`clampFar (a theorem)`); the narrowed fields (`stop`, `clampR`) and the old ones (`stop of round 43`, `clampR of round 43`) | 239,510 frames (8 sets): the clamp after `Q` on 4,509 frames, on none of them with him right of the left edge at `Q` (0, so 0 in the last 16 px); FAILS 0 for `clampFar (a theorem)`, `stop`, `clampR`, `stop of round 43`, `clampR of round 43` (exit 0, 1 h 32 min) |

**What is not proved here.** A bound on his place on the screen across frames that keeps him out of the last 16 px at the scroll handler. A push sets the side timer to 16 and the scroll does not move while it runs, so a run that is pushed again and again (into each step of a staircase) could gain place on the screen; we found no condition on single frames that bounds it, and a bound would need the walls of the map. `clampR` also needs the scroll lock 0 across frames (round 42).

**Round 45.** `Moves.stop` takes `PlatformOff.UndoF`, which is this page's case of `UndoP` alone: the platforms' case is gone with the new one-instruction field `platNo` ([Without the platforms' routines, a push that moved him is the last push of its frame](e-2-10-3-35-PlatformOff.md)). And the field `moves` is asked only after frames that all follow `hstep`, so the bound on his place on the screen that would remove this case is needed only over frames without a push; that page gives a potential for it and the pieces a proof needs.

**Round 49: at the screen's left edge the clamp keeps his position** (`edge_frame`). On a frame in control where at the scroll handler's call `Q` the scroll is not allowed and his pixel is the left edge's, the routine of the offscreen bits sees the right edge 255 px right of him, and on this ROM it then chooses the left clamp (`selCheck` asks one more thing: `selD(255) = some 0`, `selCheck_255`). The left clamp's amount is 0 and the edge is his pixel, so at the first clamp's entry `n` after `Q` the clamp's target is his position:

```
¬Allows(Q) ∧ pixel16(Q) = left16(Q) ∧ no clamp's entry from Q up to n ∧ pc(n) = the clamp's entry  →  target(trace n) = P(trace n)
```

The proof follows the case of a clamp in `far_frame`: the left edge at the routine's start `Q₂` is that of the instruction after the call (through the clamp and its return), which `ScrollRule.scroll_call` gives as that of `Q` when the scroll is not allowed; the routine comes to the clamp's entry with `Y = 0` at its end (`ClampSide.chk_run`), no instruction before it is at the clamp's entry, so it is `n`. The frame's part is `SurfaceFrames.OnFrames.clampEdge`. Files: `Theorems/ClampPlace.lean` (`selCheckE`, `selCheck_255`, `edge_frame`).

**Files:** new `Theorems/ClampPlace.lean`. `Theorems/ClampSide.lean` (`AvoidN`, `InFrameA`, `stopA`, `pieceSY` and `pieceYA` with the stop at the clamp's entry; `side_run`, `fin_run`, `loop_run`, `chk_run` give `InFrameA`). `Theorems/RightEdge.lean` (`Places.cl`, `pieceOKA`, `piece0A`, `scroll_relA`; `scroll_rel` keeps its statement). `Theorems/SurfaceFrames.lean` (`Moves.stop`, `clampR`, `OnFrames.clampFarAt`, `keepAt`, `collideAt`, `readE`, `numbersCheck` with `selCheck` and `stackCheck`, `Numbers.selC`, `stkC`, `AreaRun.cp`, `cs`; the scan: `clampFarB`, `MovesScan.clampRight`, `clampFar`, `caseAUndoP`). `Main.lean`: three counts of `surface-frames-check`.
