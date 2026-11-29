[← Back](README.md) | [English](e-2-10-3-34-PushPlatform.md) | [Japanese](e-2-10-3-34-PushPlatform-ja.md)

# After a push that moved him, the push runs again only from the platforms' side collision

Round 43 ([A push is undone on its frame only by the clamp or by a second push](e-2-10-3-32-PushCancel.md)) asks the field `Moves.stop` only on frames that run the clamp after the scroll handler's call `Q`, or the push again after a call of it that moved him. Here the second case is narrowed: after the return of a call of the push that moved him, every later call of the push on that frame comes from the platforms' side collision (`PlatformSideCollisions`, whose call of the push is at `SideC`). The reason in the code: the collision with the background calls the push at most once in its run and leaves right after it; a walk checks this on the ROM.

**Claim (round 44).** Write

```
Q = trace k      the scroll handler's call (PlayerSubs), the first one after the arrival at the player's routine;  b = the frame's end
s(m)             the side collision's timer at m;   t = the push's value (PushTimer.pushT, 16, read from the push's code)
ret(m)           the return of a call at its entry m: the two bytes on the stack, plus 1 (ImpedePosition.returnPc)
platRet          SideC + 3: the instruction after the platforms' side collision's call of the push (a JSR of 3 bytes)
pushes(n)        the push's own test at its entry n: true when this call moves him

UndoQ(k) :=  (∃ n ≥ k in the frame, pc(n) = the clamp's entry)
           ∨ (∃ n₁ < n₂, k ≤ n₁, n₂ in the frame, pc(n₁) = pc(n₂) = the push's entry ∧ pushes(n₁) ∧ ret(n₂) = platRet)
```

1. `PushPlatform.plat_after`: take one frame from `m` in control with the hypotheses of `PushCancel.keep_x`; the frame comes to `Q` at `kq`; from `kq` on each instruction meets `PositionKeep.PosW` and, at a store that may reach the timer, `PushTimer.SideW`; and s(Q) < t. Then for every instruction `r ≥ kq` of the frame with s(r) = t, and every `n ≥ r` of the frame:

```
s(n) = t   ∧   (pc(n) = the push's entry → ret(n) = platRet)
```

2. `ImpedePosition.routine_returnT` (round 44 part): a call of the push that moves him returns with s = `Sites.tval`, the operand of the instruction before the push's store to the timer; the check `checkY` asks that it is t.
3. `PushCancel.cancel_end` asks less (round 44): no entry of the push after the return of a call that moved him, from an instruction where the timer is `Sites.tval`.
4. `PushPlatform.cancel_frameP`: with the hypotheses of `PushCancel.cancel_frame`,

```
P(b) = P(Q)  ∧  s(b) = t   →   UndoQ(k)
```

5. `SurfaceFrames.OnFrames.cancelAtP`: `cancel_frameP` on each counted frame before the touch (as `OnFrames.cancelAt`).

The field `Moves.stop` is narrowed: its premise `UndoP(k)` ([Right of the left edge, the clamp after the scroll handler runs only in the last 16 px of the screen](e-2-10-3-33-ClampPlace.md)) has as its second case the second case of `UndoQ(k)`, with `ret(n₂) = platRet`. Round 43's second case had no condition on `n₂`'s caller. It asks less than before.

Axioms of the new theorems: `propext`, `Classical.choice`, `Quot.sound`. No game data: `SideC` is a symbol (from the disassembly's label), the check asks that the ROM has a `JSR` of the push there, and the timer's value is read from the push's code.

**Proof.**

* The walk (`walkKY`, check `checkY`). It walks TaintRun's abstract machine from `Q` to the frame's end on the table of `SideBound`'s walk 3, where s is followed (TaintRun's counter), as `PushCancel.checkX`, with two more conditions:
  * at each step: from a state that does not follow s, the step leads to a state that does not follow s (`yOK`);
  * at each state at the push's entry: the state follows s, or it knows the two bytes of the return on the stack and they give `platRet` (`pushRetOK`).
  With `PushCancel.okJ` a state that does not follow s knows it to be t.
* On the machine (`plat_after`). Every instruction of the frame from `Q` on is covered by a live state of the walk (`coverKY`). A live state that follows s has s = s(Q) < t; so at an instruction with s = t the live state does not follow s. From `r` on, by induction on the steps: the live state at `n` does not follow s, the next live state does not follow it either (`live_stepKY`), so it knows s = t, and the machine has s = t at `n + 1`. At a push's entry `n` the live state does not follow s, so by `pushRetOK` it knows the return, and the machine has the same two bytes (`returnPc_of_retK`).
* The frame (`cancel_frameP`). As `PushCancel.cancel_frame`, by contradiction, with the chain of pieces `PushCancel.cancel_end`. At a call of the push that moves him, its return `r` has s(r) = `Sites.tval` = t (`ImpedePosition.routine_returnT`), and a later entry of the push `n₂` has ret(n₂) = platRet (`plat_after`), which `¬UndoQ(k)` excludes; so no push runs after it, the position stays to the end, against P(b) = P(Q).
* `ImpedePosition`'s check asks the timer at the pixel's addition on the path that moves him (the cut `c1`), and the pixel's and the page's pieces keep it.

**Measured.**

| check | what | result |
|---|---|---|
| native test (scratch) | `checkY` (the walk on walk 3's table, and the chain from the frame's start) | true, 1.9 s; the table has 8,079 states, 0 fail, and every start at the scroll handler's call passes; one state of the table is at the push's entry: it does not follow the timer, and its return is the instruction after `SideC` |
| native test (scratch) | `ImpedePosition.check` with the timer's value on the pushing path | true, 0.6 s; `Sites.tval` = `PushTimer.pushT` = 16 |
| the ROM (scratch) | the calls of the push | three: a `JSR` at `SideC` (the platforms' side collision), a `JMP` (the foot check of the background collision) and a `JSR` (its side check, `StopPlayerMove`) |
| `surface-frames-check FM2 200` | the frames where the push runs again after a call that moved him, from the platforms' side collision; the theorem as a check (`pushPlat (a theorem)`); the narrowed field (`stop`) | 239,510 frames (8 sets): the push again after a call that moved him 0, from the platforms' side collision 0; FAILS 0 for `pushPlat (a theorem)` and `stop` (exit 0) |

**What is not proved here.** `Moves.stop` on a frame where after a push that moved him the platforms' side collision pushes him again (0 measured frames). To remove this case, show that the platforms' side collision does not run on part e's frames: it runs only for an enemy slot that holds a platform, so this needs a bound on the enemy slots' kinds across frames (the enemy data of the level and the other code that writes the kinds). And the clamp's case ([1-1-e-2-10-3-33](e-2-10-3-33-ClampPlace.md)).

**Round 45.** This case is not asked any more ([Without the platforms' routines, a push that moved him is the last push of its frame](e-2-10-3-35-PlatformOff.md)): with the new one-instruction field `OnFrames.platNo` (from the scroll handler's call on, no instruction is at the entry of `RunLargePlatform` or `RunSmallPlatform`) the walk of this page, stopped at those entries, reaches no push's entry after a push that moved him (`PlatformOff.none_after`). `Moves.stop` takes `PlatformOff.UndoF`, the first case of `ClampPlace.UndoP`. `plat_after` and `OnFrames.cancelAtP` stay as theorems.

**Files:** new `Theorems/PushPlatform.lean`. `Theorems/ImpedePosition.lean` (`Sites.tval`, the cut `c1`, the watch lists of `pixelCheck` and `pageCheck`, `run_bytesT`, `routineT`, `routine_returnT`). `Theorems/PushCancel.lean` (`cancel_end`'s hypothesis `hnp`). `Theorems/ClampPlace.lean` (`UndoP`, `undoP_of`). `Theorems/SurfaceFrames.lean` (`OnFrames.cancelAtP`, `OnFrames.stopAt`, `numbersCheck` with `PushPlatform.checkY`, `Numbers.pyC`, `AreaRun.py`; the scan: `MovesScan.pushPlat`). `Smbrta/Syms.lean` and `tools/smb-symbols.txt`: the symbol `SideC`. `Main.lean`: one count of `surface-frames-check`.
