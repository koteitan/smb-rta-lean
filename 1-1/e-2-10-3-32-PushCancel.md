[← Back](README.md) | [English](e-2-10-3-32-PushCancel.md) | [Japanese](e-2-10-3-32-PushCancel-ja.md)

# A push is undone on its frame only by the clamp or by a second push

Case A of the field `Moves.stop` ([The side timer stays at most the push's value, and a frame that ends with that value ends with the speed 0](e-2-10-3-31-SideBound.md)) speaks of a frame that moves right at the scroll handler's call `Q`, where he is right of the screen's left edge, and that ends with the speed 0, at the position of `Q`, and with the side collision's timer at the push's value (a push on this frame). After `Q` only the clamp at the screen's edge and the push write his position (the field `posW`), and each push moves him by 1 px or not at all. So the position of `Q` at the frame's end needs a push and something that undoes it on the same frame. Here this is proved: such a frame runs the clamp after `Q`, or it runs the push again after a call of the push that moved him. The field `Moves.stop` is now asked only on such frames.

**Claim (round 43).** Write

```
Q = trace k    the scroll handler's call (PlayerSubs), the first one after the arrival at the player's routine;  b = the frame's end
s(m)           the side collision's timer at m;   t = the push's value (PushTimer.pushT, 16, read from the push's code)
P(m)           his position (page, pixel and fraction)
pushes(n)      the push's own test at its entry n (ImpedePosition.pushes of the side byte and the speed): true when this call moves him

Undo(k) :=  (∃ n ≥ k in the frame, pc(n) = the clamp's entry)
          ∨ (∃ n₁ < n₂, k ≤ n₁, n₂ in the frame, pc(n₁) = pc(n₂) = the push's entry ∧ pushes(n₁))
```

1. `PushCancel.cancel_frame`: take one frame from `m` in control with the hypotheses of `SideBound.frame_side` (it starts in the idle loop in control, `CleanK` of `FrameKeep.guardE` on each instruction, no store to the routine, the mode or the task by address, the area's values, the master timer control 0 and s ≤ t at its start; from `Q` on each instruction meets `PositionKeep.PosW` and, at a store that may reach the timer, `PushTimer.SideW`). Then

```
P(b) = P(Q)  ∧  s(b) = t   →   Undo(k)
```

2. `PushCancel.cancel_end` (the chain of pieces from `Q`): if no clamp runs after `Q`, no push runs after a call of the push that moved him, P(b) = P(Q), and an instruction outside the push and the clamp that starts with s(Q) ends with s(Q), then s(b) = s(Q).
3. `PushCancel.keep_x` (a walk of one frame from `Q`): an instruction of the frame from `Q` on, outside the push and the clamp, that starts with s(Q) ends with s(Q).
4. `ImpedePosition.routine_returnT`: `ImpedePosition.routine_return` with one more part: a call of the push that does not move him (`pushes` false) returns with the side timer of its entry.
5. `SurfaceFrames.OnFrames.cancelAt`: `cancel_frame` on each counted frame before the touch (the master timer control 0 at its start from `OnFrames.tcStart`, s ≤ t from `OnFrames.sideAll` and `OnFrames.nearLag`).

The field `Moves.stop` is narrowed. Before (round 42):

```
stop : ∀ k ≥ n₀, pc(Q) = PlayerSubs → 0 < v(Q) → v(b) = 0 → P(b) = P(Q) →
         left16(Q) < pixel16(Q) → s(b) = t → P(Q) ≤ P(a) + 256
```

Now:

```
stop : ∀ k ≥ n₀, pc(Q) = PlayerSubs → 0 < v(Q) → v(b) = 0 → P(b) = P(Q) →
         left16(Q) < pixel16(Q) → s(b) = t → Undo(k) → P(Q) ≤ P(a) + 256
```

It asks less than before: only frames that run the clamp after `Q`, or the push again after a push that moved him. `OnFrames.stopAt` gives `Undo(k)` from `OnFrames.cancelAt`. `cancel_frame` does not use the premises 0 < v(Q), v(b) = 0 and left16(Q) < pixel16(Q).

Axioms of the new theorems: `propext`, `Classical.choice`, `Quot.sound`. No game data: the timer's index is the operand of the push's store of it, and the check asks that it is the index the scroll handler reads.

**Proof.**

* The chain of pieces (as `PositionKeep.keep_end`). From `Q` the frame is cut at each instruction outside the two calls and at each entry of the push or the clamp. `PositionWriters.writers_end` gives `FrameW`: at the push's entry the machine is `Good`, a call returns outside the two calls, and a step into the inside of the calls comes from the inside or from an entry. No clamp runs, by the assumption. Along the chain:
  * an instruction outside the two calls writes no byte of the position (`ord_of`, from `PosW`), and keeps s when it starts with s(Q) (`keep_x`);
  * a call of the push that does not move him keeps the position and s (`ImpedePosition.routine_returnT`);
  * a call that moves him moves him by 256·δ with δ = ±1 (modulo 2²⁴). After it no push runs (the assumption), and no clamp, so every later instruction is outside the two calls and keeps the position (`rest_keep`). Then P(b) ≡ P(Q) + 256·δ, against P(b) = P(Q).
  So no call moves him, and the frame ends with s(Q). But s(Q) < t (`SideBound.side_subs`) and s(b) = t.
* The walk (`keep_x`, check `checkX`). It walks TaintRun's abstract machine from `Q` to the frame's end on the table of `SideBound`'s walk 3, where s is followed (TaintRun's counter), with two more conditions:
  * at each state: s is followed, or it is known to be t (`okJ`);
  * at each step: from a state that follows s at an instruction outside the push and the clamp, the step leads to a state that follows s (`xOK`).
  On the machine (`live_stepKX`, `coverKX`): every instruction of the frame from `Q` on is covered by a state of the walk. At an instruction with s = s(Q) the state follows s, since t ≠ s(Q); outside the two calls the next state follows s too, so the next instruction has s(Q).
* The push's summary. The check of `ImpedePosition` now also keeps the timer on the path of the push that does not move him (`prefixW`, `tailCheck`), so `run_bytesT`, `routineT` and `routine_returnT` say it. The old theorems are corollaries, with the same statements.

**Measured.**

| check | what | result |
|---|---|---|
| native test (scratch) | the states of walk 3's search at the push's entry | 8 states; 3 of them after a call that moved him (the timer known 16, the speed 0), all with the return address of the platforms' side collision |
| native test (scratch) | `checkX` (the walk, its table and the chain from the frame's start) | true, 2.9 s; the table has 8,079 states, 0 fail |
| native test (scratch) | `ImpedePosition.check` with the timer watched; `PositionKeep.pCheck` | true (0.8 s); true (5.3 s) |
| the ROM (scratch) | the places where `FrameKeep.storesTo` finds a store of the side timer by its address | two: the push's `STY`, and a match that starts at the operand of another instruction; so a scan of the whole ROM would not do, and the walk checks only the instructions it reaches |
| private proof `Proof.PoleJoin` (`prove.py`) | `numbersCheck` with `PushCancel.checkX`; `impede_position_check` with the timer watched | true; `prove.py` EXIT 0 (29 min on a loaded machine); `Proof.PoleJoin` builds in 308 s (round 42: 269 s; the other private proofs are about 10 % slower too) |
| `surface-frames-check FM2 200` | `Moves` on every frame: the narrowed field (`stop`), round 42's field (`stop of round 42`), this file's theorem (`cancel (a theorem)`); the frames of case A, of `Undo`'s two parts | 8 sets, 239,510 frames; `Moves` 0 failures in each set; frames with the premises of case A: 0 in every set; frames where the clamp runs after the scroll handler: 4,509 (0, 0, 2,207, 16, 253, 414, 1,619, 0); frames where the push runs again after a call that moved him: 0; so the narrowed field asks 0 measured frames |
| `edge-real FM2 256` | the same conditions on its 5 sets | the same output as round 42's: `movesScan` fails only on the old stored speed and `after` on frames that do not start clean; at most one call of the push in a frame; his place on the screen at the frames' starts at most 120 px |
| `route-check` (three runs), `keep-frames-check`, `phase-frames-check`, `up-clean-u`, `pos-keep-real`, `collide-real`, `pos-after-real` | as in round 42 | exit 0, the same output as round 42's (times aside) |

**What is not proved here.** `Moves.stop` on a frame with `Undo`. In the abstract walk a second call of the push after a push that moved him comes only from the platforms' side collision. And the clamp at the right edge can undo a push of +1 px when he is 15 px left of the right edge and Right is held: the clamp moves him 1 px left and stops him, then a push moves him 1 px right. Right of the left edge at the scroll handler, the clamp runs only when he is in the last 16 px of the screen or more than 255 px right of the left edge (round 32's evaluation of the clamp's choice). To remove the field: show that on part e's run the platforms' side collision does not run, and that at the scroll handler he is not in the last 16 px of the screen nor beyond it. `clampR` is not changed.

**Round 44.** Both parts of `Undo` are narrowed for the field: the clamp's part to frames where he is in the last 16 px of the screen at the scroll handler ([1-1-e-2-10-3-33](e-2-10-3-33-ClampPlace.md)), the second push's part to a push from the platforms' side collision ([1-1-e-2-10-3-34](e-2-10-3-34-PushPlatform.md)). For this `cancel_end` asks less: no entry of the push after the return of a call that moved him, from an instruction where the timer is at the push's value (`hnp`); `cancel_frame` keeps its statement.

**Files:** new `Theorems/PushCancel.lean`. `Theorems/ImpedePosition.lean` (`Sites.timer`, `prefixW`, the watch lists of `prefixCheck` and `tailCheck`, `run_bytesT`, `routineT`, `routine_returnT`). `Theorems/SurfaceFrames.lean` (the field `Moves.stop`, `OnFrames.cancelAt`, `OnFrames.stopAt`, `numbersCheck` with `PushCancel.checkX`, `Numbers.pxC`, `AreaRun.px`; the scan: `stopB` with `Undo`, `cancelB`, `caseAB`, `MovesScan.caseA`, `undo`, `clampAfter`, `pushAgain`). `Main.lean`: four counts of `surface-frames-check`.
