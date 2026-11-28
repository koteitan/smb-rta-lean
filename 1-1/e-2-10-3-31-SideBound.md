[← Back](README.md) | [English](e-2-10-3-31-SideBound.md) | [Japanese](e-2-10-3-31-SideBound-ja.md)

# The side timer stays at most the push's value, and a frame that ends with that value ends with the speed 0

Case B of the field `Moves.stop` ([A frame that the clamp stops ends at the screen's left edge](e-2-10-3-23-StopClamp.md)) was a frame that starts left of the screen's left edge after a frame that ended with the side collision's timer at the push's value. Round 41 proved that the master timer control is 0 on every frame of part e's run ([The master timer control stays 0 on every frame in control](e-2-10-3-30-TimerZero.md)). Here three walks of one frame bound the side timer across frames and show that a frame that ends with the push's value ends with the speed 0. From the speed 0 one frame moves him by at most 1 px up to the scroll handler. So case B is a theorem, and the field `Moves.stop` no longer asks it.

**Claim (round 42).** Write

```
s(m)   = the side collision's timer at m        t = the push's value (PushTimer.pushT, 16, read from the push's code)
v(m)   = his speed at m                         tc(m) = the master timer control at m
n₀     = the first arrival at the player's routine;  Q = the scroll handler's call (PlayerSubs)
```

1. `SideBound.frame_side`: take a frame from `m` in control that comes to the player's routine, with the hypotheses of `PushTimer.pix_end` (it starts in the idle loop in control, `CleanK` of `FrameKeep.guardE` on each instruction, no store to the routine, the mode or the task by address, the area's values; from Q on, each instruction meets `PositionKeep.PosW` and, at a store that may reach the timer, `PushTimer.SideW`). Then

```
tc(m) = 0 ∧ s(m) ≤ t  →  s(frame m i) ≤ t  ∧  (s(frame m i) = t → v(frame m i) = 0)
```

2. `SideBound.side_subs`: on such a frame, s(Q) < t.
3. `SideBound.v0_step`: for a state `s` in the domain of `hstep` with the speed 0 and any input `i`,

```
sbyte (hstep s i).v ≤ 16        (so the move up to Q is at most 16·16 = 256, that is 1 px)
```

4. On the frames of `SurfaceFrames.OnFrames` (`seq j` is the end of counted frame `j`):

```
OnFrames.frameSide : tc(fm j) = 0 ∧ s(fm j) ≤ t  →  s(seq j) ≤ t ∧ (s(seq j) = t → v(seq j) = 0)     (1 ≤ j < g)
OnFrames.sideAll   : ∀ j < g,  s(seq j) ≤ t
OnFrames.sideStop  : 1 ≤ j < g ∧ s(seq j) = t  →  v(seq j) = 0
OnFrames.stopB     : 1 ≤ j < g, Clean(a), Far(a), a = seq (j − 1),
                     pixel16(a) < left16(a) ∧ s(a) = t  →  ∀ k ≥ arrAt, pc(trace k) = PlayerSubs → P(trace k) ≤ P(a) + 256
```

`OnFrames.stopAt` uses `stopB` in place of case B of the field. The new field is

```
Moves.stop : ∀ k ≥ n₀, pc(trace k) = PlayerSubs → 0 < v(Q) → v(b) = 0 → P(b) = P(Q) →
             left16(Q) < pixel16(Q) → s(b) = t → P(Q) ≤ P(a) + 256          (Q = trace k, b = the frame's end)
```

It asks less than before: only case A, a frame right of the screen's left edge at the scroll handler that ends with the side timer at the push's value.

At control: `Start` has a new part `sideS`, s(m) = s(B.m), which `start_of_state` proves from the rows of the side pipe's change (`rowStart` asks it of each state with control). `numbersCheck` asks s(B.m) ≤ t and tc(B.m) = 0, and `AreaRun` holds them as `side₀` and `tc₀`.

Axioms of the new theorems: `propext`, `Classical.choice`, `Quot.sound`. No game data: the timer's index is the operand of the scroll handler's load of it, the push's value is read from the push's code.

**Proof.** Three walks of TaintRun's abstract machine, one for each piece of the frame, and the potential of `Potential`.

* Walk 1, from the frame's start to the first arrival at the player's routine. For 1 ≤ s(m) < t, round 29's walk gives s(n₀) = s(m) or s(m) − 1 (`SideTimer.side_at`), so s(n₀) < t. For s(m) = 0 and s(m) = t the walk of `CtrlKeep` that follows the master timer control starts from states on which both bytes are known: tc 0, and s 0 or t (`startS`, `ksOf`). With both known the timers' routine takes one branch: it skips 0, and it decrements t. At the cut the walk asks that s is known to be 0, or t − 1 (`cfgS`, `side_cutS`). The table's states with other values of the pause byte are not joined (as in `SideTimer.sideTable`). With them joined the check was false: the paused path keeps t, the other path has t − 1, and after the pause's skip both come to the same places, where the search joined them.
* Walk 2, from the player's routine to the scroll handler's call: `PlaceKeep.keep_place` keeps s (round 28).
* Walk 3, from the scroll handler's call to the frame's end: the walk of `PushTimer` (`PushTimer.walkKS`, with its guard `guardS`, which protects s and his speed) from Q, with s followed (`sbCfg`, `side_end`). It stops following s just before a store of it by its address, which is the push's. At the frame's end it asks that s is still followed, or that s is known to be t and his speed known to be 0 (`finSB`): the push stores t to s and 0 to his speed on the same path, and the walk shows that on every path after it his speed stays known 0 to the frame's end. So the frame ends with s(Q) < t, or with s = t and v = 0.
* The frames not counted keep s (`OnFrames.nearLag`, round 29), and every frame starts with tc = 0 (`OnFrames.tcStart`, round 41). By induction from control, every counted frame ends with s ≤ t (`OnFrames.sideAll`).
* Case B (`OnFrames.stopB`): the frame starts left of the edge, so it is not the first one (`OnFrames.notLeft0`, the edge at control). The frame before is counted and ends with s = t, so with v = 0 (`OnFrames.sideStop`). From the speed 0 the side he presses is not masked (`masked_clean`), and the move up to Q follows `hstep` and moves him by 16·v(Q) (`Moves.moveQ`, the part of `Moves.toAt` and `at_subs` that does not need the rest of the frame). By `v0_step`, v(Q) ≤ 16. The potential Φ = |V| + w of `Potential` rises by at most g_fast in a frame (`Potential.Facts`), Φ of a state with the speed 0 is its subspeed plus at most 2·c, and 256·v ≤ |V| ≤ Φ; the check on the ROM `v0Check` is 255 + 2·c + g_fast < 17·256.

The checks of `TimerZero` and of this file are now parts of `numbersCheck` (`Numbers.tzC`, `Numbers.sbC`, `AreaRun.tz`, `AreaRun.sb`), so the private file `Proof/TimerZero.lean` of round 41 is gone. The theorems of round 41 on the frames moved from `Theorems/TimerZero.lean` to `Theorems/SurfaceFrames.lean`, because `OnFrames.stopAt` uses them; `Theorems/TimerZero.lean` keeps the walks.

**Measured.**

| check | what | result |
|---|---|---|
| native test (scratch) | the rows of the side pipe's change: the states with control know s as that of `B.m` | 2,280 states, 4 with control, all 4 know it, as 0 |
| native test (scratch) | walk 1 from s = 0: search; check | 10,482 states, 0 failures; true (1.2 s) |
| native test (scratch) | walk 1 from s = t, the table without the pause byte in its key | false (the paused path joined the other one) |
| native test (scratch) | walk 1 from s = t, the pause byte in the table's key | 10,484 states, 0 failures; true (1.1 s) |
| native test (scratch) | walk 3: search; check | 20,499 states, 0 failures; true (2.6 s) |
| native test (scratch) | `v0Check` | true |
| private proof `Proof.PoleJoin` (`prove.py`) | `numbersCheck` with `TimerZero.check` and `SideBound.check` by `native_decide` | true; `prove.py` EXIT 0; `Proof.PoleJoin` builds in 269 s on a loaded machine (round 39: 184 to 224 s) |
| `surface-frames-check FM2 200` | `Moves` on every frame (the new `stop`, the old case B as `stopCaseBB`, the side timer's bound as `sideEndB`), and the frames of the old case B | 239,510 frames; `Moves` 0 failures in each of the 8 sets; 0 frames of the old case B |
| `route-check`, `edge-real`, `collide-real`, `pos-after-real`, `pos-keep-real`, `keep-frames-check`, `phase-frames-check`, `up-clean-u` | as in round 41 | exit 0, the same output as round 41's |

No measured frame starts left of the screen's left edge after a frame that ended with the side timer at the push's value, so the old case B was not seen on a real run; it is a theorem now all the same.

**What is not proved here.**

- Case A of `Moves.stop`: a frame right of the screen's left edge at the scroll handler that ends with the speed 0 at the position of the scroll handler and with the side timer at the push's value. Such a frame pushed him on this frame; the field asks that the position there is at most 1 px past the frame's start.
- `clampR` (the scroll lock 0 across frames): not changed this round. A test of walk 3 of `TimerZero` with the scroll lock in place of the master timer control (known 0 at the scroll handler's call, kept by the search): 299,810 states and no failure, but 298,690 of the table's states do not know the lock as 0. After the scroll handler two stores by address can set it on a frame in control: the fall below the screen (`PlayerHole`, which tests only his vertical page, and stores no routine byte on that frame) and the scroll lock's area object (the area's data, at even offsets that `AreaInv.Inv` does not bound). A proof needs a bound on his vertical page across the frames and round 38's bound on the parser's offsets.

Round 43 ([A push is undone on its frame only by the clamp or by a second push](e-2-10-3-32-PushCancel.md)): case A of `Moves.stop` is asked only on a frame that runs the clamp after the scroll handler, or the push again after a call of it that moved him.

Round 43 (measured only, a scratch evaluation): the same walk for the scroll lock, with the lock and his vertical page also protected by the walk's guard and followed by the search's record of lost bytes (`SideAcross.searchI` with both bytes in its list): 299,809 states, no failure. The lock is lost at exactly two instructions: the fall below the screen's store (it tests only that his vertical page is at least 2) and the flagpole's collision (the touch). His vertical page is lost at three stores through `X` in the objects' code. The search's stored states do not keep the lock (298,689 of them do not know it), which is the count of round 42; the record of lost bytes shows where it is really lost. So a proof needs both bytes protected on every instruction after the scroll handler (conditions on single instructions, or a larger `FrameKeep.guardE`), his vertical page below 2 across the frames, and the touch's frame apart.

**Files:** new `Theorems/SideBound.lean`; `Theorems/SurfaceFrames.lean` (`sideBytes`, `Start.sideS`, `rowStart`, `start_of_state`, five more parts of `numbersCheck`, `Numbers`, `AreaRun`, `Moves.moveQ`, the section of round 41 moved here, `OnFrames.frameSide`, `sideAll`, `sideStop`, `notLeft0`, `stopB`, `sideWAll`; `castleRowAt` lost a premise it did not use; `stopAt`, `movesAt`, `one_of_frames` and `vert_of` take `Potential.Facts`; the field `Moves.stop`; the scan's `stopB`, `stopCaseBB`, `sideEndB`, `MovesScan.caseB`); `Theorems/TimerZero.lean` (imports and its frames' section); `Main.lean` (no generator for `Proof/TimerZero.lean`; one count of `surface-frames-check`).
