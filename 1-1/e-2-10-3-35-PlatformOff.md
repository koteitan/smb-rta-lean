[← Back](README.md) | [English](e-2-10-3-35-PlatformOff.md) | [Japanese](e-2-10-3-35-PlatformOff-ja.md)

# Without the platforms' routines, a push that moved him is the last push of its frame

Round 44 ([After a push that moved him, the push runs again only from the platforms' side collision](e-2-10-3-34-PushPlatform.md)) asks the field `Moves.stop` on two kinds of frames (`ClampPlace.UndoP`): the clamp runs after the scroll handler's call `Q` with him far right on the screen, or after a call of the push that moved him the push runs again from the platforms' side collision. Here the second kind is gone. In its place there is a new condition on single instructions, the field `OnFrames.platNo`: from `Q` to the frame's end no instruction is at the entry of a platform's routine (`RunLargePlatform`, `RunSmallPlatform`). The enemies' routine runs these routines only for an enemy slot that holds a platform, and 1-1 has no platforms.

**Claim (round 45).** Write

```
Q = trace k      the scroll handler's call (PlayerSubs), the first one after the arrival at the player's routine;  b = the frame's end
s(m)             the side collision's timer at m;   t = the push's value (PushTimer.pushT, 16, read from the push's code)
pushes(n)        the push's own test at its entry n: true when this call moves him
PlatNo(m)  :=  pc(m) ≠ RunLargePlatform  ∧  pc(m) ≠ RunSmallPlatform
UndoC(k)   :=  ∃ n ≥ k in the frame,  pc(n) = the clamp's entry
UndoF(k)   :=  UndoC(k)  ∧  left16(Q) + 256 ≤ pixel16(Q) + amt₁          (amt₁ = the right clamp's amount, 16 px)
```

1. `PlatformOff.none_after`: take one frame from `m` in control with the hypotheses of `PushPlatform.plat_after`; the frame comes to `Q` at `kq`; from `kq` on each instruction meets `PositionKeep.PosW`, `PushTimer.SideW` at the stores that may reach the timer, and `PlatNo`; and s(Q) < t. Then for every instruction `r ≥ kq` of the frame with s(r) = t, and every `n ≥ r` of the frame:

```
s(n) = t   ∧   pc(n) ≠ the push's entry
```

2. `PlatformOff.cancel_frameZ`: with the hypotheses of `PushPlatform.cancel_frameP` and `PlatNo` from `Q` on,

```
P(b) = P(Q)  ∧  s(b) = t   →   UndoC(k)
```

3. `SurfaceFrames.OnFrames.cancelAtZ`: `cancel_frameZ` on each counted frame before the touch, with the field `platNo`.

**The fields.**

* New: `OnFrames.platNo : ∀ j, 1 ≤ j → j < g → ∀ k n, arr(j) ≤ k → k ≤ n → pc(trace k) = PlayerSubs → frame(trace n) = frame(fm j) → PlatNo(trace n)`.
* Narrowed: `Moves.stop` takes `PlatformOff.UndoF(k)` in place of `ClampPlace.UndoP(k)`. `UndoF` is the first case of `UndoP`, so the field asks less. The second case of `UndoP` (a second push from the platforms' side collision) is not asked any more.
* The new field is not weaker than the case it replaces: it is asked at every instruction after `Q` of every counted frame, where the old case was asked only on frames with a second push. But it is a condition on one instruction, and it says something simple about the game: no platform's routine runs.

Axioms of the new theorems: `propext`, `Classical.choice`, `Quot.sound`. No game data: `RunLargePlatform` and `RunSmallPlatform` are symbols (from the disassembly's labels).

**The field `moves` after frames that follow `hstep` (round 45).** The field `moves` (whose only part is `Moves.stop`) is used in two places: in `one_of_frames` at the first frame `h` that does not follow `hstep` (`surface_of_frames`), and in `quiet_upto` and `vert_of` on the frames before `J`. In both places every frame before it follows `hstep`. So the field asks `Moves` only there:

```
moves : 1 ≤ j ≤ T,  j < g,  Clean(seq (j − 1)),  (∀ i, 1 ≤ i < j → Follow(inp i, seq (i − 1), seq i))   →   Moves(seq (j − 1), fm j, pad j, arr j)
```

`OnFrames.stopAt`, `OnFrames.movesAt`, `one_of_frames` and `vert_of` take the new premise; `quiet_upto` and `surface_of_frames` give it. The field asks less than before. A frame that follows `hstep` ends at the model's position with the model's speed; a push sets the speed to 0 and moves him 1 px, so such a frame has no push (the reason; the proof below needs only the side timer). So `Moves.stop` is asked only at a frame after frames without a push, and what is left of it (`UndoF`: the clamp after `Q` with him at least 240 px right of the left edge) needs a bound on his place on the screen only over frames without a push. That bound needs no walls of the map.

**Proof.**

* The walk (`walkZ`, check `checkZ`). It is the walk of round 44 (`PushPlatform.walkKY`: TaintRun's abstract machine from `Q` to the frame's end, the timer s followed), with two changes:
  * it stops a path at the entry of a platform's routine (`cutZ`). The machine does not come there, by `PlatNo`. Its table is searched with the same stop (`zCfg`), so it has no state that only a platform's routine reaches;
  * at the push's entry it asks that the state follows s (`pushNone`). Round 44 asked that the state follows s or returns to the instruction after `SideC`.
* On the machine (`none_after`). As round 44's `plat_after`: every instruction of the frame from `Q` on is covered by a live state of the walk; a live state that follows s has s = s(Q) < t, so at an instruction with s = t the live state does not follow s; from there no live state follows s, it knows s = t, and by `pushNone` it is not at the push's entry.
* The frame (`cancel_frameZ`). As `PushPlatform.cancel_frameP`, by contradiction, with the chain of pieces `PushCancel.cancel_end`: if no clamp runs after `Q`, a call of the push that moves him returns with s = t, no push's entry comes after it (`none_after`), so the position stays to the end, against P(b) = P(Q).

**Measured.**

| check | what | result |
|---|---|---|
| native test (scratch) | `checkZ` (the walk on its table, and the chain from the frame's start) | true: the table has 7,117 states (round 44's `checkY`: 8,079), none at the push's entry, 0 states that fail the walk, 0 starts that fail |
| `surface-frames-check FM2 200` | frames with an instruction at the entry of a platform's routine from `Q` on (against `platNo`); the theorem as a check (`pushNone (a theorem)`: a second push only where a platform's routine runs); the narrowed field (`stop`) | 0 on all 8 sets (239,510 counted frames): no frame against `platNo`, no frame against `pushNone (a theorem)`, `stop`, `stop of round 44`, and 0 frames with case A's premises and `UndoF`. The rest of the output is that of round 44 |
| `surface-frames-check FM2 200` | the place p = pixel16 − left16 and Φ = p + 3·s at counted frame starts; frames that end with s ≤ 1 and the lock 0 and the place byte not p mod 256 | 0 such frames on all 8 sets. The largest p at a counted frame's start: 113, 112, 118, 120, 112, 112, 111 px, and 158 px on the overwritten states around the stairs; the largest Φ: 161, 160, 162, 167, 159, 159, 126, 158. These are over all counted frames, also after frames with a push. No counted frame starts with the lock not 0 (round 37's count, 0 on all 8 sets) |

**What is not proved here.**

* `platNo`. A proof needs a bound on the enemy slots' kinds across frames: the enemies' routine runs a platform's routine only for a slot whose kind is a platform's. The kinds come from the level's enemy data (read through its pointer and offset) and from other code that writes them (the power-up, the flag, the group enemies, the frenzy). So a proof needs walks that follow the enemy data's pointer and offset, as `AreaInv` follows the area data's, and that check the value of each store of a kind.
* `Moves.stop` on the frames of `UndoF` after frames that follow `hstep` (0 measured frames): the clamp runs after `Q` with him at least 240 px right of the screen's left edge. A frame moves him at most 3 px up to `Q`, so such a frame starts at least 237 px right of the edge. Over frames with pushes the place could grow (a push stops the scroll for 16 frames, and pushes against each step of a staircase could add up), but the field is asked only after frames without a push. There a potential bounds it. Write p(m) = pixel16(m) − left16(m) and s(m) the side timer, and Φ(m) = p(m) + 3·s(m). On a frame that follows `hstep`:
  * while the timer runs (s ≥ 1 at `Q`) the screen does not scroll, the place grows by the move (at most 3 px) and the timer falls by 1: Φ does not grow;
  * when the timer is 0 and the lock 0, the scroll moves the left edge by the move (place byte ≥ thr2), or by the move minus 1 (thr1 ≤ place byte < thr2), or not at all (place byte < thr1, or no move right): the place stays, grows by 1 up to thr2, or stays below thr1 + 3 (thr1, thr2 are the scroll handler's two thresholds, `ScrollRule.places`);
  * so Φ(seq i) ≤ max(Φ(seq 0) + 3, thr2 + 3) on every such frame, and at the first frame that does not follow `hstep` he is at most max(Φ(seq 0) + 6, thr2 + 6) px right of the left edge at `Q`, below 240 when Φ(seq 0) < 234.
  The pieces that a proof needs: the timer falls by exactly 1 up to the player's routine for every value up to 16 (`SideBound.side_cutS` proves it for 0 and for 16 only); the exact amount of the scroll (`ScrollRule.scroll_call` proves only Y ≤ X); the place byte equal to the place mod 256 at the frame's end whenever the side timer is at most 1 and the lock 0 (the field `endKeep` asks it only when the place byte is at least the first threshold); the scroll lock 0 on every counted frame (round 43 found it lost only at `PlayerHole` and at the touch; a proof needs the vertical page below 2); a frame that follows `hstep` keeps the position of `Q` and the side timer of `Q` unless the clamp runs (`PushCancel.cancel_end`); Φ at control (`B.m`; on the movie p = 56 px there, `edge-real`); and the position at `Q` from the model on the frames before (`at_subs` gives P(Q) = P(a) + 16·v(Q), but from `MovesAt`, which is built with the field `moves` itself). Measured: the place byte is p mod 256 at every counted frame's end with s ≤ 1 and the lock 0, and the lock is 0 at every counted frame's start (0 frames against on 239,510 frames).

**Files:** new `Theorems/PlatformOff.lean`. `Theorems/SurfaceFrames.lean` (`OnFrames.platNo`, `Moves.stop`, `OnFrames.moves`, `OnFrames.cancelAtZ`, `OnFrames.stopAt`, `OnFrames.movesAt`, `one_of_frames`, `vert_of`, `quiet_upto`, `surface_of_frames`, `numbersCheck` with `PlatformOff.checkZ`, `Numbers.pzC`, `AreaRun.pz`; the scan: `MovesScan.platRun`, `caseAUndoF`). `Smbrta/Syms.lean` and `tools/smb-symbols.txt`: the symbols `RunLargePlatform`, `RunSmallPlatform`. `Main.lean`: five counts of `surface-frames-check`.
