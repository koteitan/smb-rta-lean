[← Back](README.md) | [English](e-2-10-3-36-StopParts.md) | [Japanese](e-2-10-3-36-StopParts-ja.md)

# After frames that follow `hstep`, the clamp never runs with him far right on the screen

Round 45 ([Without the platforms' routines, a push that moved him is the last push of its frame](e-2-10-3-35-PlatformOff.md)) asked the field `Moves.stop` only on a frame after frames that all follow `hstep`, and only where the clamp runs after the scroll handler's call `Q` with him at least `256 − amt₁` px right of the screen's left edge (`PlatformOff.UndoF`). Here that case is shown not to happen, and the field `Moves.stop` is gone, with the structure `Moves` and the field `OnFrames.moves`. The proof is a bound on a potential over the frames that follow `hstep`. It needs two new conditions on single states in place of the field `endKeep`.

**Claim (round 46).** Write

```
a = seq (j − 1)   the start of the counted frame j;  b = seq j  its end;  Q = trace k  a scroll handler's call (PlayerSubs) after the arrival
s(m)              the side collision's timer;  t = the push's value (PushTimer.pushT)
p(m)  := pixel16(m) − left16(m)                  his place on the screen (placeOf)
Φ(m)  := p(m) + 8·s(m)                            the potential (phiOf)
pfs(m)            his place byte (the byte the scroll handler compares with its thresholds thr1 < thr2);  lock(m) the scroll lock
X(m)              the byte the move stores for the scroll;  amt₁ the right clamp's amount
decT(s) := 0 if s = 0, else s − 1
PlaceB(m)  :=  s(m) ≤ 1  ∧  lock(m) = 0   →   pfs(m) = p(m) mod 256
Allows(Q)  :=  lock(Q) = 0 ∧ thr1 ≤ pfs(Q) ∧ s(Q) = 0 ∧ 1 ≤ X(Q) ≤ 128
Y(Q)       :=  X(Q) if thr2 ≤ pfs(Q) or X(Q) < two,  else X(Q) − 1      (two: a constant the scroll handler compares X with)
phiTop     :=  max(thr2, thr1 + 8, 8·t)
```

1. `StopParts.side_fall` (the timer falls by exactly one): on a frame that starts in control (`StartK`) at `m` with the master timer control 0 and s(m) ≤ t, and whose instructions meet `CleanK`, the timer at the first arrival at the player's routine is decT(s(m)), and so is that at the scroll handler's call.
2. `StopParts.scroll_exact`, `StopParts.scroll_callX` (the scroll's amount, exactly): from `Q` to the instruction after the call,

```
¬Allows(Q)  →  left16' = left16(Q)
 Allows(Q)  →  left16' = (left16(Q) + Y(Q)) mod 2¹⁶
```

3. `MoveScroll.move_xsG` (the pixel at `Q`, for every byte): with R the first arrival at the player's routine,

```
1 ≤ X(Q) ≤ 128   →   pixel16(Q) = pixel16(R) + X(Q)  ∧  X(Q) ≤ 8
otherwise         →   pixel16(Q) ≤ pixel16(R)
```

4. `Moves.moveQ` (round 42) and `Moves.moveQM` (new, for a frame whose pressed side is masked): P(Q) = P(a) + 16·v(Q).
5. `SurfaceFrames.OnFrames.placeQ`: p(Q) ≤ p(a) + 8 at each scroll handler's call `Q` of a counted frame.
6. `SurfaceFrames.OnFrames.phiStep`: on a counted frame that follows `hstep` (`Follow`), from a clean `a` with lock(a) = 0, PlaceB(a), s(a) ≤ t, the master timer control 0, the platforms' force 0 and the left edge's page not 255,

```
Φ(a) ≤ M  ∧  thr2 ≤ M  ∧  thr1 + 8 ≤ M  ∧  8·t ≤ M  ∧  M + 8 + amt₁ < 256   →   Φ(b) ≤ M
```

7. `SurfaceFrames.OnFrames.phiAll`: with lock 0 and `PlaceB` at each counted frame's start and Φ(seq 0) ≤ M, if frames `1 … h − 1` follow `hstep` then Φ(seq i) ≤ M for every i < h.
8. `SurfaceFrames.OnFrames.placeBound`: with M = phiTop, p(seq (h − 1)) + 8 + amt₁ < 256.
9. `SurfaceFrames.OnFrames.stopAt` without the field: its case A (the clamp after `Q` with left16(Q) + 256 ≤ pixel16(Q) + amt₁) is impossible, since `OnFrames.clampFarAt` gives that inequality and `placeQ` with `placeBound` gives p(Q) + amt₁ < 256.

**Fields.**

* Gone: `OnFrames.moves` (it held `Moves.stop` only); `OnFrames.endKeep`.
* New: `OnFrames.placeAll : ∀ j, 1 ≤ j → j + 1 < g → PlaceB(seq j)` and `OnFrames.lockAll : ∀ j, 1 ≤ j → j + 1 < g → lock(seq j) = 0`. Both are conditions on one state, the end of a counted frame.
* `placeAll` asks more than `endKeep` did. `endKeep` was `PlaceB` with the premise thr1 ≤ pfs; `placeAll` asks it below the threshold too. `endKeep` is now the theorem `endKeep_of_placeB`. `lockAll` is new; at control it is a theorem (below).
* So the round removes one field (`Moves.stop`) and asks a little more in two one-state fields. `platNo` stays: `OnFrames.cancelAtZ` uses it, and `phiStep` uses `cancelAtZ`.

At control (`seq 0`) the same facts are theorems: `Start` holds the place byte and the scroll lock (`scrollBytes`, `Start.scrollB`, from the rows), and `numbersCheck` checks at `B.m` that `PlaceB` holds, the lock is 0 and Φ(B.m) ≤ phiTop, that phiTop + 8 + amt₁ < 256, and `StopParts.checkAll`. `AreaRun` holds them (`sa`, `place₀`, `lock₀`, `phi₀`, `phiT`).

Axioms of the new theorems: `propext`, `Classical.choice`, `Quot.sound`. No game data: thresholds, amounts and the push's value are read from the code by `ScrollRule.places`, `ClampSide.amt`, `PushTimer.pushT`.

**Proof.**

* The timer (`side_fall`). `SideBound.side_cutS` proves the fall by one for one value of the timer, when walk 1 of `SideBound` checks that value. Round 42 checked it only for 0 and t. `StopParts.checkAll` runs the check for every value from 0 to t; `side_fall` takes the start value s and uses its check.
* The scroll (`scroll_exact`). The proof of `ScrollRule.scroll_of_facts` with the amount followed: the scroll handler adds Y to the left edge when it is allowed, and keeps the edge when it is not. The check is `ScrollRule.check`, as before.
* The pixel at `Q` (`move_xsG`). From the facts of the move's digits (`xsCheck`): when X is from 1 to 128, it is at most 8; when it is not, the move did not go right.
* One frame (`phiStep`). By `OnFrames.frameAtQ`: at `Q` the left edge is that of `a`, the place byte and the lock are those of `a`, and s(Q) = decT(s(a)); at `b` the left edge is that of `Q`, moved by Y when allowed; s(b) is s(Q), or t with a push. By `OnFrames.followPos` (the frame follows `hstep`), P(b) = P(Q). Then
  * s(Q) ≥ 1: no scroll, p(Q) ≤ p(a) + 8 and s(Q) = s(a) − 1, so Φ(b) ≤ Φ(a).
  * s(Q) = 0, not allowed: p(b) = p(Q) ≤ p(a) + 8, and either X is out of range (p(Q) ≤ p(a)) or pfs < thr1, where `PlaceB` gives p(a) < thr1 (p(a) ≤ M < 256): Φ(b) < thr1 + 8 ≤ M.
  * s(Q) = 0, allowed: the edge moves by X or X − 1, so p(b) = p(a), or p(a) + 1 below thr2 (`PlaceB` again): Φ(b) ≤ M.
  * a push at the end (s(b) = t): then the clamp ran after `Q` with him far right (`cancelAtZ`, `clampFarAt`), which p(Q) ≤ M + 8 < 256 − amt₁ excludes, or he is at or left of the edge at `Q`, and Φ(b) ≤ 0 + 8·t ≤ M.
* The frames (`phiAll`). Induction from control with the fields `lockAll`, `placeAll` and the facts at control.
* The callers. `stopAt`, `movesAt`, `one_of_frames` and `vert_of` take the bound `p(seq (j − 1)) + 8 + amt₁ < 256` in place of `Follow` on the frames before; `quiet_upto` and `surface_of_frames` compute it with `placeBound`.

**Measured.**

| check | what | result |
|---|---|---|
| `stop-parts-check` | walk 1 of `SideBound` for each value of the timer; `StopParts.checkAll`; `ScrollRule.check`; the new conjuncts of `numbersCheck` at `B.m` | exit 0: each of the 17 walks (timer 0 to 16) true in 0.7 s; `checkAll` true (12.8 s); `ScrollRule.check` true (2.2 s); at `B.m`: `PlaceB` true, the lock 0, Φ = 56 ≤ phiTop = 128, phiTop + 8 + amt₁ = 152 < 256 (amt₁ = 16) |
| `surface-frames-check FM2 200` | `placeAll` and `lockAll` at the end of each counted frame that ends in control (FAILS); frame starts with Φ above phiTop (measured: a theorem only after frames that follow `hstep`) | exit 0: `numbersCheck` true; on the 8 sets (239,510 counted frames) no frame against `placeAll` or `lockAll`, and `Moves 0 []` on every line (the conditions of `movesScan`, with `stop (a theorem)`). Frame starts with Φ above phiTop: 5, 3, 1,275, 3,174, 50, 220, 5,891, 38,308 (largest Φ 241, 240, 242, 247, 239, 239, 206, 205). Measured only: `phiAll` bounds Φ only after frames that all follow `hstep` from control, and the program does not test `Follow`; right after a push the timer is t, so Φ = p + 8·t = p + 128, above phiTop whenever p > 0 |
| `edge-real FM2 256` | `placeAll`, `lockAll` and the theorem `endKeep` on the frames into the screen's left edge (FAILS) | exit 0: on the 5 sets (137,955 frames) no frame against `placeAll`, `lockAll` or `endKeep`; the conditions that fail are only `stored speed` and `after` on frames that are not clean, which they do not ask, with the counts of round 45 |

**Not proved here.**

* `platNo` ([A walk that follows the enemy slots' kinds](e-2-10-3-37-EnemyKinds.md) tried an invariant on the six enemy slots' kinds; its table is too big).
* `placeAll` and `lockAll` (round 48: both are theorems, `OnFrames.placeAt` and `OnFrames.lockAt`, from new fields on one state and on single instructions: [After the scroll handler, a frame in control does not set the scroll lock](e-2-10-3-38-LockWalk.md), [The place byte at the end of a frame in control](e-2-10-3-39-PlaceWalk.md)). The first is the old `endKeep` without its threshold premise; a proof needs that on such a frame the last write of the place byte stores his place, after the last change of his pixel and of the left edge. The second needs that no counted frame sets the scroll lock (round 43 found it set only by `PlayerHole` and at the touch). Both held on every measured frame (above).

**Files:** new `Theorems/StopParts.lean`. `Theorems/MoveScroll.lean` (`xOK_of_pos`, `pix_of_xsG`, `move_xsG`). `Theorems/SurfaceFrames.lean` (`placeOf`, `phiOf`, `PlaceB`, `placeBB`, `phiTop`, `endKeep_of_placeB`, `scrollBytes`, `Start.scrollB`, `OnFrames.placeAll`, `OnFrames.lockAll`, `Moves.moveQM`, `OnFrames.scrollX`, `OnFrames.frameAtQ`, `OnFrames.followPos`, `OnFrames.phiStep`, `OnFrames.phiAll`, `OnFrames.placeQ`, `OnFrames.placeBound`, `numbersCheck`, `Numbers`, `AreaRun`; `Moves` and `OnFrames.moves` removed). `Main.lean`: the command `stop-parts-check`, and counts in `surface-frames-check` and `edge-real`.
