[← Back](README.md) | [English](e-2-10-3-37-EnemyKinds.md) | [Japanese](e-2-10-3-37-EnemyKinds-ja.md)

# A walk that follows the enemy slots' kinds (not used by the route)

The field `OnFrames.platNo` (round 45, [Without the platforms' routines, a push that moved him is the last push of its frame](e-2-10-3-35-PlatformOff.md)) asks that from the scroll handler's call `Q` to the frame's end no instruction is at the entry of a platform's routine (`RunLargePlatform`, `RunSmallPlatform`). The enemies' routine enters these routines only through its dispatch on the kind of an enemy slot. So `platNo` would follow from an invariant across frames: each of the six enemy slots holds a kind that is not a platform. Round 46 builds a walk that carries such an invariant, and proves it sound. Its table is too big to check, so the route does not use it, and `platNo` stays.

**Claim (round 46, a theorem with a check that is not run).** Write

```
M = [(i, Cᵢ)]     marks: RAM bytes i, each with a list Cᵢ of classes of known bits (a class c = (k, v) allows x when x ∧ k = v ∧ k)
KOK(M, m)  :=  ∀ (i, Cᵢ) ∈ M,  ∃ c ∈ Cᵢ,  c allows m[i]
PlatNo(m)  :=  pc(m) ≠ RunLargePlatform  ∧  pc(m) ≠ RunSmallPlatform
UpdW(m)    :=  at the two stores through (zp),Y into the block buffers after the scroll handler (the block updater's, ErACM's), the store writes no marked byte
```

`EnemyKinds.frame_kinds`: with `check(M) = true` (the walk's table on the ROM), on one frame in control that starts with the premises of `AreaInv.frame_inv` and KOK(M, m), whose instructions from `Q` on meet `AreaInv.MissA` and `UpdW`:

```
∃ kq,  Q = trace kq is the first scroll handler's call after the arrival
       ∧  ∀ n ≥ kq in the frame,  PlatNo(trace n)
       ∧  KOK(M, frame end)
```

With marks on the six slots' kinds that allow no platform's kind, induction over the frames from control (where the rows know every marked byte) would give `platNo` from `UpdW`, a condition on two instructions.

**The walk.** TaintRun's abstract machine from `Q` to the frame's end, with the marks in the state's `log` (which `Sim` does not read):

* A mark stays over a step that does not write its byte (`StepWrites.keepOK`), over `STA (zp),Y` whose target misses it (`SideRange.missP`), and over a store at a place where `UpdW` holds (`updC`, `updC_ok`).
* After a step, a mark is made again on each byte whose abstract value has only values of its classes (`inC`, `inC_ok`); a byte with one class gets that class's bits (`fixC`, `fixC_ok`).
* Where an instruction reads a marked byte with more than one class, the walk splits the byte into one piece for each class (`splitC`, `cov_splitC`).
* The walk fails at a platform's entry, and asks every mark at the frame's end (`walkM`). A table state covers a state when it is less precise and its marks are marks of the state (`coverM`). `okM_all` is the walk's soundness on the machine.

Axioms of the new theorems: `propext`, `Classical.choice`, `Quot.sound`. No game data; the marks are an argument.

**Measured.**

| check | what | result |
|---|---|---|
| `enemy-kinds FM2 60` | the slots' kinds at the frame ends: the movie and 60 random runs from control (18,334 frames) | no platform in any slot. Slots 0 and 1 hold Goombas or nothing; slot 0 also the castle's star flag and slot 5 the flagpole's flag; slots 2 to 4 hold nothing. The enemy data's pointer and offset, the frenzy buffer and the other bytes that choose a new enemy are the same on every frame |
| rows of the side pipe's exit | the bytes to mark at control | every one is known exactly in each of the 4 control states |
| `enemy-walk` (the search of the table) | on the base of `AreaInv` | 1,500,000 paths, 524,000 keys, not finished (3.7 GB, 13 min) |
| `enemy-walk` | on the base of `SideAcross`, every store through a pointer as an `UpdW` place | 1,500,000 paths, 423,000 keys, 4,390 states still pending (3.1 GB, 17 min); no path came to a platform's entry; one place lost a mark: Lakitu's store into the frenzy buffer, on a path where `X` was not known |
| `enemy-walk` | the same with less kept at table points | 400,000 paths in 23 min, 296,000 keys, 19,204 pending |

The table needs each slot's kind exact at the dispatch, and the slot and `X` exact. With that precision the table did not close. Earlier searches lost marks at code that writes kinds on paths the real frames do not take (a cannon's bullet, a hammer, a Koopa's change to a shell, the block updater's store at the top row), each when the walk did not know an index.

**Not proved here.** `platNo` stays a field. A proof along this line needs a table that is a few seconds on the ROM: fewer states (for example by splitting the walk at the enemies' dispatch on the kind, and following only the dispatch's index), or a different invariant.

**Files:** new `Theorems/EnemyKinds.lean`. `Main.lean`: the commands `enemy-kinds FM2 N` and `enemy-walk CAP` (measuring only).
