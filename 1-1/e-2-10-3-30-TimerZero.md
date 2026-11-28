[← Back](README.md) | [English](e-2-10-3-30-TimerZero.md) | [Japanese](e-2-10-3-30-TimerZero-ja.md)

# The master timer control stays 0 on every frame in control

Case B of the field `Moves.stop` ([A frame that the clamp stops ends at the screen's left edge](e-2-10-3-23-StopClamp.md)) is a frame that starts left of the screen's left edge after a frame that ended with the side collision's timer at the push's value. A proof of it needs that the timers run on every frame, that is, that the master timer control (`TimerControl`) is 0 (round 36). Round 38 found that the walk of `CtrlKeep` that follows this byte fails at the timers' routine of the interrupt. Here three walks show that a frame in control that starts with the byte 0 ends with it 0. On the frames of part e's run this gives the byte 0 at the start of every frame up to the touch's frame, counted or not. At control the byte is that of the box's machine, which the rows of the side pipe's change know, and there it is 0. The field `Moves.stop` does not change yet.

**Claim (round 41).** Write

```
tc(m)       = the master timer control at m
Inv(m)      = AreaInv.Inv: the area data's pointer of control and the area parser's four offsets even
MissA(m)    = a store through an index or a pointer at m writes neither byte of the area data's pointer
StairIn(m)  = at the staircase's read of its row table, Y is below the counter's start value
n₀          = the first arrival at the player's routine; R = the scroll handler's call (PlayerSubs)
```

1. `TimerZero.frame_tc`: take a frame from `m` with the hypotheses of `AreaInv.frame_inv` (it starts in the idle loop in control, `CleanK` of `FrameKeep.guardE` on each instruction, no store to the routine, the mode or the task by address, the area's values, `SideAcross.FactsAt`, the jumpspring's byte 0, `Inv(m)`, `StairIn` at every instruction, `MissA` from R on). Then

```
tc(m) = 0  →  tc(frame m i) = 0
```

2. `TimerZero.keep_noCutT`: a frame in control that starts with tc = 0 and never comes to the player's routine ends with tc = 0.
3. On the frames of `SurfaceFrames.OnFrames` (`seq j` is the end of counted frame `j`, `fm j` its start), with the check on the ROM `TimerZero.check`:

```
OnFrames.tcAll   : tc(seq 0) = 0  →  ∀ j < g,  tc(seq j) = 0
OnFrames.tcStart : tc(seq 0) = 0  →  ∀ j, 1 ≤ j ≤ g  →  tc(fm j) = 0
OnFrames.tcFrames: tc(seq 0) = 0  →  ∀ n < ix g,  tc(all n) = 0      (every frame up to the touch's frame, counted or not)
OnFrames.tcLag   : tc(seq (j − 1)) = 0  →  tc(fm j) = 0          (the frames not counted between)
OnFrames.frameTC : Inv(fm j) ∧ tc(fm j) = 0  →  tc(seq j) = 0     (one counted frame, j < g)
OnFrames.tcRun   : Start(seq 0) ∧ tc(B.m) = 0  →  ∀ n < ix g,  tc(all n) = 0
```

4. At control (`tc_of_start`): `Start` has a new part `tcB`, tc(m) = tc(B.m), which `start_of_state` proves from the rows of the side pipe's change: `rowStart` now also asks that each state of the rows with control knows the byte, with the value of `B.m`. On the ROM: the 4 states with control of the 2,280 states of the rows know it, as 0 (a native test), and tc(B.m) = 0 (`timer_zero_box`, `native_decide`).

The hypotheses of `frame_tc` on the counted frames come from the fields and theorems that `OnFrames.frameInv` already uses: `keep.cleanE`, `keep.noStore`, `OnFrames.arrive`, `AreaRun.facts`, `state.spring`, `OnFrames.lagKeep`, the field `areaW` and part f's `stairRow` (`AreaRun.stair`). `Inv` at each start is round 39's `OnFrames.invAll` and `OnFrames.invLag`. At control the byte comes from `Start` (part 4).

Axioms of the new theorems: `propext`, `Classical.choice`, `Quot.sound`. No game data: the byte is a symbol.

**Proof.** Three walks of TaintRun's abstract machine, one for each piece of the frame.

* Walk 1, from the frame's start to the first arrival at the player's routine, or to the end of a frame that does not come there. It is the walk of `CtrlKeep` that follows the byte (`CtrlKeep.walkR`; it fails on a `DEC` of the byte), from the four starts of `CtrlKeep` with the byte also known to be 0 (`startT`). The timers' routine loads the byte and branches on 0; with the byte known 0 the walk takes only the branch that does not decrement it. The table is that of a search from these starts (`tableT`, 10,484 states). `cut_or_endT` is `CtrlKeep.cut_or_end2` from such a start. At the arrival the byte is still followed, so it is as at the start (`keep_cutT`); at the end of a frame that does not arrive, too (`keep_noCutT`).
* Walk 2, from the player's routine to the scroll handler's call: the walk of `PlaceKeep` that follows the byte (`checkP`, as `AreaInv.keep_subsI` does for the four offsets).
* Walk 3, from the scroll handler's call to the frame's end: the walk of `AreaInv` (the castle's split, `MissA`, `StairIn`) with the byte known to be 0 at its start (`startWT`) and asked known 0 at the frame's end (`finIT`). The byte is not in the walk's guard, so a store whose target the walk does not know forgets it, and then the end fails. The byte is among the bytes that the walk takes over a store through an index that it shows misses them (`fbT`, `SideAcross.fixP`), and among the bytes that its search does not forget (`searchWT`). A store of the routine byte by its address cuts a path, so the path of an injury, a death or a change of size, which stores the routine before it sets the byte, does not come to that store.

**Measured.**

| check | what | result |
|---|---|---|
| native test (scratch) | walk 1's search; `ctrlCheckT`; `checkP` | 10,484 states, 0 failures; true (0.3 s); true (0.8 s) |
| native test (scratch) | walk 3 with the search's normalization of `AreaInv` (the byte forgotten at the table's states) | false: 299,700 of the 299,815 table states had the byte not known 0 |
| native test (scratch) | walk 3 with `fbT` in the search and in `fixP` | 299,771 states, 0 with the byte not known 0; `checkWT` true (39.8 s); `TimerZero.check` true (43.2 s) |
| native test (scratch) | the rows of the side pipe's change (`SideChangeSound.rowsOf`): the states with control know the byte as that of `B.m` | 2,280 states, 4 with control, all 4 know it, as 0 (20 s) |
| private proof `Proof.TimerZero` (`prove.py`) | `timer_zero_check`, `timer_zero_box` by `native_decide` | true; `prove.py` EXIT 0; `Proof.TimerZero` builds in 42 to 122 s (on a loaded machine) |
| `phase-frames-check FM2 100` | frames up to the touch's frame that start with the master timer control not 0, on part f's run: the movie, the movie with a pause at every second frame, random inputs | 0 of 240, 0 of 101,040, 0 of 58,172 |
| `surface-frames-check FM2 200` (rounds 37 and 39) | frames that start with the master timer control not 0 | 0 of 239,510 |

**What is not proved here.**

- Case B of `Moves.stop`. With the byte 0 on every frame, the timers run on every frame that does not end paused, so such a frame that ends with the side timer at 16 either stored 16 there or started with 17. A proof still needs: a bound on the side timer across frames (at most 16: by its address only the push stores it, with 16); a walk from the push to the frame's end that follows his speed (the push stores 0 to it), so that the frame before case B ends with the speed 0; and that a frame from the speed 0 moves him less than 1 px before the scroll handler's call. The field is unchanged.
- `clampR` (the scroll lock 0 across frames). The same three walks could follow the scroll lock, but the program stores it by its address in five places (the scroll lock's area object, a fall below the screen, the flagpole, the end of the level, the warp zone), and the walks do not know which of these paths a real frame takes. The scroll lock is also not yet a symbol of `Syms`. Not attempted.

**Files:** new `Theorems/TimerZero.lean`; `Theorems/SurfaceFrames.lean` (`tcBytes`, the part `Start.tcB`, `rowStart`, `start_of_state`); `Main.lean` (a new generator `genTimerZero` of the private file `Proof/TimerZero.lean`, called by `gen-proofs`). No field of `OnFrames` or `Moves` changed, and the route does not use these theorems yet.

**Round 42.** The route uses these theorems now ([The side timer stays at most the push's value, and a frame that ends with that value ends with the speed 0](e-2-10-3-31-SideBound.md)): case B of `Moves.stop` needs the timers to run on every frame. The theorems on the frames (`OnFrames.tcLag`, `frameTC`, `tcAll`, `tcStart`, `tcFrames`, `tc_of_start`, `tcRun`) moved to `Theorems/SurfaceFrames.lean`, which `OnFrames.stopAt` is in; `Theorems/TimerZero.lean` keeps the walks and no longer imports `SurfaceFrames` (its index of the byte is written out, not taken from `PhaseFrame`). `TimerZero.check` and tc(B.m) = 0 are parts of `numbersCheck` (`AreaRun.tz`, `AreaRun.tc₀`), so the private file `Proof/TimerZero.lean` and its generator `genTimerZero` are gone.
