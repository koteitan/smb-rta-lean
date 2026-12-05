[← Back](README.md) | [English](d-2-4-2-18-FirstClass.md) | [Japanese](d-2-4-2-18-FirstClass-ja.md)

# The room's first frame in a class of the records

The walks of the room's frames (`LoopTime.recCheckB`) start each frame from a class of the screen's first buffer: the control at 0 and a pattern of `L`, or the control at 6 and a pattern of `L₆`, `M₆` or `N₆` ([The end of a chain's third frame](d-2-4-2-17-ChainEnd.md)). A frame in no class is walked from what the walk (i) knows, and there the route asks the time of the screen update's loop (`roomLateU`) and the reads through its pointer (`roomReads`). Until round 46 the room's first frame was one of these frames (`U₄(n)` has the case `n = b`): the walks did not know the first buffer at the room's first control.

**Claim.** Every state with control in the rows of the time of the first change knows the control of the screen's buffers at 0 and the bytes of a pattern of `L`. So a machine with control in these rows (the room's first control `b`) starts in the class of `L`, and the walk (ii) takes the room's first frame like every other frame from the control at 0. Then `roomLateU` and `roomReads` are needed only on the frames `U₅`: a chain's fourth frame and later ones, and the frame after a chain of four or more frames. `U₅` is `U₄` without the room's first frame.

This is proved, with the check on the ROM (`firstCheck` with `recL0`, by `native_decide` in the private `Proof/FirstClass.lean`). The fields `roomLateU` and `roomReads` are narrowed: each now asks `U₅(n)` in place of `U₄(n)`. No field is removed. No field is added.

`c(m)` is the control of the screen's buffers. `Pat(s, m)`: the machine `m` has the bytes of the pattern `s`. `InPat(v, L, m) := c(m) = v ∧ ∃ s ∈ L, Pat(s, m)`. `tr_n(j)` is the machine after `j` instructions of frame `n`.

## The statement

```
rowPat(L, S)  :=  S knows the bytes that decide control  ∧  (S has control  →  S knows c = 0  ∧  ∃ s ∈ L, S knows the bytes of s)
firstCheck(L) :=  ∀ row ∈ timeRows,  ∀ S ∈ row,  rowPat(L, S)

first_pat        :  firstCheck(L)  ∧  ctlI < 2048  ∧  (∀ s ∈ L, ∀ p ∈ s, p.1 < 4096)  ∧  InRowsT(m)  ∧  controllable(m)  →  InPat(0, L, m)
firstCheck_mono  :  (∀ s ∈ L, s ∈ L')  ∧  firstCheck(L)  →  firstCheck(L')

U₅(n)  :=  b + 2 < n  ∧  c(seq(n − 1)) = 6  ∧  c(seq(n − 2)) = 6  ∧  c(seq(n − 3)) = 6  ∧
           (c(seq n) = 6  ∨  (b + 3 < n  ∧  c(seq(n − 4)) = 6))
U₄(n)  ↔  n = b  ∨  U₅(n)                                       (u4_of_u5, u5_of_u4)

loop_sites_first :  the premises of LoopTime.loop_sites_of_rows,  firstCheck(L) with the L of recCheckB,  and
                    lateU :  ∀ n, b ≤ n < a ∧ U₅(n) → ∀ j, LateS(scrL, 7,500, tr_n(j))
                    reads :  ∀ n, b ≤ n < a ∧ U₅(n) → ∀ j, ReadsAt(ptrS, tr_n(j))
                    →  ∀ n, b ≤ n < a → ∀ j, SiteOK(tr_n(j))
```

`loop_sites_of_rows` (round 46) asks `lateU` and `reads` on `U₄`. `loop_sites_first` asks them on `U₅` only. `U₅(n)` is a condition on the starts of the frames `n − 4` to `n`; it is not the negation of either conclusion. `U₅(n) → U₄(n)`, so each premise asks less than before.

Lean: `Theorems/FirstClass.lean` (new: `rowPat`, `rowsPat`, `firstCheck`, `pat_of_invL`, `first_pat`, `rowPat_mono`, `firstCheck_mono`, `U5`, `u4_of_u5`, `u5_of_u4`, `loop_sites_first`); `Theorems/BufferEnd.lean` (`FactsE.music`); `Theorems/Route.lean` (`roomLateU`, `roomReads`, `ChangesK.roomSites`). Private: `Proof/FirstClass.lean` (new, `first_class_check`), `Proof/SiteMusic.lean` (`buffer_music`). The theorems use only the axioms `propext`, `Classical.choice`, `Quot.sound`. `ChangesK.roomSites` (`Route`) now uses `loop_sites_first`; `BufferEnd.FactsE.music` holds `firstCheck` with the same `L₀` as `recCheckB`. The fields of `chg` (for every `j`):

```
roomLateU  :  b₁ ≤ n < a₂  ∧  U₅(n)  →  LateS(scrL, 7,500, tr_n(j))          was  … ∧ U₄(n) → …
roomReads  :  b₁ ≤ n < a₂  ∧  U₅(n)  →  ReadsAt(ptrS, tr_n(j))               was  … ∧ U₄(n) → …
```

`loop_sites_first` is `loop_sites_of_rows` with two changes: the class at the room's first frame is `InPat(0, L, seq b)` from `first_pat` (it was `U₄(b)`), and a frame after a chain is put in `U₅` (from `U₄` by `u5_of_u4`, since it is after `b`).

## How it works

**The rows.** `PipeChangeEnd` proves rows of abstract states for the frames of the first change, up to the room's first control. `BufferControl.startCheckC` checks that the states with control in these rows know the control at 0. `firstCheck` checks more: such a state also knows every byte of one pattern of `L`. At the room's first control the first buffer holds the game timer's record (the frame of the change wrote it), so the pattern of the timer's record (offset 6) is known there.

**The class.** A machine in the rows is under one of the states (`InvL`). If the machine has control, the state has control too, because the state knows the bytes that decide control (`SurfaceFrames.controllable_of_known`). The state knows the control at 0 and a pattern, so the machine has them (`BufferRecords.inPat_of`).

## Measured

`buffer-ctl-check FM2 0 d24f` (natively, with the patterns `L` as `buffer-ctl-check … d24p` makes them, without `P₀`; by `firstCheck_mono` the check with `L` gives it with `L ++ P₀`):

* The rows of the time of the first change: 1 row, 14,224 states, all with control.
* `L` as `d24p` makes it: 19 patterns (the search 153 s).
* The states with control in the class of `L`: 14,224 of 14,224.
* `FirstClass.firstCheck` with these 19 patterns: true, 32 s (exit 0).
* The private `Proof/FirstClass.lean` proves `firstCheck` with `recL0` (`L` and `P₀`, 36 patterns) by `native_decide`: 34 s in the private build (exit 0).

Real frames: the frames `U₄` other than the room's first are the frames `U₅`. Round 46's `recreal100` counted 0 of them for a small player and 0 for a big player (100 runs each). This round's `buffer-ctl-check FM2 10 recreal` counted 0 in 5,263 frames (10 small runs) and 0 in 6,000 frames (10 big runs) (exit 0).

## What is not proved

* `roomLateU`, `roomReads` on the frames `U₅` (a chain's fourth frame and later, the frame after a chain of four or more). `U₅(n)` needs four frames in a
  row that start with the control at 6. Round 48 measured none (a measuring program outside this repository, from the movie's frames in the room; a big run is
  made big by setting the player's size at its start):
  * random runs, 3,000 small and 3,000 big (2,429,424 frames, 34,951 frame starts with the control at 6): the longest such streak in a run is 3 (in 115 small
    runs and 485 big runs);
  * from the 25,712 different states (the player's bytes and the block buffers) that start a streak in these runs, every sequence of 3 frames from 11 inputs
    (1,777,523 frames): the longest streak from such a state is 1 for 21,718, 2 for 2,891, 3 for 1,103, and 4 for none.

  If no four such frames come in a row, `U₅` never holds and both fields go away. A proof needs: the control is at 6 at a frame's start only after a frame
  that erased a coin; a frame erases at most one coin (the collision routine ends at a coin); and the read points of four frames in a row cannot meet four
  coins. The last needs bounds on the speeds over the room's frames, the read points' offsets and the coins' cells, and a finite
  abstraction over the position modulo 16, the speeds and the coins left near the player.
* `roomOff₆` (unchanged; its frames, two in a row with the control at 6, do occur).
* `roomRead`: false on real runs (round 48, [the head's read from the head's cell in the map](d-2-4-2-10-HeadFree.md)).
