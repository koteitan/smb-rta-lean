[← Back](README.md) | [English](d-2-4-2-19-HeadUse.md) | [Japanese](d-2-4-2-19-HeadUse-ja.md)

# The read for the head: when the code uses the byte

**Claim (proved).** Two walks of the room's frames hold with no head clause, when no instruction is at the head check's test of the solid tiles
(`solidAt`). Each instruction of the room's frames must meet `SiteOK` with no head offsets: a read for the head gives a tile of the list, as any read does.

1. Part d's walk of the room (the walk of `ScreenPage.roomCheck`): every frame before the side pipe's entry starts in the room's condition, and at the entry the
   timer is the long one and the page and the lock are the reference's (`room_runC`).
2. Part c's walk of the room's map (the walk of `RoomMap.mapCheck`): every frame from the first control to the entry starts in the room's condition with the
   map, every instruction is `Clean`, and no instruction is at the head's collision routine (`PipeWrites.headAt`) or at the bump (`SideFrame.bumpAt`)
   (`rows_C`).

Their checks (`roomCheckC`, `mapCheckC`) are proved by `native_decide` in the private file `Proof/HeadUse.lean`.

**Claim (measured, not proved).** On every frame of the room of a small player, the player's collision routine never comes to `solidAt` (`SolidNo`). Said
at the read: when the block buffer routine reads for the head a byte that is not the empty tile or a coin, the vertical speed is 0 or more, or the height's
position inside its 16 px cell is below 4 px (`HeadUse`). Then the code does not use the byte: it goes on to the foot check.

No field is changed. No field is added. The route does not use this file yet: the other walks of the room's frames still ask `SiteOK` with the head clause
(see "What is not proved").

`read` is the block buffer routine's `LDA (zp),Y`, `val(m)` the byte it reads, `save` the routine's offset byte, `heads` the head's offsets, `H` the head's
tiles (`P.headTiles`: the empty tile and the coin). `vy(m)` is the player's vertical speed as a signed byte, `y(m)` his height, `lo` the bound of the code's
test of the height's low four bits (read from the ROM, `lowOf`: 4 px). `solidAt` is the head check's call of the test of the solid tiles (`HeadUse.solidAt`,
found from the symbols `PlayerBGCollision` and `DoFootCheck`). `P` is the room's places (`placesR`), `r` the reference machine. `tr_n(j)` is the machine after
`j` instructions of frame `n`, `seq n` the machine at the start of frame `n`.

## The statement

```
HeadUse(m)  :=  pc(m) = read  →  m(save) ∈ heads  →  val(m) ∈ H  ∨  vy(m) ≥ 0  ∨  y(m) mod 16 < lo
SolidNo(m)  :=  pc(m) ≠ solidAt
noHeads(P)  :=  P with no head offsets (heads = [])

of_readH          :  ReadH(m)  →  HeadUse(m)
of_free           :  headSub,  TilesIn(m),  ZeroIn(m),  ReadIn(m),  HeadFree(m)  →  HeadUse(m)
useB_spec         :  useB(m) = true  →  HeadUse(m)                      (the check that the measuring program runs)
tilesFor_noHeads  :  tilesFor(noHeads(P), A) = P.tiles                  (the walks' step gives every tile of the list at a read)
siteOK_iff        :  SiteOK(P, m)  ↔  SiteOK(noHeads(P), m) ∧ ReadH(m)
siteOK_noHeads    :  SiteOK(P, m)  →  SiteOK(noHeads(P), m)              (the old hypothesis gives the new one)

frame_of_walkC :  walkC(stops) succeeds from S,  S covers m,  ∀ j, SiteOK(tr(j)) ∧ pc(tr(j)) ∉ stops
                  →  the frame ends in a state that the walk accepts      (walkC: ScreenPage.walkS with the paths ended at stops)

room_runC :  roomCheckC = true,  Room(seq c),  c ≤ e,
             ∀ n ∈ [c, e), ∀ j,  SiteOK(noHeads(P), tr_n(j))  ∧  SolidNo(tr_n(j)),
             ∀ n ∈ [c, e),  rt(seq n) = rt(r),   rt(seq e) = eng
             →  (∀ n ∈ [c, e), Room(seq n))  ∧  timer(seq e) = long  ∧  page(seq e) = page(r)  ∧  lock(seq e) = lock(r)

rows_C    :  mapCheckC = true,  seq b in the rows of the change with control,
             ∀ n ∈ [b, a), ∀ j,  SiteOK(noHeads(P), tr_n(j))  ∧  SolidNo(tr_n(j)),   ∀ n ∈ [b, a),  rt(seq n) = rt(r)
             →  ∀ n ∈ [b, a):  RoomCond_map(seq n)  ∧  ∀ j,  Clean(tr_n(j))  ∧  pc(tr_n(j)) ≠ headAt  ∧  pc(tr_n(j)) ≠ bumpAt
```

`Room` is the room's condition of `ScreenPage`, `RoomCond_map` that of `RoomMap` (with the map's bits of the block buffers). `rt`, `timer`, `page`, `lock`
are the routine byte, the long timer, the screen's page and the scroll lock; `eng` is the side pipe's routine. In `room_runC` and `rows_C` the old theorems
(`ScreenPage.room_run`, `RoomMap.cond_of_rows`, `clean_of_rows`, `head_of_rows`, `bump_of_rows`) ask `SiteOK(P, tr_n(j))` with the head clause instead.

`ReadH`, `HeadFree`, `ZeroIn`, `ReadIn`, `TilesIn` and `headSub` are those of [the head's read from the head's cell in the map](d-2-4-2-10-HeadFree.md).
The field that `SolidNo` would replace is

```
roomRead  :  ∀ n ∈ [b₁, a₂),  ∀ j,  HeadFree(tr_n(j))                  (now; false on run 1 of round 48)
roomSolid :  ∀ n ∈ [b₁, a₂),  ∀ j,  SolidNo(tr_n(j))                   (proposed; true on every measured run of a small player)
```

## The code after the read for the head

The player's collision routine calls the block buffer routine for the head only when the height is not above the upper extent. The block buffer routine reads
the cell, keeps the byte in a temporary byte of the zero page, puts the height's low four bits in another one, and returns the byte. Then the head check:

1. the byte is the empty tile: go to the foot check;
2. the byte is a coin: take the coin;
3. the vertical speed is 0 or more: go to the foot check;
4. the height's low four bits are below `lo`: go to the foot check;
5. otherwise call the test of the solid tiles (`solidAt`). A solid tile gives the bump: the bump sound and the vertical speed 1 (`SideFrame.bumpAt`).
   Any other tile goes to the head's collision routine (`PipeWrites.headAt`), which bumps a block or breaks a brick and changes the block buffer.

So the byte is used only in step 5. In steps 3 and 4 the routine goes on as in step 1, with three differences: the accumulator and `Y` (both loaded anew at
the foot check), the temporary byte with the tile (written again by the foot check's reads, which always come: the head check and the foot check ask the same
bound on the height), and the time (a few tens of cycles). The stack bytes that the call of the coin test writes are written again by the call of the foot
check.

`HeadUse` at the read and `SolidNo` at every instruction say the same thing on the real machine, by the code above (measured: both are counted below; not proved
here).

## Measured

`buffer-ctl-check RUN N headuse` on the Lean machine: the given run's frames in the room, and own runs from them (`N` runs of per-frame random inputs and `N` of
inputs held), as they are (small) and made big by a poke, instruction by instruction, counted by the size at the instruction. Exit 1 if a small player's read
fails `HeadUse` or a small player comes to `solidAt`, `bumpAt` or `headAt`, or the given run's own frames do any of it.

| run, `N` | the player | runs | frames | head reads (big, small) | `HeadUse` false | at `solidAt` | at `bumpAt` | at `headAt` | `HeadFree` false | `ReadH` false | exit |
|---|---|---|---|---|---|---|---|---|---|---|---|
| run 1 of round 48, 0 | small (as is) | 1 | 60 | 0, 60 | 0, 0 | 0, 0 | 0, 0 | 0, 0 | 0, 2 | 0, 2 | 0 |
| run 1 of round 48, 0 | made big | 1 | 60 | 60, 0 | 0, 0 | 0, 0 | 0, 0 | 0, 0 | 0, 0 | 0, 0 | 0 |
| run 2 of round 48, 0 | big (as is) | 1 | 134 | 134, 0 | 1, 0 | 1, 0 | 0, 0 | 1, 0 | 10, 0 | 3, 0 | 1 |
| the movie, 100 | small (as is) | 201 | 75,446 | 0, 75,446 | 0, 0 | 0, 0 | 0, 0 | 0, 0 | 0, 0 | 0, 0 | 0 |
| the movie, 100 | made big | 201 | 74,587 | 74,587, 0 | 0, 0 | 0, 0 | 0, 0 | 0, 0 | 0, 0 | 0, 0 | 0 |

Each pair is (big, small) by the size at the instruction. On run 1 the two reads with `HeadFree` false are the falling ones of round 48: `HeadUse` holds there
(the vertical speed is 2 and 3). No frame start without `ZeroIn` but one, on run 2 (below).

A measuring program outside this repository (the start states are the movie's frames in the room; big by a poke; counted with the byte that the machine reads):

| search | the player | frames | head reads | `HeadUse` false | `HeadFree` false |
|---|---|---|---|---|---|
| 5,000 random runs (half with inputs per frame, half with inputs held 1 to 24 frames; at most 600 frames each) | small | 2,027,726 | 2,027,726 | 0 | 0 |
| the same | big | 1,992,524 | 1,992,524 | 0 | 21 |
| every input sequence of 8 frames from 11 inputs, from 30 states near the block, the states merged | small | 3,170,838 | 3,170,838 | 0 | 0 |
| the same, from 30 states near the vertical pipe | small | 2,101,187 | 2,101,187 | 0 | 0 |

The 21 big reads with `HeadFree` false are in the block's top row from inside while crouching (x 63 to 72 at y 144, the vertical speed 0): the code goes on to
the foot check there. The least height at a small player's read for the head is 45 px.

## Run 2: a big player breaks a brick

On run 2 of round 48 (a real run with the mushroom) the big player's read for the head on the room's frame 106 (counted from the room's first control) gives the block's top-left brick with
the vertical speed −4 and the height's low four bits 12. The routine comes to `solidAt` and to `headAt`, and the brick breaks. `HeadUse` is false there.
`buffer-ctl-check RUN2 0 headuse` (exit 1) finds this read and nothing else: one read with `HeadUse` false (x 56, y 156, the vertical speed −4), one
instruction at `solidAt`, one at `headAt`, none at `bumpAt`, and one frame start without `ZeroIn` (4 failures on the run's own frames).

What is false on run 2 (each is false on its own frames in the room; each is proved under `SiteOK`, whose head clause is false there):

* the field `roomRead` (`HeadFree`), and `SiteOK`'s head clause (`ReadH`), so the conclusion of `Run.roomSites`;
* the walks' invariant `ZeroIn` (the broken cell is empty in the machine and a brick in the map), at one frame start;
* part c's `RoomMap.head_of_rows` (no instruction at `headAt`), and the room's condition with the map (`RoomMap.cond_of_rows`): `room-map-check RUN2 0`
  finds 27 of the 134 frames not in the condition and 1 frame start with a bit out of the map;
* everything that `Run.roomBlocks` and `Run.roomCollisionMap` say after the break (the block buffers have the map's bytes but the coins).

The condition that separates it: **no instruction of the room's frames is at `solidAt`** (`SolidNo`). It is true on every measured run of a small player, and
false on run 2. A run with a power-up (1-1-0-6-2) is the place for a big player; there `SolidNo` is false when he breaks a brick or bumps a solid tile.

## The walks with the cut

`walkC stops` is `ScreenPage.walkS` with one more case: a state whose instruction is in `stops` ends its path, with nothing more to check. `walkTC` does the
same to part c's `RoomMap.walkT`. Their proofs (`frame_of_walkC`, `frame_of_walkTC`) are those of the old walks with one more hypothesis: no instruction of
the frame is in `stops`. A state at a stop covers a machine at the same instruction, and the hypothesis says that there is none. The searches that make the
tables (`searchSC`, `searchTC`) end a path at a stop too.

With the places `noHeads(P)` the step at a read for the head gives every tile of the list (`tilesFor_noHeads`), so the walks go on into the head check. Without
the cut they fail; with the cut at `solidAt` they close (`buffer-ctl-check MOVIE 0 headwalk`, exit 0; searches of the tables, run before the checks):

| walk | steps | failures | keys | frame ends | keys at `solidAt` | states at `headAt` or `bumpAt` |
|---|---|---|---|---|---|---|
| `ScreenPage`, as it is | 207,973 | 0 | 35,773 | 20 | 0 | |
| `ScreenPage`, no head offsets, the cut | 208,809 | 0 | 35,913 | 20 | 20 | |
| `ScreenPage`, no head offsets, no cut | 210,893 | 4 | 36,045 | 20 | | |
| `RoomMap`, as it is | 209,594 | 0 | 36,163 | 20 | 0 | 0 |
| `RoomMap`, no head offsets, the cut | 210,970 | 0 | 36,443 | 20 | 40 | 0 |
| `RoomMap`, no head offsets, no cut | 213,474 | 56 | 36,707 | 20 | | 8 |

The same for part d's other walks (searches only; no check, no proof):

| walk | as it is: failures, the largest last dot away from the idle loop | no head offsets, the cut: failures, the largest last dot, keys at `solidAt` |
|---|---|---|
| (ii) of `RoomLate.recCheckT` | 0, 55,128 | 0, 55,236, 20 |
| (iii) of `RoomLate.recCheckT` | 0, 55,128 | 0, 55,236, 100 |
| (i), with the time (`headtime` with `N` = 3) | 0, 83,342 | 0, 83,342, 20 |
| (iv), with the time (`headtime` with `N` = 3) | 0, 83,342 | 0, 83,342, 20 |
| `HeadSide`'s walk of `Xbit` | 0 (5,933,508 steps) | 48 (6,953,226 steps), 1,392 keys at `solidAt` |
| `HeadSide`'s walk of `Xbit`, a read for the head not in a cell whose map byte is one of the side pipe's two tiles of `SideEntryRule.spots` | | 12 (6,445,653 steps), 768 keys at `solidAt` |

The bound `L` is 83,342 dots (`buffer-ctl-check MOVIE 0 headtime` and `… 3 headtime`, exit 0). So the time walks close with the cut too, but `HeadSide`'s walk
does not: it uses `HeadFree` to keep the head out of the side pipe's cells, and `SolidNo` does not do that. Keeping the head out of the cells with the side
pipe's two tiles is not enough either. On every measured run (runs 1 and 2, the movie with `N` = 100, small and made big) no read for the head is in a cell
with one of these two tiles in the map.

## What is not proved

* `HeadUse` and `SolidNo` are measured only. That `HeadUse` at the read gives `SolidNo` on the following instructions (the code above) is not proved either.
* The field `roomRead` stays, and it is false on run 1 (a small player). The route can drop it only after every walk of the room's frames asks `SiteOK` with no
  head offsets and `SolidNo`:
  * `Run.roomSites` concludes `SiteOK` with the head clause at every instruction of the room; that conclusion is false on run 1. So no set of fields that gives
    it can be true on run 1. It has to conclude `SiteOK(noHeads(P), ·)` instead, from a field `roomSolid` (`SolidNo` on every instruction of the room's frames)
    and the other fields.
  * The walks with the head clause, which use `Run.roomSites`, change to `walkC` or `walkTC` (or the same change of their own walks) with `noHeads` and the cut,
    and their private proofs are made again. Done here: the walk of `ScreenPage.roomCheck` (`roomCheckC`) and the walk of `RoomMap.mapCheck` (`mapCheckC`).
    Not done: `RoomPair`, `RoomBlocks`, `RoomVert`, `EntryRoutine`, `RoomPause`, `AreaKeep`, `SizeKeep`, `SideEntryRest`, `ScreenPage.entry_rest`, `RoomMusic`,
    `RoomCollision`, `EntryHeight`, `EntryHeightBig`, `EntryBuffer`, `BufferEnd`, `BufferControl`, `BufferCoin`, and part d's walks that prove `SiteOK`
    (`LoopTime`, `FirstClass`, `HeadSide`, `ReadTiles`).
  * `HeadSide` (`Xbit`) needs more than `SolidNo`: its walk with no head offsets and the cut fails (above). A field for it must keep the head's read out of the
    side pipe's cells, as `HeadFree` does there.
* No search found a small player who bumps a brick of the room: the block's bottom is on the floor, the bricks over the block are out of reach (the least
  height at a read for the head is 45 px), and inside the block's top row a small player's head is in the row of coins when he rises.

## Uses from other parts

* Part c: `RoomMap` (`walkT`'s parts: `stepT`, `tilesB`, `cleanS`, `finT`, `s_stepT`, `tiles_of_sim`, `clean_of_sim`, `start_of_rows`, `clean_of_GB`,
  `roomGB`, `knownT`, `TilesIn`), `SideFrame.bumpAt`, `PipeWrites.headAt`.
* Part d: `ScreenPage` (`walkS`'s parts, `room_step`'s and `room_leaves`'s parts, `roomCheck`'s parts), `ReadTiles` (`ReadH`, `HeadFree`, `ZeroIn`, `ReadIn`,
  `headSub`, `readH_of_free`).
* No cycle: nothing uses `HeadUse` yet.
