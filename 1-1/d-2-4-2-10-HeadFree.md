[← Back](README.md) | [English](d-2-4-2-10-HeadFree.md) | [Japanese](d-2-4-2-10-HeadFree-ja.md)

# The head's read from the head's cell in the map

**Claim.** On every frame of the room, a read of the block buffer routine for the head gives the empty tile or a coin, if the cell that it reads is the empty
tile or a coin in the map. So the field `roomRead` no longer asks the byte that the machine reads. It asks only where the head's read is: its cell is free in the
map (`HeadFree`).

This is proved, with one more check on the ROM in a private proof that already exists (walk (i) of `LoopTime.recCheckB`, `Proof.SiteMusic1`; no new private
file). The field `roomRead` is changed: it asks a condition on the read's address in place of the byte read. No field is added.

`B` is the set of the 416 bytes of the two block buffers, `M` the map (`RoomMap.mapRef`: the machine at the first control in the room after the reference entry,
with no input for 91 frames), `m(d)` the byte `d` of the RAM of `m`. `T` is the list of tiles (`P.tiles`, 12 tiles), `H` the head's tiles (`P.headTiles`: the
empty tile and the coin). `read` is the routine's `LDA (zp),Y`, `addr(m)` its address, `val(m)` the byte it reads, `save` the routine's offset byte, `heads`
the head's offsets. `tr_n(j)` is the machine after `j` instructions of frame `n`. `x & y` and `~x` are bitwise.

## The statement

```
ZeroIn(m)     :=  ∀ d ∈ B,  m(d) & ~M(d) = 0                                  (the bits that are 0 in the map are 0)
HeadFree(m)   :=  pc(m) = read  →  m(save) ∈ heads  →  M(addr(m) & 0x7FF) ∈ H   (the head's cell is free in the map)
ReadH(m)      :=  pc(m) = read  →  m(save) ∈ heads  →  val(m) ∈ H                (round 34: the field)
headSub       :=  ∀ t ∈ T,  ∀ c ∈ H,  t & ~c = 0  →  t ∈ H                      (a check on the ROM)

readH_of_free :  headSub,  TilesIn(m),  ZeroIn(m),  ReadIn(m),  HeadFree(m)   →   ReadH(m)
zero_step     :  Sim(A, m),  keepOKB(A),  SiteX(m),  ZeroIn(m)                →   ZeroIn(step(m))
zero_of_rows  :  MapFacts,  startCheckT,  InRowsT(m),  control(m)            →   ZeroIn(m)
```

`TilesIn` and `ReadIn` are those of [the block buffers' tiles at the read](d-2-4-2-8-ReadTiles.md): every byte of `B` is a tile of `T`, and the read's address
is in `B`.

In `Route.ChangesBase` the field changes:

```
before   roomRead : ∀ n ∈ [b₁, a₂),  ∀ j,  ReadH(tr_n(j))
now      roomRead : ∀ n ∈ [b₁, a₂),  ∀ j,  HeadFree(tr_n(j))
```

The new field does not imply the old one by itself. With `ZeroIn`, `TilesIn` and `ReadIn` on each instruction, which the room's walks prove, it does
(`readH_of_free`). The old field does not imply the new one either: a machine whose block buffer holds 0 at a cell that is a brick, the block, a pipe or the floor in
the map has `ZeroIn` and `ReadH` there, but not `HeadFree`. So on such states the new field asks more. On the measured runs both hold at every head read (below).

## How it works

**The map's bits.** The walks of the room's frames (`LoopTime.recCheckB`) already check at every state that its step writes no byte of `B`, or that it is the
coin's erase with the accumulator 0 (`ReadTiles.keepOKB`). Such a step keeps each byte of `B` or makes it 0 (`buf_step`). A byte that becomes 0 has no bit at
all. So `ZeroIn` is kept by every step (`zero_step`). The walks carry it with `TilesIn` as one invariant (`LoopTime.MapIn`) through every instruction of every
frame (`ReadTiles.frameVI`), from the room's first control on. There it holds: the rows of the change into the room give the room's condition with the map's bits
(`RoomMap.start_of_rows`), and the reference has no bit outside the map (`RoomMap.MapFacts.sub`).

**The read for the head.** At a read for the head, the byte read is a byte of `B` (`ReadIn`), a tile of `T` (`TilesIn`), with no bit outside the map's byte
(`ZeroIn`). If the map's byte is a head tile, the check `headSub` gives that the byte read is a head tile too. On this ROM the coin is the only tile of the list
other than the empty one whose bits all lie in the coin's bits.

**On the ROM.** `headSub` is part of walk (i) (`LoopTime.walk1B`), next to `SideRead.xFacts`.

## Measured

`buffer-ctl-check FM2 100 headfree` (exit 0, 120 s): the movie's frames in the room, and own runs from them (100 runs of per-frame random inputs, 100 runs of
inputs held for several frames), each with a small and a big player, instruction by instruction.

| player | runs | frames | head reads | `HeadFree` false | `ReadH` false | frame starts without `ZeroIn` |
|---|---|---|---|---|---|---|
| small | 201 | 65,076 | 65,076 | 0 | 0 | 0 |
| big | 201 | 71,395 | 71,395 | 0 | 0 | 0 |

`headSub` is true. The head's reads were in rows 1 to 10 of the first block buffer, never in the top row (the least height at a head read 45 px). Every head read
of these runs was in a cell that is free in the map.

## Measured (round 48): `HeadFree` is false on real runs

Two runs, each checked on the Lean machine with `buffer-ctl-check RUN 0 headfree` (exit 1: the check fails). No byte of the RAM is set by hand in either run.

| run | player | frames in the room | head reads | `HeadFree` false | `ReadH` false | frame starts without `ZeroIn` |
|---|---|---|---|---|---|---|
| 1 | small | 60 | 60 | 2 | 2 | 0 |
| 2 | big | 134 | 134 | 10 | 3 | 1 |

* Run 1: the movie's inputs up to the room's 38th frame, then 22 own inputs.
* Run 2: the movie's inputs up to the first frame of play in 1-1; then 647 own frames in 1-1 (the block with the mushroom, the mushroom, the pipe into the
  room); 91 frames with no input up to the room's first frame; the movie's first 4 inputs in the room; then 130 own inputs. The player is big because he took
  the mushroom.

**How the head gets into the block.** The player falls along a side of the block, with the direction of motion away from it. A
foot's read gives a brick of the block with the low 4 bits of the height 5 or more. Then the foot check moves him 1 px against the direction of motion, into the
block, and the side check is not done in that frame. After a few such frames the head's point (x + 8) is in the block's top-left cell (column 4, row 8). In run 1
this happens at x 57, y 143 (the head's point y + 18 is 1 px below the cell's top and 1 px right of its left edge).

**What the code does then.**

* Run 1 (small): at the two reads the vertical speed is 2 and 3 (falling). So the code goes on to the foot check: no coin, no bump. On the next frame he lands
  at y 144, and the side check moves him out of the block. Only the read is outside what `ReadH` allows.
* Run 2 (big): on his 101st own frame he lands at y 160 with the right half of his body in the block (x 56). On the next frame he jumps: the head's read gives
  the brick, with the vertical speed −4 and the low 4 bits of the height 12. The code takes the bump, and the brick breaks: the cell's byte in the block buffer
  changes on this frame and is the empty tile from the next frame on. After this the cell is empty in the machine and a brick in `M`: `HeadFree` is false at 8
  more reads there while `ReadH` is true, and `ZeroIn` is false at one frame's start (the byte between the two writes).

**What follows.**

* The field `roomRead` (`HeadFree`) is false on runs 1 and 2. `route_1_1` is proved for the runs that meet its fields; it says nothing about these two.
* `ReadH`, the head clause of `SiteOK`, is false on both runs. On run 2 the conclusions of part c's `RoomMap.head_of_rows` and `RoomMap.bump_of_rows` (no
  frame of the room comes to the head's collision with a block, or to its bump) are false too; both assume `SiteOK`.
* A big player can break a brick of the room's block. So a field that asks the head's cell free only where the code takes the bump (the vertical speed below 0
  and the low 4 bits of the height 4 or more) is false too: on run 2, on the 102nd own frame.

**Random runs** (a measuring program outside this repository; the start states are the movie's frames in the room, as in the check; a big run is made big by
setting the player's size at its start; inputs held for 1 to 24 frames):

| player | runs | frames | head reads with `HeadFree` false | runs with such a read | of these reads, rising with the low 4 bits 4 or more |
|---|---|---|---|---|---|
| small | 40,000 | 16,338,462 | 17 | 3 | 0 (counted on 8,183,854 of the frames) |
| big | 40,000 | 16,147,028 | 28 | 4 | 2, in 1 run (counted on 8,088,231 of the frames) |

The cells: for a small player, the block's top-left cell (x 56 to 60) and its top-right cell (x 166 and 167); for a big player, the block's top-left cell, the
block's top row from inside while crouching (x 71 to 83 at y 144), and the vertical pipe's left side (x 232 and 233). The big run with the two rising reads is
the start of run 2's room part: run 2 repeats it from a real big player, whose position, speeds and states at the room's 4th frame are those of the run made big.

Searches near the cells (every input sequence of 8 frames from 11 inputs, from 30 states near the block and 30 near the vertical pipe, the states merged):
0 head reads with `HeadFree` false of 2,279,431 and of 2,025,793.

## What is not proved

* Round 49: the clause that holds on every measured run of a small player (the code uses a byte other than the empty tile or a coin from a read for the head only when the vertical speed is
  negative and the height's low four bits are 4 or more; so no instruction of the room is at the head check's test of the solid tiles), its measurement, two
  walks of the room proved with it in place of the head clause (`ScreenPage.roomCheck`'s and `RoomMap.mapCheck`'s), and what the other walks need:
  [the read for the head: when the code uses the byte](d-2-4-2-19-HeadUse.md). `roomRead` stays.
* `HeadFree` cannot be proved: it is false on real runs (round 48, above). A field that is true on them has to allow a head's read in a cell that is not free
  when the vertical speed is 0 or more or the low 4 bits of the height are below 4 (then the code does nothing with the read), and, for a big player, the bump
  that breaks a brick of the block. After such a bump the room's blocks are not those of the map `M`, so the invariant `ZeroIn` and the facts on the map
  (`RoomMap.MapFacts`) would have to allow the broken cell. Either change touches `SiteOK`'s head clause, which part c uses (`RoomMap.head_of_rows`,
  `RoomMap.bump_of_rows`) and which the walks of part d use at every read (`ScreenPage.tilesFor`).
* The cells that are not free in the map are the left wall, the bricks of the top row over the block, the block, the side pipe, the vertical pipe and the floor.
  The facts of part c about the room's frames cannot be used here: they are proved with `SiteOK`, whose head clause this field gives.

## Uses from other parts

* Part c: `RoomMap.start_of_rows`, `RoomMap.MapFacts` (`sub`), `RoomMap.startCheckT`, `RoomMap.knownT`, `RoomMap.mapRef`, `RoomMap.TilesIn`,
  `RoomBlocks.readVal_eq`.
* Part d: `ReadTiles` (round 34), `LoopTime`, `EraseRange`, `StepWrites.keep_step`.
* No cycle: `ZeroIn` at frame `n` comes from the rows at the first control and from the steps of the frames before `n` and of the instructions before.
